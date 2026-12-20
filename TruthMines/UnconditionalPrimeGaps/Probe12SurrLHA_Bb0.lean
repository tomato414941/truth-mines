import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 3296360599717, Int.negSucc 6034679730490, Int.ofNat 4333742018427, Int.negSucc 1726650403985, Int.negSucc 905154252396, Int.ofNat 2414386492385, Int.negSucc 2299188340302, Int.ofNat 1108342565739,
    Int.ofNat 117295953389, Int.negSucc 708046247204, Int.ofNat 677609485963, Int.negSucc 396799238131, Int.ofNat 160744071727, Int.negSucc 46405742301, Int.ofNat 10011620325, Int.negSucc 1755409809,
    Int.ofNat 89252185, Int.ofNat 164641774, Int.negSucc 73533839, Int.negSucc 12242344, Int.ofNat 31840352, Int.negSucc 10052366, Int.negSucc 11568627, Int.ofNat 8594229,
    Int.ofNat 2543909, Int.negSucc 4311898, Int.ofNat 423173, Int.ofNat 2107958, Int.negSucc 1277057, Int.negSucc 891960, Int.ofNat 1471634, Int.negSucc 185851,
    Int.negSucc 992347, Int.ofNat 672680, Int.ofNat 231171, Int.negSucc 522827, Int.ofNat 237027, Int.ofNat 192338, Int.negSucc 305856, Int.ofNat 185,
    Int.ofNat 194169, Int.negSucc 42813, Int.negSucc 85390, Int.ofNat 37380, Int.ofNat 26509, Int.negSucc 22949, Int.negSucc 5082, Int.ofNat 7968,
    Int.negSucc 151, Int.negSucc 2241, Int.ofNat 1834, Int.ofNat 820, Int.negSucc 1244, Int.ofNat 275, Int.ofNat 108, Int.negSucc 225,
    Int.ofNat 56, Int.negSucc 6, Int.negSucc 11, Int.ofNat 8, Int.ofNat 5, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2072851557773, Int.negSucc 4212125251876, Int.ofNat 3726470185632, Int.negSucc 1683150859136, Int.negSucc 1529225205435, Int.ofNat 4080211223395, Int.negSucc 4435712704433, Int.ofNat 2780561085540,
    Int.negSucc 614868844775, Int.negSucc 732337468127, Int.ofNat 991834292970, Int.negSucc 665526129209, Int.ofNat 294145875998, Int.negSucc 89517389221, Int.ofNat 19471205965, Int.negSucc 3946936966,
    Int.ofNat 1068532940, Int.negSucc 125347470, Int.negSucc 170742369, Int.ofNat 97335338, Int.ofNat 37347172, Int.negSucc 56870059, Int.negSucc 314675, Int.ofNat 25683201,
    Int.negSucc 7768541, Int.negSucc 8509518, Int.ofNat 6779936, Int.ofNat 2239459, Int.negSucc 4805071, Int.negSucc 894, Int.ofNat 3514055, Int.negSucc 1624504,
    Int.negSucc 1820263, Int.ofNat 2081797, Int.ofNat 63936, Int.negSucc 1356878, Int.ofNat 805613, Int.ofNat 460143, Int.negSucc 805601, Int.ofNat 19720,
    Int.ofNat 469460, Int.negSucc 119377, Int.negSucc 187070, Int.ofNat 85145, Int.ofNat 60208, Int.negSucc 51718, Int.negSucc 14405, Int.ofNat 23809,
    Int.negSucc 4610, Int.negSucc 4439, Int.ofNat 5225, Int.ofNat 347, Int.negSucc 1741, Int.ofNat 49, Int.ofNat 584, Int.negSucc 639,
    Int.ofNat 125, Int.ofNat 71, Int.negSucc 122, Int.ofNat 89, Int.negSucc 27, Int.ofNat 16, Int.negSucc 0, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 200745715130, Int.negSucc 386763906706, Int.ofNat 1569216353956, Int.negSucc 1084695383141, Int.negSucc 1423078167478, Int.ofNat 4086985342502, Int.negSucc 4819389330177, Int.ofNat 3325790030155,
    Int.negSucc 1021572217148, Int.negSucc 573205797220, Int.ofNat 1002793039632, Int.negSucc 725825741729, Int.ofNat 337448005304, Int.negSucc 107178887868, Int.ofNat 24010133848, Int.negSucc 4908954856,
    Int.ofNat 1481299950, Int.negSucc 315192284, Int.negSucc 163404505, Int.ofNat 139892734, Int.ofNat 24906671, Int.negSucc 69618972, Int.ofNat 8431311, Int.ofNat 28585909,
    Int.negSucc 12389066, Int.negSucc 8422520, Int.ofNat 8885282, Int.ofNat 1505229, Int.negSucc 5637321, Int.ofNat 676212, Int.ofNat 3738029, Int.negSucc 2110272,
    Int.negSucc 1755558, Int.ofNat 2359061, Int.negSucc 89343, Int.negSucc 1459427, Int.ofNat 925241, Int.ofNat 472839, Int.negSucc 870659, Int.ofNat 37633,
    Int.ofNat 493695, Int.negSucc 136863, Int.negSucc 189704, Int.ofNat 90436, Int.ofNat 61226, Int.negSucc 54185, Int.negSucc 14964, Int.ofNat 26272,
    Int.negSucc 6301, Int.negSucc 4078, Int.ofNat 5581, Int.negSucc 151, Int.negSucc 1403, Int.negSucc 149, Int.ofNat 687, Int.negSucc 669,
    Int.ofNat 112, Int.ofNat 101, Int.negSucc 147, Int.ofNat 105, Int.negSucc 36, Int.ofNat 19, Int.negSucc 1, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2694380857279, Int.negSucc 4784602846612, Int.ofNat 2909668915430, Int.negSucc 9289187621, Int.negSucc 2836070735013, Int.ofNat 4201129623179, Int.negSucc 3515652519707, Int.ofNat 1578020980496,
    Int.ofNat 217138569502, Int.negSucc 1030114149953, Int.ofNat 956414807804, Int.negSucc 547654298014, Int.ofNat 216803945996, Int.negSucc 61196572486, Int.ofNat 13175015622, Int.negSucc 2414429224,
    Int.ofNat 99390684, Int.ofNat 270483829, Int.negSucc 116233531, Int.negSucc 23325604, Int.ofNat 55333393, Int.negSucc 18055703, Int.negSucc 20151967, Int.ofNat 15603869,
    Int.ofNat 4202206, Int.negSucc 7795081, Int.ofNat 1013486, Int.ofNat 3825805, Int.negSucc 2577556, Int.negSucc 1509983, Int.ofNat 2860495, Int.negSucc 583548,
    Int.negSucc 1808020, Int.ofNat 1420870, Int.ofNat 308019, Int.negSucc 1001386, Int.ofNat 543443, Int.ofNat 302877, Int.negSucc 617490, Int.ofNat 61975,
    Int.ofNat 373331, Int.negSucc 115987, Int.negSucc 158045, Int.ofNat 86047, Int.ofNat 45718, Int.negSucc 49747, Int.negSucc 6113, Int.ofNat 16860,
    Int.negSucc 2318, Int.negSucc 3957, Int.ofNat 4251, Int.ofNat 1090, Int.negSucc 2538, Int.ofNat 766, Int.ofNat 154, Int.negSucc 515,
    Int.ofNat 196, Int.negSucc 48, Int.negSucc 23, Int.ofNat 32, Int.negSucc 1, Int.ofNat 5, Int.ofNat 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5422206951316, Int.negSucc 10107326190335, Int.ofNat 7608294392366, Int.negSucc 3274701078796, Int.negSucc 1614765428368, Int.ofNat 4855833882059, Int.negSucc 5119991601470, Int.ofNat 3072230733062,
    Int.negSucc 596676510368, Int.negSucc 856311242421, Int.ofNat 1087571557815, Int.negSucc 705161957832, Int.ofNat 301679673148, Int.negSucc 88655386260, Int.ofNat 18757061603, Int.negSucc 3746776445,
    Int.ofNat 823140331, Int.ofNat 72373294, Int.negSucc 213439000, Int.ofNat 67617038, Int.ofNat 54935747, Int.negSucc 52356349, Int.negSucc 7848433, Int.ofNat 26312314,
    Int.negSucc 4604242, Int.negSucc 9727524, Int.ofNat 5674172, Int.ofNat 3088729, Int.negSucc 4662225, Int.negSucc 317505, Int.ofNat 3548921, Int.negSucc 1578249,
    Int.negSucc 1784761, Int.ofNat 2029441, Int.ofNat 39978, Int.negSucc 1244693, Int.ofNat 770148, Int.ofNat 346304, Int.negSucc 742084, Int.ofNat 90081,
    Int.ofNat 420350, Int.negSucc 149005, Int.negSucc 162820, Int.ofNat 96582, Int.ofNat 46863, Int.negSucc 53921, Int.negSucc 7566, Int.ofNat 21803,
    Int.negSucc 5368, Int.negSucc 3665, Int.ofNat 5204, Int.ofNat 64, Int.negSucc 1937, Int.ofNat 435, Int.ofNat 339, Int.negSucc 574,
    Int.ofNat 171, Int.ofNat 13, Int.negSucc 78, Int.ofNat 67, Int.negSucc 19, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1188816675443, Int.negSucc 3099488434286, Int.ofNat 4185870682643, Int.negSucc 3680208014770, Int.ofNat 1055992151191, Int.ofNat 2129665110740, Int.negSucc 3823325603119, Int.ofNat 3354495338244,
    Int.negSucc 1685128777575, Int.ofNat 193603501505, Int.ofNat 462730730575, Int.negSucc 458991121763, Int.ofNat 242633181080, Int.negSucc 82850991405, Int.ofNat 19314905990, Int.negSucc 4232860526,
    Int.ofNat 1526224252, Int.negSucc 391728910, Int.negSucc 158782440, Int.ofNat 158237235, Int.ofNat 14263794, Int.negSucc 71485618, Int.ofNat 14251742, Int.ofNat 27664407,
    Int.negSucc 14597865, Int.negSucc 7530043, Int.ofNat 9541722, Int.ofNat 900871, Int.negSucc 5867174, Int.ofNat 1253004, Int.ofNat 3626238, Int.negSucc 2572116,
    Int.negSucc 1397588, Int.ofNat 2508006, Int.negSucc 394468, Int.negSucc 1350959, Int.ofNat 1040296, Int.ofNat 295262, Int.negSucc 856382, Int.ofNat 165547,
    Int.ofNat 447389, Int.negSucc 197883, Int.negSucc 156582, Int.ofNat 111936, Int.ofNat 43394, Int.negSucc 60460, Int.negSucc 5942, Int.ofNat 27103,
    Int.negSucc 10044, Int.negSucc 2813, Int.ofNat 6504, Int.negSucc 1248, Int.negSucc 1431, Int.ofNat 273, Int.ofNat 514, Int.negSucc 738,
    Int.ofNat 248, Int.ofNat 33, Int.negSucc 137, Int.ofNat 123, Int.negSucc 54, Int.ofNat 29, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1668679007609, Int.ofNat 2972633087415, Int.negSucc 2266737444453, Int.ofNat 1912316859140, Int.negSucc 2087609405513, Int.ofNat 2294058405035, Int.negSucc 1979685906229, Int.ofNat 1139606889236,
    Int.negSucc 244735596068, Int.negSucc 276825330334, Int.ofNat 368906742426, Int.negSucc 242613224934, Int.ofNat 105553440058, Int.negSucc 32644460775, Int.ofNat 8004145805, Int.negSucc 1915525521,
    Int.ofNat 371890505, Int.ofNat 49954991, Int.negSucc 83574998, Int.ofNat 17067016, Int.ofNat 35920286, Int.negSucc 28402272, Int.negSucc 8662850, Int.ofNat 17142569,
    Int.negSucc 1235400, Int.negSucc 7088592, Int.ofNat 3324115, Int.ofNat 2713041, Int.negSucc 3545305, Int.negSucc 350840, Int.ofNat 2935792, Int.negSucc 1471423,
    Int.negSucc 1360005, Int.ofNat 1785054, Int.negSucc 139218, Int.negSucc 948150, Int.ofNat 738979, Int.ofNat 117270, Int.negSucc 630392, Int.ofNat 211205,
    Int.ofNat 328587, Int.negSucc 192591, Int.negSucc 117075, Int.ofNat 110173, Int.ofNat 24828, Int.negSucc 56422, Int.ofNat 3574, Int.ofNat 18964,
    Int.negSucc 7779, Int.negSucc 1821, Int.ofNat 5286, Int.negSucc 645, Int.negSucc 2066, Int.ofNat 977, Int.ofNat 21, Int.negSucc 559,
    Int.ofNat 302, Int.negSucc 92, Int.negSucc 26, Int.ofNat 57, Int.negSucc 23, Int.ofNat 17, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1999962342840, Int.negSucc 3368015851200, Int.ofNat 1597496916626, Int.ofNat 814678141657, Int.negSucc 2945003013584, Int.ofNat 3865519878554, Int.negSucc 3304930312529, Int.ofNat 1853533034221,
    Int.negSucc 454214328755, Int.negSucc 302792422880, Int.ofNat 431093066209, Int.negSucc 270802697174, Int.ofNat 106748504097, Int.negSucc 27761699576, Int.ofNat 5684633889, Int.negSucc 1534399812,
    Int.ofNat 219520193, Int.ofNat 257889330, Int.negSucc 167825802, Int.ofNat 1209327, Int.ofNat 55526455, Int.negSucc 28406964, Int.negSucc 13435100, Int.ofNat 18353651,
    Int.ofNat 271129, Int.negSucc 7973132, Int.ofNat 2748535, Int.ofNat 3160666, Int.negSucc 3365927, Int.negSucc 440419, Int.ofNat 2774587, Int.negSucc 1451687,
    Int.negSucc 1183361, Int.ofNat 1673646, Int.negSucc 205922, Int.negSucc 794038, Int.ofNat 692201, Int.negSucc 2328, Int.negSucc 544808, Int.ofNat 270210,
    Int.ofNat 265677, Int.negSucc 211533, Int.negSucc 87366, Int.ofNat 115468, Int.ofNat 10564, Int.negSucc 55632, Int.ofNat 9401, Int.ofNat 16653,
    Int.negSucc 8197, Int.negSucc 1313, Int.ofNat 5346, Int.negSucc 903, Int.negSucc 2230, Int.ofNat 1314, Int.negSucc 173, Int.negSucc 528,
    Int.ofNat 354, Int.negSucc 139, Int.ofNat 0, Int.ofNat 48, Int.negSucc 22, Int.ofNat 17, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 2283595355355, Int.negSucc 4732876707678, Int.ofNat 4678910886471, Int.negSucc 3436069190028, Int.ofNat 873867476361, Int.ofNat 1913499500240, Int.negSucc 3513276206338, Int.ofNat 3384864217455,
    Int.negSucc 2140084256744, Int.ofNat 819745862167, Int.negSucc 53365474437, Int.negSucc 158313272688, Int.ofNat 112176582667, Int.negSucc 39891577614, Int.ofNat 8746778308, Int.negSucc 2538982125,
    Int.ofNat 1422559831, Int.negSucc 338920331, Int.negSucc 216584579, Int.ofNat 169744613, Int.ofNat 19566032, Int.negSucc 75718651, Int.ofNat 16469475, Int.ofNat 28637438,
    Int.negSucc 15957756, Int.negSucc 7702153, Int.ofNat 10111879, Int.ofNat 602378, Int.negSucc 6145659, Int.ofNat 1949769, Int.ofNat 3324468, Int.negSucc 3082548,
    Int.negSucc 771616, Int.ofNat 2505676, Int.negSucc 784590, Int.negSucc 1043474, Int.ofNat 1054512, Int.negSucc 4579, Int.negSucc 697368, Int.ofNat 336497,
    Int.ofNat 302237, Int.negSucc 264978, Int.negSucc 74796, Int.ofNat 127542, Int.ofNat 5705, Int.negSucc 59766, Int.ofNat 9227, Int.ofNat 23940,
    Int.negSucc 14505, Int.ofNat 189, Int.ofNat 6913, Int.negSucc 3061, Int.negSucc 958, Int.ofNat 759, Int.ofNat 103, Int.negSucc 649,
    Int.ofNat 358, Int.negSucc 60, Int.negSucc 93, Int.ofNat 120, Int.negSucc 64, Int.ofNat 37, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2216098435957, Int.ofNat 3602182166324, Int.negSucc 1509199340207, Int.negSucc 798303420510, Int.ofNat 2124721759823, Int.negSucc 1881946000315, Int.ofNat 509444271731, Int.ofNat 921468255301,
    Int.negSucc 1583284875933, Int.ofNat 1404432764886, Int.negSucc 846046713664, Int.ofNat 361288618037, Int.negSucc 107448346375, Int.ofNat 21542726473, Int.negSucc 3179121227, Int.ofNat 292839384,
    Int.ofNat 351641981, Int.negSucc 279835281, Int.ofNat 26684620, Int.ofNat 61275700, Int.negSucc 17625315, Int.negSucc 22501338, Int.ofNat 12129479, Int.ofNat 8055360,
    Int.negSucc 7113232, Int.negSucc 1782975, Int.ofNat 4016240, Int.negSucc 67152, Int.negSucc 2915745, Int.ofNat 1294857, Int.ofNat 1705741, Int.negSucc 2136732,
    Int.negSucc 98461, Int.ofNat 1594029, Int.negSucc 808800, Int.negSucc 420778, Int.ofNat 794745, Int.negSucc 312858, Int.negSucc 425607, Int.ofNat 432158,
    Int.ofNat 135734, Int.negSucc 268673, Int.negSucc 10423, Int.ofNat 123171, Int.negSucc 21334, Int.negSucc 53940, Int.ofNat 21961, Int.ofNat 14965,
    Int.negSucc 13715, Int.ofNat 2220, Int.ofNat 5647, Int.negSucc 2818, Int.negSucc 1409, Int.ofNat 1461, Int.negSucc 364, Int.negSucc 545,
    Int.ofNat 480, Int.negSucc 209, Int.ofNat 6, Int.ofNat 75, Int.negSucc 50, Int.ofNat 34, Int.negSucc 12, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3079678489046, Int.ofNat 6084375102690, Int.negSucc 5437533532806, Int.ofNat 3640315368780, Int.negSucc 1054812980640, Int.negSucc 1047722881399, Int.ofNat 1660586068886, Int.negSucc 932005055728,
    Int.negSucc 161311679654, Int.ofNat 788288963151, Int.negSucc 796521339684, Int.ofNat 498728885113, Int.negSucc 215828776581, Int.ofNat 63752868046, Int.negSucc 11719644150, Int.ofNat 1457556167,
    Int.negSucc 702156198, Int.ofNat 411527814, Int.negSucc 26291668, Int.negSucc 91469082, Int.ofNat 40303191, Int.ofNat 9007631, Int.negSucc 17486415, Int.ofNat 5042891,
    Int.ofNat 5879429, Int.negSucc 4483102, Int.negSucc 924344, Int.ofNat 2522165, Int.negSucc 1359913, Int.negSucc 258426, Int.ofNat 1236594, Int.negSucc 1133437,
    Int.negSucc 83387, Int.ofNat 893127, Int.negSucc 516478, Int.negSucc 36263, Int.ofNat 415779, Int.negSucc 444356, Int.negSucc 132855, Int.ofNat 430519,
    Int.negSucc 17236, Int.negSucc 237210, Int.ofNat 46054, Int.ofNat 104857, Int.negSucc 44172, Int.negSucc 40558, Int.ofNat 28824, Int.ofNat 5852,
    Int.negSucc 10773, Int.ofNat 3273, Int.ofNat 4302, Int.negSucc 2635, Int.negSucc 1451, Int.ofNat 1848, Int.negSucc 818, Int.negSucc 276,
    Int.ofNat 443, Int.negSucc 279, Int.ofNat 92, Int.ofNat 17, Int.negSucc 21, Int.ofNat 21, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1058648252457, Int.ofNat 2109317634870, Int.negSucc 1889208340805, Int.ofNat 1246502453826, Int.negSucc 482007394304, Int.ofNat 208443335147, Int.negSucc 638530410043, Int.ofNat 1322778428340,
    Int.negSucc 1648298552678, Int.ofNat 1423150191200, Int.negSucc 908875580118, Int.ofNat 443902673300, Int.negSucc 169767484723, Int.ofNat 51101172405, Int.negSucc 10597875313, Int.ofNat 36235926,
    Int.ofNat 893344417, Int.negSucc 52819574, Int.negSucc 240320442, Int.ofNat 112950295, Int.ofNat 19218516, Int.negSucc 51593786, Int.ofNat 16707519, Int.ofNat 17131843,
    Int.negSucc 13072876, Int.negSucc 3457385, Int.ofNat 6952172, Int.negSucc 856726, Int.negSucc 3689075, Int.ofNat 2469570, Int.ofNat 1188431, Int.negSucc 2618901,
    Int.ofNat 659760, Int.ofNat 1420791, Int.negSucc 1125215, Int.negSucc 95401, Int.ofNat 679148, Int.negSucc 494899, Int.negSucc 187087, Int.ofNat 475982,
    Int.negSucc 34946, Int.negSucc 260281, Int.ofNat 75629, Int.ofNat 100528, Int.negSucc 53140, Int.negSucc 36684, Int.ofNat 28659, Int.ofNat 9269,
    Int.negSucc 14809, Int.ofNat 4737, Int.ofNat 4950, Int.negSucc 4214, Int.negSucc 258, Int.ofNat 1266, Int.negSucc 557, Int.negSucc 355,
    Int.ofNat 423, Int.negSucc 199, Int.ofNat 10, Int.ofNat 78, Int.negSucc 56, Int.ofNat 37, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2901390466612, Int.ofNat 5037613580440, Int.negSucc 2709087906119, Int.negSucc 719157512675, Int.ofNat 3697673151706, Int.negSucc 4456601533055, Int.ofNat 2657085374206, Int.ofNat 209683758932,
    Int.negSucc 2218455592982, Int.ofNat 2581103974289, Int.negSucc 1838567573837, Int.ofNat 921996325407, Int.negSucc 337902126163, Int.ofNat 93683224505, Int.negSucc 21100009022, Int.ofNat 3337525142,
    Int.ofNat 594562584, Int.negSucc 643510164, Int.ofNat 75446668, Int.ofNat 119820675, Int.negSucc 70699811, Int.negSucc 8260743, Int.ofNat 30727279, Int.negSucc 6476849,
    Int.negSucc 10149614, Int.ofNat 5046074, Int.ofNat 2717109, Int.negSucc 3011587, Int.negSucc 788511, Int.ofNat 2478275, Int.negSucc 556248, Int.negSucc 1842845,
    Int.ofNat 1438981, Int.ofNat 555495, Int.negSucc 1175585, Int.ofNat 446415, Int.ofNat 410023, Int.negSucc 688000, Int.ofNat 81014, Int.ofNat 485598,
    Int.negSucc 189438, Int.negSucc 224570, Int.ofNat 137756, Int.ofNat 72986, Int.negSucc 73604, Int.negSucc 21569, Int.ofNat 34295, Int.ofNat 1807,
    Int.negSucc 14252, Int.ofNat 7221, Int.ofNat 3494, Int.negSucc 4630, Int.ofNat 358, Int.ofNat 1248, Int.negSucc 799, Int.negSucc 192,
    Int.ofNat 421, Int.negSucc 253, Int.ofNat 57, Int.ofNat 57, Int.negSucc 53, Int.ofNat 38, Int.negSucc 16, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5332806775100, Int.ofNat 10161115375599, Int.negSucc 7904243100567, Int.ofNat 3121128663450, Int.ofNat 2791751765902, Int.negSucc 6697967844222, Int.ofNat 6574551429031, Int.negSucc 3366942166613,
    Int.negSucc 170777285502, Int.ofNat 2007857144440, Int.negSucc 2018346677848, Int.ofNat 1218632941720, Int.negSucc 503405571012, Int.ofNat 145031235724, Int.negSucc 30609495586, Int.ofNat 6549583169,
    Int.negSucc 1788117526, Int.ofNat 86329830, Int.ofNat 332715748, Int.negSucc 158528083, Int.negSucc 38854588, Int.ofNat 68166438, Int.negSucc 9035604, Int.negSucc 22022242,
    Int.ofNat 10926314, Int.ofNat 5187458, Int.negSucc 6597156, Int.negSucc 519198, Int.ofNat 3063601, Int.ofNat 175031, Int.negSucc 2076662, Int.ofNat 133875,
    Int.ofNat 1652730, Int.negSucc 879151, Int.negSucc 665386, Int.ofNat 1136680, Int.negSucc 217200, Int.negSucc 845931, Int.ofNat 521424, Int.ofNat 417051,
    Int.negSucc 399788, Int.negSucc 130227, Int.ofNat 199068, Int.ofNat 27706, Int.negSucc 93489, Int.ofNat 2311, Int.ofNat 39544, Int.negSucc 13872,
    Int.negSucc 6450, Int.ofNat 8028, Int.ofNat 112, Int.negSucc 2908, Int.negSucc 68, Int.ofNat 1616, Int.negSucc 1279, Int.ofNat 154,
    Int.ofNat 347, Int.negSucc 342, Int.ofNat 184, Int.negSucc 37, Int.negSucc 2, Int.ofNat 15, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3830376325309, Int.ofNat 7645533172704, Int.negSucc 6793527434877, Int.ofNat 3969046139006, Int.ofNat 234518976498, Int.negSucc 3530265087882, Int.ofNat 4110725790305, Int.negSucc 2306079254116,
    Int.negSucc 31327221464, Int.ofNat 1359260446997, Int.negSucc 1438847073346, Int.ofNat 906668508838, Int.negSucc 392045561928, Int.ofNat 117172622383, Int.negSucc 23182571389, Int.ofNat 3405738310,
    Int.negSucc 1101587774, Int.ofNat 502927933, Int.negSucc 9464706, Int.negSucc 105518404, Int.ofNat 21590164, Int.ofNat 17302266, Int.negSucc 1593912, Int.negSucc 4541643,
    Int.ofNat 6782, Int.ofNat 1887219, Int.negSucc 1015717, Int.negSucc 1263575, Int.ofNat 1271834, Int.ofNat 1213891, Int.negSucc 1893960, Int.negSucc 293676,
    Int.ofNat 1759361, Int.negSucc 759196, Int.negSucc 677071, Int.ofNat 1016221, Int.negSucc 279896, Int.negSucc 674622, Int.ofNat 565096, Int.ofNat 278489,
    Int.negSucc 409156, Int.negSucc 61017, Int.ofNat 203825, Int.negSucc 11282, Int.negSucc 87430, Int.ofNat 20332, Int.ofNat 28853, Int.negSucc 13654,
    Int.negSucc 4476, Int.ofNat 7614, Int.negSucc 472, Int.negSucc 3386, Int.ofNat 1212, Int.ofNat 663, Int.negSucc 982, Int.ofNat 290,
    Int.ofNat 126, Int.negSucc 184, Int.ofNat 111, Int.negSucc 14, Int.negSucc 7, Int.ofNat 14, Int.negSucc 7, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3038697939213, Int.ofNat 5683285497987, Int.negSucc 4099613253133, Int.ofNat 1026946179777, Int.ofNat 2445915800931, Int.negSucc 4313622988934, Int.ofNat 3552864311101, Int.negSucc 1115893678491,
    Int.negSucc 1101059254313, Int.ofNat 1955727472196, Int.negSucc 1626675649409, Int.ofNat 909015441272, Int.negSucc 366596829022, Int.ofNat 108853514401, Int.negSucc 23432421348, Int.ofNat 2735603876,
    Int.ofNat 514567366, Int.negSucc 247391926, Int.negSucc 79217224, Int.ofNat 98501657, Int.negSucc 51859837, Int.negSucc 3454659, Int.ofNat 35901802, Int.negSucc 15288487,
    Int.negSucc 11513224, Int.ofNat 10455958, Int.ofNat 1001066, Int.negSucc 5499134, Int.ofNat 2079965, Int.ofNat 2686785, Int.negSucc 3026186, Int.negSucc 354667,
    Int.ofNat 2391890, Int.negSucc 1042714, Int.negSucc 851455, Int.ofNat 1135681, Int.negSucc 288927, Int.negSucc 614847, Int.ofNat 587511, Int.ofNat 183134,
    Int.negSucc 415727, Int.ofNat 3776, Int.ofNat 200241, Int.negSucc 47274, Int.negSucc 76253, Int.ofNat 32784, Int.ofNat 21565, Int.negSucc 14891,
    Int.negSucc 2797, Int.ofNat 8219, Int.negSucc 2092, Int.negSucc 3033, Int.ofNat 2006, Int.negSucc 118, Int.negSucc 643, Int.ofNat 290,
    Int.ofNat 36, Int.negSucc 105, Int.ofNat 69, Int.ofNat 3, Int.negSucc 15, Int.ofNat 17, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 3791659593485, Int.ofNat 7228136030219, Int.negSucc 5453142557294, Int.ofNat 1450896031586, Int.ofNat 3648259785006, Int.negSucc 7067897723758, Int.ofNat 6912736059096, Int.negSucc 3918008953677,
    Int.ofNat 523254514048, Int.ofNat 1382808343254, Int.negSucc 1601936554152, Int.ofNat 1011502806476, Int.negSucc 429353723927, Int.ofNat 128756965021, Int.negSucc 29730792993, Int.ofNat 6587054920,
    Int.negSucc 1122193386, Int.negSucc 350023901, Int.ofNat 374089544, Int.negSucc 79397843, Int.negSucc 102195712, Int.ofNat 93478066, Int.ofNat 5852127, Int.negSucc 46044566,
    Int.ofNat 14070994, Int.ofNat 15218453, Int.negSucc 12060901, Int.negSucc 3193155, Int.ofNat 7666092, Int.negSucc 680438, Int.negSucc 4772251, Int.ofNat 2487673,
    Int.ofNat 2145913, Int.negSucc 2725944, Int.ofNat 47227, Int.ofNat 1695666, Int.negSucc 1007342, Int.negSucc 578998, Int.ofNat 950451, Int.negSucc 6744,
    Int.negSucc 528990, Int.ofNat 143405, Int.ofNat 202812, Int.negSucc 102064, Int.negSucc 69511, Int.ofNat 56445, Int.ofNat 16003, Int.negSucc 27846,
    Int.ofNat 8020, Int.ofNat 6791, Int.negSucc 5680, Int.negSucc 360, Int.ofNat 1383, Int.negSucc 55, Int.negSucc 904, Int.ofNat 639,
    Int.negSucc 126, Int.negSucc 133, Int.ofNat 177, Int.negSucc 96, Int.ofNat 44, Int.negSucc 11, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1607159198174, Int.ofNat 3501772230567, Int.negSucc 3654750341376, Int.ofNat 2451615433017, Int.ofNat 226448221137, Int.negSucc 3005741965492, Int.ofNat 4272152719629, Int.negSucc 3603279728744,
    Int.ofNat 1913339891787, Int.negSucc 430138145648, Int.negSucc 263786716208, Int.ofNat 328566393907, Int.negSucc 175217156845, Int.ofNat 56169737101, Int.negSucc 12484851093, Int.ofNat 3970745424,
    Int.negSucc 1975320451, Int.ofNat 380696805, Int.ofNat 288009604, Int.negSucc 210563238, Int.negSucc 312796, Int.ofNat 71805360, Int.negSucc 27463720, Int.negSucc 18519846,
    Int.ofNat 17411927, Int.ofNat 2133281, Int.negSucc 8722895, Int.ofNat 1138151, Int.ofNat 4739988, Int.negSucc 1820195, Int.negSucc 2838722, Int.ofNat 2545115,
    Int.ofNat 903124, Int.negSucc 2233897, Int.ofNat 607394, Int.ofNat 1048173, Int.negSucc 1052430, Int.negSucc 79044, Int.ofNat 784593, Int.negSucc 270303,
    Int.negSucc 370736, Int.ofNat 239685, Int.ofNat 116297, Int.negSucc 132560, Int.negSucc 27268, Int.ofNat 64010, Int.negSucc 5048, Int.negSucc 23697,
    Int.ofNat 14389, Int.ofNat 2616, Int.negSucc 6642, Int.ofNat 1341, Int.ofNat 1491, Int.negSucc 1016, Int.negSucc 330, Int.ofNat 685,
    Int.negSucc 397, Int.ofNat 74, Int.ofNat 97, Int.negSucc 95, Int.ofNat 62, Int.negSucc 27, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1128534381029, Int.negSucc 1990006661175, Int.ofNat 1193991034404, Int.negSucc 48962139497, Int.negSucc 931974758828, Int.ofNat 1192447860888, Int.negSucc 645639106718, Int.negSucc 222286106954,
    Int.ofNat 805968436341, Int.negSucc 870992745393, Int.ofNat 600809387943, Int.negSucc 292985729035, Int.ofNat 103367459393, Int.negSucc 27426404068, Int.ofNat 6540932801, Int.negSucc 1616583139,
    Int.ofNat 91131859, Int.ofNat 244181378, Int.negSucc 133613215, Int.ofNat 30011963, Int.ofNat 9603370, Int.negSucc 26168855, Int.ofNat 19372723, Int.ofNat 2566796,
    Int.negSucc 11633674, Int.ofNat 3540299, Int.ofNat 3354202, Int.negSucc 3255951, Int.ofNat 967384, Int.ofNat 1025500, Int.negSucc 1833140, Int.ofNat 925556,
    Int.ofNat 750902, Int.negSucc 1141863, Int.ofNat 272831, Int.ofNat 355975, Int.negSucc 526814, Int.ofNat 262878, Int.ofNat 335025, Int.negSucc 371592,
    Int.negSucc 111335, Int.ofNat 237467, Int.ofNat 10242, Int.negSucc 122769, Int.ofNat 18995, Int.ofNat 51688, Int.negSucc 22899, Int.negSucc 9682,
    Int.ofNat 12715, Int.negSucc 598, Int.negSucc 5210, Int.ofNat 1446, Int.ofNat 1865, Int.negSucc 1960, Int.ofNat 465, Int.ofNat 411,
    Int.negSucc 481, Int.ofNat 261, Int.negSucc 47, Int.negSucc 20, Int.ofNat 31, Int.negSucc 18, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1894163663992, Int.negSucc 3661563085820, Int.ofNat 3089276179771, Int.negSucc 1888893718181, Int.ofNat 452652018809, Int.ofNat 429735758009, Int.negSucc 344357915159, Int.negSucc 352321516242,
    Int.ofNat 954138622753, Int.negSucc 1063096784916, Int.ofNat 779605387752, Int.negSucc 411790937779, Int.ofNat 158908884937, Int.negSucc 43497369904, Int.ofNat 7855690947, Int.negSucc 1071708230,
    Int.ofNat 467169058, Int.negSucc 292513728, Int.ofNat 73503406, Int.ofNat 51050491, Int.negSucc 82826611, Int.ofNat 42329848, Int.ofNat 20546993, Int.negSucc 34677718,
    Int.ofNat 4602648, Int.ofNat 13739909, Int.negSucc 7197949, Int.negSucc 2949793, Int.ofNat 5143892, Int.negSucc 1485798, Int.negSucc 2355794, Int.ofNat 2659387,
    Int.ofNat 4162, Int.negSucc 1719560, Int.ofNat 899212, Int.ofNat 325546, Int.negSucc 689819, Int.ofNat 395477, Int.ofNat 257338, Int.negSucc 443779,
    Int.negSucc 8609, Int.ofNat 259781, Int.negSucc 61620, Int.negSucc 112602, Int.ofNat 48026, Int.ofNat 40484, Int.negSucc 27495, Int.negSucc 8725,
    Int.ofNat 16372, Int.negSucc 3243, Int.negSucc 6061, Int.ofNat 3720, Int.ofNat 483, Int.negSucc 1623, Int.ofNat 541, Int.ofNat 333,
    Int.negSucc 434, Int.ofNat 217, Int.negSucc 1, Int.negSucc 60, Int.ofNat 56, Int.negSucc 31, Int.ofNat 13, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3447490547271, Int.negSucc 6328263225750, Int.ofNat 4441944776522, Int.negSucc 1352907958282, Int.negSucc 1679358373309, Int.ofNat 2921089732661, Int.negSucc 1812896997579, Int.negSucc 456266602278,
    Int.ofNat 2142949254941, Int.negSucc 2443441170048, Int.ofNat 1763163520725, Int.negSucc 909584520555, Int.ofNat 346254704333, Int.negSucc 97387302379, Int.ofNat 19112855511, Int.negSucc 1448261682,
    Int.negSucc 636020966, Int.ofNat 75474014, Int.ofNat 226437517, Int.negSucc 162759860, Int.ofNat 17813762, Int.ofNat 75012152, Int.negSucc 57004693, Int.negSucc 11216401,
    Int.ofNat 30683497, Int.negSucc 6187133, Int.negSucc 10001865, Int.ofNat 6186479, Int.ofNat 2091927, Int.negSucc 4353359, Int.ofNat 901685, Int.ofNat 2580343,
    Int.negSucc 1946750, Int.negSucc 691604, Int.ofNat 1471626, Int.negSucc 509145, Int.negSucc 505012, Int.ofNat 754724, Int.negSucc 74241, Int.negSucc 508036,
    Int.ofNat 214106, Int.ofNat 224007, Int.negSucc 162556, Int.negSucc 70571, Int.ofNat 80434, Int.ofNat 18833, Int.negSucc 35874, Int.ofNat 941,
    Int.ofNat 17373, Int.negSucc 8436, Int.negSucc 4024, Int.ofNat 4897, Int.negSucc 832, Int.negSucc 1308, Int.ofNat 743, Int.ofNat 198,
    Int.negSucc 447, Int.ofNat 274, Int.negSucc 32, Int.negSucc 62, Int.ofNat 68, Int.negSucc 41, Int.ofNat 19, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5608442113941, Int.negSucc 10647349515097, Int.ofNat 8074093866554, Int.negSucc 2624706825170, Int.negSucc 4009796272066, Int.ofNat 8157223166269, Int.negSucc 7569399485060, Int.ofNat 3528855190286,
    Int.ofNat 656351479922, Int.negSucc 2679600280594, Int.ofNat 2533467383675, Int.negSucc 1495711870208, Int.ofNat 616517641596, Int.negSucc 182047500209, Int.ofNat 39804889288, Int.negSucc 7034359994,
    Int.ofNat 741085441, Int.ofNat 360100539, Int.negSucc 285295590, Int.ofNat 10035103, Int.ofNat 152705502, Int.negSucc 96160895, Int.negSucc 36602775, Int.ofNat 63248312,
    Int.negSucc 8879209, Int.negSucc 23221923, Int.ofNat 12952958, Int.ofNat 4882589, Int.negSucc 7587804, Int.negSucc 89502, Int.ofNat 4308027, Int.negSucc 1276584,
    Int.negSucc 2357862, Int.ofNat 1906929, Int.ofNat 550442, Int.negSucc 1658188, Int.ofNat 564925, Int.ofNat 959576, Int.negSucc 785562, Int.negSucc 350174,
    Int.ofNat 531024, Int.ofNat 48755, Int.negSucc 249472, Int.ofNat 15353, Int.ofNat 104968, Int.negSucc 23512, Int.negSucc 38226, Int.ofNat 24313,
    Int.ofNat 4590, Int.negSucc 10233, Int.ofNat 1280, Int.ofNat 2725, Int.negSucc 771, Int.negSucc 1452, Int.ofNat 1382, Int.negSucc 352,
    Int.negSucc 274, Int.ofNat 373, Int.negSucc 203, Int.ofNat 64, Int.ofNat 0, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3382292393688, Int.negSucc 6750539091035, Int.ofNat 5843479175812, Int.negSucc 2806125086778, Int.negSucc 1759762508828, Int.ofNat 5379332514679, Int.negSucc 5998700639455, Int.ofNat 3859913338223,
    Int.negSucc 970496492645, Int.negSucc 868694966195, Int.ofNat 1262663582516, Int.negSucc 860003538818, Int.ofNat 381141584570, Int.negSucc 115746473440, Int.ofNat 25669529830, Int.negSucc 5868354011,
    Int.ofNat 1747240230, Int.negSucc 122880062, Int.negSucc 373207766, Int.ofNat 233650404, Int.ofNat 27225493, Int.negSucc 120436204, Int.ofNat 46431973, Int.ofNat 31593996,
    Int.negSucc 32492354, Int.negSucc 367780, Int.ofNat 13101757, Int.negSucc 3199823, Int.negSucc 4683495, Int.ofNat 1627405, Int.ofNat 2670426, Int.negSucc 1581026,
    Int.negSucc 1436130, Int.ofNat 1808955, Int.negSucc 44982, Int.negSucc 1261964, Int.ofNat 867178, Int.ofNat 486210, Int.negSucc 850760, Int.negSucc 14536,
    Int.ofNat 489764, Int.negSucc 114181, Int.negSucc 208438, Int.ofNat 89251, Int.ofNat 74634, Int.negSucc 53368, Int.negSucc 13651, Int.ofNat 26481,
    Int.negSucc 5781, Int.negSucc 7354, Int.ofNat 4035, Int.ofNat 1229, Int.negSucc 1878, Int.ofNat 96, Int.ofNat 854, Int.negSucc 649,
    Int.ofNat 188, Int.ofNat 96, Int.negSucc 127, Int.ofNat 80, Int.negSucc 33, Int.ofNat 10, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1674480577033, Int.negSucc 3352926394259, Int.ofNat 2965434039389, Int.negSucc 1602250044494, Int.negSucc 496415232092, Int.ofNat 2225431624870, Int.negSucc 2631694757528, Int.ofNat 1773557654558,
    Int.negSucc 519092229420, Int.negSucc 318051539615, Int.ofNat 528918403952, Int.negSucc 375423195662, Int.ofNat 171391976312, Int.negSucc 52829323195, Int.ofNat 10947694790, Int.negSucc 1918611390,
    Int.ofNat 664849837, Int.negSucc 279118621, Int.ofNat 23349459, Int.ofNat 70274789, Int.negSucc 59766759, Int.ofNat 19221927, Int.ofNat 12289167, Int.negSucc 20623568,
    Int.ofNat 7294514, Int.ofNat 5754840, Int.negSucc 5382245, Int.ofNat 1591527, Int.negSucc 118243, Int.negSucc 1726590, Int.ofNat 2543806, Int.negSucc 429247,
    Int.negSucc 1812047, Int.ofNat 1357117, Int.ofNat 258156, Int.negSucc 859301, Int.ofNat 558288, Int.ofNat 141508, Int.negSucc 567016, Int.ofNat 180016,
    Int.ofNat 301372, Int.negSucc 191649, Int.negSucc 113816, Int.ofNat 119249, Int.ofNat 25900, Int.negSucc 55905, Int.ofNat 7642, Int.ofNat 18293,
    Int.negSucc 9027, Int.negSucc 4579, Int.ofNat 4870, Int.ofNat 174, Int.negSucc 2357, Int.ofNat 1289, Int.ofNat 66, Int.negSucc 472,
    Int.ofNat 332, Int.negSucc 91, Int.negSucc 10, Int.ofNat 29, Int.negSucc 17, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 619952124399, Int.ofNat 1137534222083, Int.negSucc 914607147819, Int.ofNat 770158298100, Int.negSucc 866161955652, Int.ofNat 1165568824651, Int.negSucc 1429578094500, Int.ofNat 1419442196389,
    Int.negSucc 1105841782713, Int.ofNat 666879631189, Int.negSucc 305871669325, Int.ofNat 103810470214, Int.negSucc 25016100099, Int.ofNat 3792703938, Int.ofNat 92763430, Int.negSucc 332330152,
    Int.ofNat 28949916, Int.ofNat 91814117, Int.negSucc 13757929, Int.negSucc 72252076, Int.ofNat 66681133, Int.ofNat 4951719, Int.negSucc 49981511, Int.ofNat 24139701,
    Int.ofNat 16229714, Int.negSucc 18861467, Int.ofNat 1533241, Int.ofNat 7559674, Int.negSucc 5795853, Int.negSucc 155517, Int.ofNat 4171118, Int.negSucc 2865002,
    Int.negSucc 1214510, Int.ofNat 2555929, Int.negSucc 593069, Int.negSucc 1015370, Int.ofNat 916763, Int.negSucc 57362, Int.negSucc 562819, Int.ofNat 358106,
    Int.ofNat 193538, Int.negSucc 276200, Int.negSucc 21739, Int.ofNat 137795, Int.negSucc 16785, Int.negSucc 56615, Int.ofNat 22322, Int.ofNat 18994,
    Int.negSucc 18463, Int.negSucc 553, Int.ofNat 7565, Int.negSucc 3128, Int.negSucc 1374, Int.ofNat 1639, Int.negSucc 187, Int.negSucc 578,
    Int.ofNat 509, Int.negSucc 157, Int.negSucc 48, Int.ofNat 94, Int.negSucc 67, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2888195341655, Int.ofNat 5199250725457, Int.negSucc 3463076276485, Int.ofNat 947730979545, Int.ofNat 1201247259686, Int.negSucc 1749780147521, Int.ofNat 552783149388, Int.ofNat 1255000655666,
    Int.negSucc 2340768731005, Int.ofNat 2263575871609, Int.negSucc 1503053278729, Int.ofNat 731385790367, Int.negSucc 265791214482, Int.ofNat 72169244857, Int.negSucc 13654767499, Int.ofNat 682847889,
    Int.ofNat 633969111, Int.ofNat 3970602, Int.negSucc 248354756, Int.ofNat 94815972, Int.ofNat 73946613, Int.negSucc 97304993, Int.ofNat 11694205, Int.ofNat 48626785,
    Int.negSucc 26540612, Int.negSucc 11855912, Int.ofNat 15920137, Int.negSucc 2001295, Int.negSucc 6120153, Int.ofNat 4764555, Int.ofNat 659818, Int.negSucc 3731723,
    Int.ofNat 1695215, Int.ofNat 1521826, Int.negSucc 1761005, Int.ofNat 169946, Int.ofNat 879202, Int.negSucc 714037, Int.negSucc 171883, Int.ofNat 565190,
    Int.negSucc 113108, Int.negSucc 285537, Int.ofNat 133786, Int.ofNat 103275, Int.negSucc 74635, Int.negSucc 31155, Int.ofNat 39748, Int.ofNat 4364,
    Int.negSucc 22122, Int.ofNat 7690, Int.ofNat 5598, Int.negSucc 5537, Int.ofNat 549, Int.ofNat 1504, Int.negSucc 703, Int.negSucc 299,
    Int.ofNat 534, Int.negSucc 271, Int.ofNat 17, Int.ofNat 82, Int.negSucc 77, Int.ofNat 45, Int.negSucc 20, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6921676176009, Int.ofNat 13212561845068, Int.negSucc 10218797167357, Int.ofNat 3696155534518, Int.ofNat 4371668219553, Int.negSucc 9513725218761, Int.ofNat 8937279901597, Int.negSucc 4143233340640,
    Int.negSucc 871648971950, Int.ofNat 3296778854235, Int.negSucc 3104401495661, Int.ofNat 1833556871643, Int.negSucc 756615054288, Int.ofNat 222916127065, Int.negSucc 48019963127, Int.ofNat 8310815690,
    Int.negSucc 1068756813, Int.negSucc 198461718, Int.ofNat 203719298, Int.ofNat 18066332, Int.negSucc 126086758, Int.ofNat 42500590, Int.ofNat 62399354, Int.negSucc 47898765,
    Int.negSucc 12448424, Int.ofNat 26629961, Int.negSucc 6793726, Int.negSucc 8611917, Int.ofNat 7942054, Int.ofNat 1016829, Int.negSucc 5436824, Int.ofNat 1629903,
    Int.ofNat 2876945, Int.negSucc 2451571, Int.negSucc 587139, Int.ofNat 2043668, Int.negSucc 677282, Int.negSucc 1153371, Int.ofNat 896074, Int.ofNat 413189,
    Int.negSucc 606854, Int.negSucc 59625, Int.ofNat 280304, Int.negSucc 12950, Int.negSucc 116424, Int.ofNat 25868, Int.ofNat 46374, Int.negSucc 28568,
    Int.negSucc 6623, Int.ofNat 11442, Int.negSucc 1253, Int.negSucc 2982, Int.ofNat 376, Int.ofNat 1953, Int.negSucc 1597, Int.ofNat 316,
    Int.ofNat 437, Int.negSucc 471, Int.ofNat 247, Int.negSucc 66, Int.negSucc 7, Int.ofNat 20, Int.negSucc 13, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2643148524055, Int.ofNat 5321193836474, Int.negSucc 4663127939983, Int.ofNat 2185597761024, Int.ofNat 1681614438940, Int.negSucc 4853797400422, Int.ofNat 5510527285273, Int.negSucc 3749462579262,
    Int.ofNat 1230935398748, Int.ofNat 469717862448, Int.negSucc 938256607747, Int.ofNat 680487338884, Int.negSucc 310386551977, Int.ofNat 95886287652, Int.negSucc 21498108817, Int.ofNat 4901880381,
    Int.negSucc 1394103067, Int.ofNat 34031980, Int.ofNat 325546611, Int.negSucc 143618790, Int.negSucc 88864627, Int.ofNat 118856608, Int.negSucc 8356480, Int.negSucc 55046731,
    Int.ofNat 27232192, Int.ofNat 11996792, Int.negSucc 15860253, Int.ofNat 1399663, Int.ofNat 5697908, Int.negSucc 2262152, Int.negSucc 2148739, Int.ofNat 1920520,
    Int.ofNat 708767, Int.negSucc 1662504, Int.ofNat 477303, Int.ofNat 981835, Int.negSucc 1018444, Int.negSucc 255341, Int.ofNat 855519, Int.negSucc 126792,
    Int.negSucc 461411, Int.ofNat 171790, Int.ofNat 192715, Int.negSucc 114081, Int.negSucc 62895, Int.ofNat 67449, Int.ofNat 4212, Int.negSucc 28608,
    Int.ofNat 8476, Int.ofNat 7005, Int.negSucc 4901, Int.negSucc 1386, Int.ofNat 2717, Int.negSucc 760, Int.negSucc 726, Int.ofNat 875,
    Int.negSucc 396, Int.ofNat 21, Int.ofNat 104, Int.negSucc 90, Int.ofNat 47, Int.negSucc 19, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 967478380787, Int.ofNat 2022766226591, Int.negSucc 1944344844219, Int.ofNat 1144921262669, Int.ofNat 331768679904, Int.negSucc 1713851441731, Int.ofNat 2207815397324, Int.negSucc 1708086385537,
    Int.ofNat 774526283168, Int.negSucc 42793613958, Int.negSucc 243606002788, Int.ofNat 218604057608, Int.negSucc 108651244921, Int.ofNat 34786206419, Int.negSucc 7622141494, Int.ofNat 1755467941,
    Int.negSucc 696249011, Int.ofNat 159792272, Int.ofNat 104030431, Int.negSucc 112370829, Int.ofNat 20196509, Int.ofNat 39829801, Int.negSucc 31725814, Int.ofNat 1506457,
    Int.ofNat 10801435, Int.negSucc 6014203, Int.ofNat 252159, Int.negSucc 413416, Int.ofNat 426469, Int.ofNat 2189444, Int.negSucc 2552050, Int.negSucc 240855,
    Int.ofNat 2075325, Int.negSucc 987599, Int.negSucc 547892, Int.ofNat 696819, Int.negSucc 313744, Int.negSucc 77083, Int.ofNat 392807, Int.negSucc 210618,
    Int.negSucc 208444, Int.ofNat 209106, Int.ofNat 64010, Int.negSucc 120804, Int.negSucc 557, Int.ofNat 53552, Int.negSucc 15614, Int.negSucc 18037,
    Int.ofNat 12575, Int.ofNat 2659, Int.negSucc 6029, Int.ofNat 1486, Int.ofNat 1621, Int.negSucc 1381, Int.ofNat 229, Int.ofNat 351,
    Int.negSucc 310, Int.ofNat 115, Int.ofNat 1, Int.negSucc 30, Int.ofNat 22, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2321547425698, Int.negSucc 4357584423568, Int.ofNat 3306662564190, Int.negSucc 1421307851042, Int.negSucc 559127421756, Int.ofNat 1471654950562, Int.negSucc 868549218727, Int.negSucc 524582515327,
    Int.ofNat 1567641256272, Int.negSucc 1715026446635, Int.ofNat 1223372705977, Int.negSucc 626902449143, Int.ofNat 235900507548, Int.negSucc 65029712674, Int.ofNat 13033695554, Int.negSucc 1848733241,
    Int.ofNat 123416471, Int.ofNat 44745924, Int.negSucc 39050027, Int.ofNat 11372288, Int.ofNat 18386212, Int.negSucc 22561183, Int.ofNat 8345919, Int.ofNat 6822741,
    Int.negSucc 12227526, Int.ofNat 5808495, Int.ofNat 1984477, Int.negSucc 5368818, Int.ofNat 4891062, Int.negSucc 327593, Int.negSucc 4256159, Int.ofNat 3380508,
    Int.ofNat 1028586, Int.negSucc 2654158, Int.ofNat 753879, Int.ofNat 828741, Int.negSucc 840617, Int.ofNat 236161, Int.ofNat 361351, Int.negSucc 436940,
    Int.negSucc 25732, Int.ofNat 279763, Int.negSucc 62063, Int.negSucc 124865, Int.ofNat 54206, Int.ofNat 47418, Int.negSucc 38269, Int.negSucc 10604,
    Int.ofNat 20625, Int.negSucc 3096, Int.negSucc 6998, Int.ofNat 3681, Int.ofNat 1415, Int.negSucc 2147, Int.ofNat 541, Int.ofNat 610,
    Int.negSucc 672, Int.ofNat 293, Int.negSucc 4, Int.negSucc 89, Int.ofNat 78, Int.negSucc 43, Int.ofNat 19, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5551670132708, Int.negSucc 10397233555299, Int.ofNat 7764584842348, Int.negSucc 2915507401264, Int.negSucc 2463976695917, Int.ofNat 5450102910432, Int.negSucc 4591018985307, Int.ofNat 1277955625058,
    Int.ofNat 1763899029935, Int.negSucc 2898578828135, Int.ofNat 2374333276770, Int.negSucc 1316798092598, Int.ofNat 524884757541, Int.negSucc 151523660574, Int.ofNat 31162040528, Int.negSucc 4117171397,
    Int.ofNat 101698692, Int.ofNat 19794774, Int.ofNat 51040203, Int.ofNat 2827756, Int.negSucc 26318353, Int.ofNat 13725264, Int.ofNat 8835306, Int.negSucc 20794850,
    Int.ofNat 6403968, Int.ofNat 10263271, Int.negSucc 9826403, Int.ofNat 2025295, Int.ofNat 4365271, Int.negSucc 6209045, Int.ofNat 1464601, Int.ofNat 4068909,
    Int.negSucc 3284679, Int.negSucc 817672, Int.ofNat 2117746, Int.negSucc 806975, Int.negSucc 519771, Int.ofNat 886014, Int.negSucc 259858, Int.negSucc 474739,
    Int.ofNat 357499, Int.ofNat 168970, Int.negSucc 233169, Int.negSucc 25358, Int.ofNat 107941, Int.negSucc 11268, Int.negSucc 42697, Int.ofNat 11718,
    Int.ofNat 18427, Int.negSucc 12452, Int.negSucc 3225, Int.ofNat 6955, Int.negSucc 2351, Int.negSucc 1122, Int.ofNat 1264, Int.negSucc 216,
    Int.negSucc 336, Int.ofNat 293, Int.negSucc 88, Int.negSucc 32, Int.ofNat 56, Int.negSucc 39, Int.ofNat 19, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5730940632126, Int.negSucc 11140245531212, Int.ofNat 8935671812153, Int.negSucc 3288195727242, Int.negSucc 4306348276485, Int.ofNat 9618990031294, Int.negSucc 9629952344144, Int.ofNat 5334953452590,
    Int.negSucc 387821823866, Int.negSucc 2352432805811, Int.ofNat 2579581188001, Int.negSucc 1614300012304, Int.ofNat 686721515992, Int.negSucc 205393339536, Int.ofNat 45023139278, Int.negSucc 8768293302,
    Int.ofNat 1708531234, Int.ofNat 79277085, Int.negSucc 335190818, Int.ofNat 85688969, Int.ofNat 111232026, Int.negSucc 72363090, Int.negSucc 40687095, Int.ofNat 46530527,
    Int.ofNat 10039133, Int.negSucc 28639199, Int.ofNat 7620528, Int.ofNat 13426454, Int.negSucc 13253136, Int.negSucc 2093230, Int.ofNat 10676032, Int.negSucc 3849529,
    Int.negSucc 5153500, Int.ofNat 4847780, Int.ofNat 679964, Int.negSucc 3154681, Int.ofNat 1181906, Int.ofNat 1273162, Int.negSucc 1258584, Int.negSucc 200244,
    Int.ofNat 740690, Int.negSucc 140226, Int.negSucc 288298, Int.ofNat 121008, Int.ofNat 97959, Int.negSucc 73683, Int.negSucc 27807, Int.ofNat 46955,
    Int.negSucc 10429, Int.negSucc 12050, Int.ofNat 8651, Int.negSucc 510, Int.negSucc 1205, Int.negSucc 456, Int.ofNat 1273, Int.negSucc 722,
    Int.negSucc 20, Int.ofNat 322, Int.negSucc 275, Int.ofNat 141, Int.negSucc 49, Int.ofNat 9, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p4 : List (List Int) := [
  [
    Int.negSucc 601837868228, Int.ofNat 740103474938, Int.ofNat 234838986239, Int.negSucc 791376611708, Int.ofNat 238380888820, Int.ofNat 1254093371910, Int.negSucc 2748677065601, Int.ofNat 3324729094158,
    Int.negSucc 2802263900058, Int.ofNat 1728302454639, Int.negSucc 774549262180, Int.ofNat 240722690397, Int.negSucc 47452028521, Int.ofNat 5279100162, Int.ofNat 478697494, Int.negSucc 1674582397,
    Int.ofNat 1192262566, Int.negSucc 174540821, Int.negSucc 244795003, Int.ofNat 141197861, Int.ofNat 48436092, Int.negSucc 90055979, Int.ofNat 6555196, Int.ofNat 49023959,
    Int.negSucc 22555499, Int.negSucc 16289180, Int.ofNat 19930606, Int.negSucc 2556503, Int.negSucc 10222391, Int.ofNat 8061730, Int.ofNat 2260514, Int.negSucc 6617242,
    Int.ofNat 1707580, Int.ofNat 3218407, Int.negSucc 2502223, Int.negSucc 609760, Int.ofNat 1786015, Int.negSucc 541183, Int.negSucc 838038, Int.ofNat 668831,
    Int.ofNat 227318, Int.negSucc 399104, Int.negSucc 17507, Int.ofNat 188401, Int.negSucc 29070, Int.negSucc 86591, Int.ofNat 43603, Int.ofNat 21354,
    Int.negSucc 25869, Int.ofNat 2247, Int.ofNat 7545, Int.negSucc 2415, Int.negSucc 2713, Int.ofNat 2522, Int.negSucc 195, Int.negSucc 1061,
    Int.ofNat 936, Int.negSucc 373, Int.negSucc 2, Int.ofNat 115, Int.negSucc 95, Int.ofNat 52, Int.negSucc 22, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6833467158600, Int.ofNat 13022418099735, Int.negSucc 10113881604134, Int.ofNat 3959243564771, Int.ofNat 3537674168545, Int.negSucc 8259373401662, Int.ofNat 7708017149969, Int.negSucc 3341228452425,
    Int.negSucc 1152272611514, Int.ofNat 3238715690351, Int.negSucc 2949787954996, Int.ofNat 1720029970851, Int.negSucc 705409271560, Int.ofNat 207048691301, Int.negSucc 44169959137, Int.ofNat 7382635002,
    Int.negSucc 936525207, Int.negSucc 110078180, Int.ofNat 160175936, Int.negSucc 27223998, Int.negSucc 63454328, Int.ofNat 30997270, Int.ofNat 29535609, Int.negSucc 22983208,
    Int.negSucc 10539127, Int.ofNat 17083656, Int.negSucc 3212696, Int.negSucc 8567014, Int.ofNat 7976306, Int.ofNat 1424140, Int.negSucc 6253874, Int.ofNat 1847422,
    Int.ofNat 2884095, Int.negSucc 2390716, Int.negSucc 472987, Int.ofNat 1821279, Int.negSucc 574056, Int.negSucc 1049083, Int.ofNat 720009, Int.ofNat 450468,
    Int.negSucc 477452, Int.negSucc 150557, Int.ofNat 241302, Int.ofNat 43524, Int.negSucc 120105, Int.ofNat 3244, Int.ofNat 51845, Int.negSucc 15149,
    Int.negSucc 15538, Int.ofNat 8953, Int.ofNat 4512, Int.negSucc 5544, Int.ofNat 175, Int.ofNat 2681, Int.negSucc 1897, Int.ofNat 259,
    Int.ofNat 516, Int.negSucc 484, Int.ofNat 216, Int.negSucc 33, Int.negSucc 28, Int.ofNat 29, Int.negSucc 16, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3019875344739, Int.ofNat 5903027993789, Int.negSucc 4827635000599, Int.ofNat 1956666461235, Int.ofNat 1969964440011, Int.negSucc 4761751825475, Int.ofNat 4829866861434, Int.negSucc 2663776321887,
    Int.ofNat 142744617922, Int.ofNat 1252056736006, Int.negSucc 1355432909239, Int.ofNat 846000268803, Int.negSucc 359219112249, Int.ofNat 106757432749, Int.negSucc 23024170548, Int.ofNat 4533247880,
    Int.negSucc 1048680012, Int.ofNat 37142299, Int.ofNat 202573255, Int.negSucc 86658618, Int.negSucc 56531298, Int.ofNat 62195887, Int.ofNat 9037733, Int.negSucc 35995568,
    Int.ofNat 10404633, Int.ofNat 13443952, Int.negSucc 12756337, Int.ofNat 456579, Int.ofNat 6457484, Int.negSucc 3837926, Int.negSucc 1511448, Int.ofNat 2525716,
    Int.negSucc 146869, Int.negSucc 1178334, Int.ofNat 537509, Int.ofNat 522948, Int.negSucc 656533, Int.negSucc 169981, Int.ofNat 570291, Int.negSucc 8944,
    Int.negSucc 372423, Int.ofNat 72420, Int.ofNat 191857, Int.negSucc 77081, Int.negSucc 72911, Int.ofNat 50654, Int.ofNat 17764, Int.negSucc 24210,
    Int.negSucc 1116, Int.ofNat 10342, Int.negSucc 3317, Int.negSucc 2732, Int.ofNat 2707, Int.negSucc 542, Int.negSucc 567, Int.ofNat 502,
    Int.negSucc 149, Int.negSucc 34, Int.ofNat 55, Int.negSucc 24, Int.ofNat 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3291079796789, Int.ofNat 6446501650665, Int.negSucc 5368970112556, Int.ofNat 2453303440901, Int.ofNat 1637257688098, Int.negSucc 4742119457053, Int.ofNat 5173730078033, Int.negSucc 3246770466617,
    Int.ofNat 739678137212, Int.ofNat 815456839480, Int.negSucc 1119862234666, Int.ofNat 753543371131, Int.negSucc 334136136467, Int.ofNat 102379165898, Int.negSucc 22336420746, Int.ofNat 4214254284,
    Int.negSucc 938904151, Int.ofNat 82469332, Int.ofNat 145996935, Int.negSucc 88204870, Int.negSucc 27903948, Int.ofNat 54766028, Int.negSucc 6555862, Int.negSucc 22331459,
    Int.ofNat 12554573, Int.ofNat 2153287, Int.negSucc 5872025, Int.ofNat 2031807, Int.ofNat 801873, Int.ofNat 54435, Int.negSucc 830254, Int.negSucc 341858,
    Int.ofNat 1424946, Int.negSucc 616531, Int.negSucc 752676, Int.ofNat 823539, Int.negSucc 93941, Int.negSucc 373649, Int.ofNat 396028, Int.negSucc 43174,
    Int.negSucc 276881, Int.ofNat 162127, Int.ofNat 103061, Int.negSucc 114400, Int.negSucc 25367, Int.ofNat 63009, Int.negSucc 4432, Int.negSucc 28680,
    Int.ofNat 13092, Int.ofNat 5657, Int.negSucc 6561, Int.ofNat 633, Int.ofNat 1701, Int.negSucc 651, Int.negSucc 475, Int.ofNat 575,
    Int.negSucc 212, Int.negSucc 50, Int.ofNat 111, Int.negSucc 76, Int.ofNat 34, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4023329849750, Int.negSucc 7465970358293, Int.ofNat 5470819224230, Int.negSucc 2097219909118, Int.negSucc 1311864917820, Int.ofNat 2811045638678, Int.negSucc 1717810276113, Int.negSucc 694283396251,
    Int.ofNat 2498150209157, Int.negSucc 2787222894371, Int.ofNat 1998612661106, Int.negSucc 1026455505872, Int.ofNat 387649022512, Int.negSucc 107729760753, Int.ofNat 21580927481, Int.negSucc 2607588883,
    Int.negSucc 125952412, Int.ofNat 76648252, Int.ofNat 54957802, Int.negSucc 35758294, Int.negSucc 3168114, Int.ofNat 20107286, Int.negSucc 8355892, Int.negSucc 6540833,
    Int.ofNat 3519779, Int.ofNat 1828188, Int.ofNat 83153, Int.negSucc 2830312, Int.ofNat 2129162, Int.ofNat 1230738, Int.negSucc 3451719, Int.ofNat 1823063,
    Int.ofNat 1621043, Int.negSucc 2530296, Int.ofNat 373274, Int.ofNat 1285052, Int.negSucc 874007, Int.negSucc 63472, Int.ofNat 474362, Int.negSucc 345402,
    Int.negSucc 77326, Int.ofNat 271369, Int.negSucc 57740, Int.negSucc 140604, Int.ofNat 68596, Int.ofNat 58863, Int.negSucc 52887, Int.negSucc 12284,
    Int.ofNat 28600, Int.negSucc 4851, Int.negSucc 9849, Int.ofNat 5506, Int.ofNat 1882, Int.negSucc 3219, Int.ofNat 939, Int.ofNat 796,
    Int.negSucc 972, Int.ofNat 459, Int.negSucc 36, Int.negSucc 114, Int.ofNat 108, Int.negSucc 62, Int.ofNat 27, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8815987823511, Int.negSucc 16737123411208, Int.ofNat 12888699324024, Int.negSucc 4972581154781, Int.negSucc 4552711378127, Int.ofNat 10532151532154, Int.negSucc 9868875460828, Int.ofNat 4400828752685,
    Int.ofNat 1256806834248, Int.negSucc 3925361035562, Int.ofNat 3622881719197, Int.negSucc 2125462744425, Int.ofNat 875600537649, Int.negSucc 257695167406, Int.ofNat 54502064275, Int.negSucc 8609463852,
    Int.ofNat 974748816, Int.ofNat 49842587, Int.negSucc 117601398, Int.ofNat 47093579, Int.ofNat 41933856, Int.negSucc 38621032, Int.negSucc 12776405, Int.ofNat 18650813,
    Int.negSucc 1077825, Int.negSucc 3979486, Int.ofNat 2034490, Int.ofNat 681960, Int.negSucc 384214, Int.negSucc 2708534, Int.ofNat 1871793, Int.ofNat 2321902,
    Int.negSucc 3148422, Int.ofNat 61476, Int.ofNat 2125958, Int.negSucc 1388576, Int.negSucc 399193, Int.ofNat 1156945, Int.negSucc 461234, Int.negSucc 504061,
    Int.ofNat 509099, Int.ofNat 107667, Int.negSucc 316292, Int.ofNat 37712, Int.ofNat 142150, Int.negSucc 53103, Int.negSucc 49075, Int.ofNat 33317,
    Int.ofNat 14359, Int.negSucc 19792, Int.ofNat 961, Int.ofNat 8158, Int.negSucc 4409, Int.negSucc 729, Int.ofNat 1904, Int.negSucc 798,
    Int.negSucc 160, Int.ofNat 359, Int.negSucc 195, Int.ofNat 34, Int.ofNat 28, Int.negSucc 31, Int.ofNat 18, Int.negSucc 8,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2382663558515, Int.negSucc 5173980494487, Int.ofNat 5083599189007, Int.negSucc 2346894461734, Int.negSucc 2905066822380, Int.ofNat 7760005208620, Int.negSucc 9228469527305, Int.ofNat 6961449079973,
    Int.negSucc 3147927491564, Int.ofNat 228247385995, Int.ofNat 904123463062, Int.negSucc 814904373808, Int.ofNat 401334218143, Int.negSucc 128613760126, Int.ofNat 30283813137, Int.negSucc 8051467204,
    Int.ofNat 2602163090, Int.negSucc 83890167, Int.negSucc 550558032, Int.ofNat 208571277, Int.ofNat 146724676, Int.negSucc 152076167, Int.negSucc 18268647, Int.ofNat 77710591,
    Int.negSucc 13996502, Int.negSucc 30908819, Int.ofNat 16406790, Int.ofNat 10649962, Int.negSucc 14468467, Int.negSucc 1254957, Int.ofNat 11309542, Int.negSucc 4752834,
    Int.negSucc 5642656, Int.ofNat 6271733, Int.ofNat 492239, Int.negSucc 4101822, Int.ofNat 1607700, Int.ofNat 1523259, Int.negSucc 1526227, Int.negSucc 82095,
    Int.ofNat 791320, Int.negSucc 312325, Int.negSucc 234278, Int.ofNat 217388, Int.ofNat 48020, Int.negSucc 121148, Int.ofNat 10052, Int.ofNat 65434,
    Int.negSucc 39780, Int.negSucc 6941, Int.ofNat 18619, Int.negSucc 7269, Int.negSucc 1438, Int.ofNat 1681, Int.ofNat 588, Int.negSucc 1320,
    Int.ofNat 694, Int.ofNat 18, Int.negSucc 299, Int.ofNat 269, Int.negSucc 155, Int.ofNat 69, Int.negSucc 25, Int.ofNat 7,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12367055830297, Int.ofNat 23481046867853, Int.negSucc 17987739073780, Int.ofNat 6618564742311, Int.ofNat 6929453499148, Int.negSucc 15053506470749, Int.ofNat 13397845945386, Int.negSucc 4987135537165,
    Int.negSucc 3234261506713, Int.ofNat 6735023797826, Int.negSucc 5828021823045, Int.ofNat 3316114429184, Int.negSucc 1338515723552, Int.ofNat 388566848058, Int.negSucc 82300320992, Int.ofNat 13558196179,
    Int.negSucc 1585731695, Int.negSucc 243121461, Int.ofNat 269867008, Int.negSucc 23972551, Int.negSucc 118649394, Int.ofNat 50573838, Int.ofNat 48642934, Int.negSucc 34139568,
    Int.negSucc 12407548, Int.ofNat 16757644, Int.negSucc 590114, Int.negSucc 8164414, Int.ofNat 2554758, Int.ofNat 6423632, Int.negSucc 4202711, Int.negSucc 4139287,
    Int.ofNat 5315719, Int.ofNat 347339, Int.negSucc 3846936, Int.ofNat 1873359, Int.ofNat 1518565, Int.negSucc 2014452, Int.ofNat 26291, Int.ofNat 1190787,
    Int.negSucc 490139, Int.negSucc 431781, Int.ofNat 340641, Int.ofNat 138058, Int.negSucc 195584, Int.negSucc 30727, Int.ofNat 117462, Int.negSucc 34893,
    Int.negSucc 32554, Int.ofNat 24153, Int.ofNat 2279, Int.negSucc 6826, Int.negSucc 1294, Int.ofNat 5244, Int.negSucc 2942, Int.negSucc 298,
    Int.ofNat 1505, Int.negSucc 1133, Int.ofNat 443, Int.negSucc 36, Int.negSucc 83, Int.ofNat 73, Int.negSucc 39, Int.ofNat 16,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 5745513566446, Int.ofNat 11552779659375, Int.negSucc 10117058605855, Int.ofNat 4770582510613, Int.ofNat 3616025084355, Int.negSucc 10615777373206, Int.ofNat 12268637307092, Int.negSucc 8648578419923,
    Int.ofNat 3226801791615, Int.ofNat 582901682061, Int.negSucc 1781274946073, Int.ofNat 1367162261583, Int.negSucc 640311753632, Int.ofNat 201285112008, Int.negSucc 45268374225, Int.ofNat 9894414965,
    Int.negSucc 2738984537, Int.ofNat 189968652, Int.ofNat 512311973, Int.negSucc 254180787, Int.negSucc 116326252, Int.ofNat 165497850, Int.ofNat 1065009, Int.negSucc 78997493,
    Int.ofNat 23892927, Int.ofNat 27198047, Int.negSucc 21114454, Int.negSucc 6093357, Int.ofNat 15538985, Int.negSucc 1768634, Int.negSucc 10739079, Int.ofNat 6088824,
    Int.ofNat 4692551, Int.negSucc 6645410, Int.ofNat 283456, Int.ofNat 4280919, Int.negSucc 2282954, Int.negSucc 1565855, Int.ofNat 1987261, Int.ofNat 44814,
    Int.negSucc 1005008, Int.ofNat 291586, Int.ofNat 393952, Int.negSucc 245439, Int.negSucc 127693, Int.ofNat 169946, Int.negSucc 8799, Int.negSucc 68227,
    Int.ofNat 30707, Int.ofNat 11818, Int.negSucc 12712, Int.negSucc 1971, Int.ofNat 6878, Int.negSucc 2632, Int.negSucc 1625, Int.ofNat 2408,
    Int.negSucc 1281, Int.ofNat 205, Int.ofNat 227, Int.negSucc 242, Int.ofNat 140, Int.negSucc 60, Int.ofNat 20, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 12277896869762, Int.negSucc 23248232326529, Int.ofNat 17840103648396, Int.negSucc 7040180108647, Int.negSucc 5641697162724, Int.ofNat 13269265777153, Int.negSucc 11934783664588, Int.ofNat 4426811601662,
    Int.ofNat 2947482461321, Int.negSucc 6085184312291, Int.ofNat 5262181213468, Int.negSucc 2997694901837, Int.ofNat 1213570476639, Int.negSucc 353648751347, Int.ofNat 74500929770, Int.negSucc 11541993007,
    Int.ofNat 1074927879, Int.ofNat 168870829, Int.negSucc 135473816, Int.ofNat 15233981, Int.ofNat 64897442, Int.negSucc 29908827, Int.negSucc 29712054, Int.ofNat 19345873,
    Int.ofNat 8091350, Int.negSucc 8949574, Int.ofNat 406919, Int.ofNat 4193953, Int.negSucc 1560620, Int.negSucc 3902290, Int.ofNat 2566693, Int.ofNat 2868194,
    Int.negSucc 3359641, Int.negSucc 449364, Int.ofNat 2611518, Int.negSucc 1281074, Int.negSucc 1076556, Int.ofNat 1507937, Int.negSucc 12365, Int.negSucc 927639,
    Int.ofNat 302634, Int.ofNat 432539, Int.negSucc 257624, Int.negSucc 180286, Int.ofNat 184194, Int.ofNat 39153, Int.negSucc 99233, Int.ofNat 13047,
    Int.ofNat 37592, Int.negSucc 15850, Int.negSucc 11902, Int.ofNat 11987, Int.negSucc 87, Int.negSucc 5468, Int.ofNat 3520, Int.negSucc 218,
    Int.negSucc 1143, Int.ofNat 926, Int.negSucc 348, Int.ofNat 4, Int.ofNat 89, Int.negSucc 72, Int.ofNat 37, Int.negSucc 15,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4597626998523, Int.negSucc 9239039333816, Int.ofNat 7997977199225, Int.negSucc 3471261385741, Int.negSucc 3494474627615, Int.ofNat 9082322762610, Int.negSucc 10039803587882, Int.ofNat 6652515852170,
    Int.negSucc 2009779225619, Int.negSucc 1040123769772, Int.ofNat 1812346792378, Int.negSucc 1281729043750, Int.ofNat 578306256069, Int.negSucc 177789330953, Int.ofNat 39595438388, Int.negSucc 8697062685,
    Int.ofNat 2373510663, Int.negSucc 119085596, Int.negSucc 462098370, Int.ofNat 204363970, Int.ofNat 115234533, Int.negSucc 138560860, Int.negSucc 9419112, Int.ofNat 68373854,
    Int.negSucc 16899258, Int.negSucc 25003060, Int.ofNat 17177630, Int.ofNat 6252751, Int.negSucc 12873287, Int.ofNat 805805, Int.ofNat 8770012, Int.negSucc 4289198,
    Int.negSucc 4123053, Int.ofNat 5030158, Int.ofNat 175842, Int.negSucc 3440106, Int.ofNat 1547619, Int.ofNat 1413842, Int.negSucc 1454406, Int.negSucc 247500,
    Int.ofNat 843550, Int.negSucc 136493, Int.negSucc 381513, Int.ofNat 187668, Int.ofNat 121434, Int.negSucc 128336, Int.negSucc 8800, Int.ofNat 57718,
    Int.negSucc 17141, Int.negSucc 17078, Int.ofNat 13624, Int.ofNat 1126, Int.negSucc 6126, Int.ofNat 2885, Int.ofNat 657, Int.negSucc 1524,
    Int.ofNat 859, Int.negSucc 151, Int.negSucc 136, Int.ofNat 146, Int.negSucc 82, Int.ofNat 33, Int.negSucc 10, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8777369566440, Int.ofNat 16560996415158, Int.negSucc 12587103263182, Int.ofNat 4859681414870, Int.ofNat 4016049663184, Int.negSucc 9141199009991, Int.ofNat 7905594531408, Int.negSucc 2460566865811,
    Int.negSucc 2675557345357, Int.ofNat 4689624871728, Int.negSucc 3908805348590, Int.ofNat 2185778512121, Int.negSucc 874136471663, Int.ofNat 252553845475, Int.negSucc 52811183954, Int.ofNat 7985096839,
    Int.negSucc 631255189, Int.negSucc 139593315, Int.ofNat 72212566, Int.ofNat 4378381, Int.negSucc 42912589, Int.ofNat 12399919, Int.ofNat 22730773, Int.negSucc 9696977,
    Int.negSucc 7917872, Int.ofNat 5314551, Int.ofNat 1017992, Int.negSucc 3045557, Int.ofNat 595367, Int.ofNat 2866156, Int.negSucc 1414941, Int.negSucc 2241805,
    Int.ofNat 2118910, Int.ofNat 570728, Int.negSucc 1766604, Int.ofNat 690018, Int.ofNat 808588, Int.negSucc 905182, Int.negSucc 155779, Int.ofNat 655952,
    Int.negSucc 110388, Int.negSucc 363439, Int.ofNat 167245, Int.ofNat 143095, Int.negSucc 115006, Int.negSucc 44200, Int.ofNat 65718, Int.ofNat 5946,
    Int.negSucc 36396, Int.ofNat 12770, Int.ofNat 10150, Int.negSucc 10049, Int.ofNat 1081, Int.ofNat 3017, Int.negSucc 1816, Int.negSucc 189,
    Int.ofNat 847, Int.negSucc 541, Int.ofNat 115, Int.ofNat 87, Int.negSucc 110, Int.ofNat 71, Int.negSucc 34, Int.ofNat 13,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3725531885792, Int.ofNat 7558285999670, Int.negSucc 6647444729013, Int.ofNat 2891199039466, Int.ofNat 3047706664468, Int.negSucc 7868076726376, Int.ofNat 8711518664650, Int.negSucc 5786203891823,
    Int.ofNat 1757784324247, Int.ofNat 896146918176, Int.negSucc 1571967552664, Int.ofNat 1113016176515, Int.negSucc 502205740225, Int.ofNat 154422583583, Int.negSucc 34636369480, Int.ofNat 7843108554,
    Int.negSucc 2183914934, Int.ofNat 83833292, Int.ofNat 437710920, Int.negSucc 178215167, Int.negSucc 113392560, Int.ofNat 124197392, Int.ofNat 12654974, Int.negSucc 62800326,
    Int.ofNat 13689558, Int.ofNat 24107350, Int.negSucc 15385404, Int.negSucc 6273828, Int.ofNat 11392876, Int.negSucc 414303, Int.negSucc 7505686, Int.ofNat 3392580,
    Int.ofNat 3562558, Int.negSucc 4002513, Int.negSucc 394064, Int.ofNat 2779214, Int.negSucc 949983, Int.negSucc 1325763, Int.ofNat 1058236, Int.ofNat 355271,
    Int.negSucc 678952, Int.ofNat 55803, Int.ofNat 288182, Int.negSucc 94026, Int.negSucc 114827, Int.ofNat 78205, Int.ofNat 34272, Int.negSucc 57104,
    Int.ofNat 14642, Int.ofNat 14317, Int.negSucc 11727, Int.ofNat 1050, Int.ofNat 2313, Int.negSucc 330, Int.negSucc 1353, Int.ofNat 1198,
    Int.negSucc 350, Int.negSucc 195, Int.ofNat 302, Int.negSucc 209, Int.ofNat 102, Int.negSucc 39, Int.ofNat 11, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7252102777440, Int.negSucc 13896425471003, Int.ofNat 10892345220392, Int.negSucc 4227331653380, Int.negSucc 4035711077220, Int.ofNat 9230061670190, Int.negSucc 8497127499538, Int.ofNat 3492320479135,
    Int.ofNat 1586177419341, Int.negSucc 3877908351548, Int.ofNat 3460669555778, Int.negSucc 1998786504431, Int.ofNat 813846044887, Int.negSucc 237332300297, Int.ofNat 50720127482, Int.negSucc 8925447429,
    Int.ofNat 1343063896, Int.ofNat 132531629, Int.negSucc 255594469, Int.ofNat 46676360, Int.ofNat 95219469, Int.negSucc 53786269, Int.negSucc 31563243, Int.ofNat 33014345,
    Int.ofNat 5106508, Int.negSucc 16230476, Int.ofNat 3944004, Int.ofNat 6759098, Int.negSucc 4720744, Int.negSucc 2982671, Int.ofNat 3955339, Int.ofNat 937900,
    Int.negSucc 3097917, Int.ofNat 721020, Int.ofNat 1765406, Int.negSucc 1298477, Int.negSucc 672306, Int.ofNat 1137886, Int.ofNat 29790, Int.negSucc 688806,
    Int.ofNat 190937, Int.ofNat 280245, Int.negSucc 121382, Int.negSucc 135379, Int.ofNat 90090, Int.ofNat 58844, Int.negSucc 78017, Int.ofNat 11097,
    Int.ofNat 23711, Int.negSucc 11711, Int.negSucc 3602, Int.ofNat 3224, Int.ofNat 2814, Int.negSucc 4497, Int.ofNat 2143, Int.ofNat 310,
    Int.negSucc 1136, Int.ofNat 853, Int.negSucc 362, Int.ofNat 67, Int.ofNat 30, Int.negSucc 36, Int.ofNat 20, Int.negSucc 8,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1007567505830, Int.negSucc 2117614981534, Int.ofNat 2066256863993, Int.negSucc 1244512549555, Int.negSucc 388228993110, Int.ofNat 2070733946512, Int.negSucc 2881955688008, Int.ofNat 2534481011172,
    Int.negSucc 1512784911245, Int.ofNat 539356196769, Int.negSucc 8365320637, Int.negSucc 123661800311, Int.ofNat 82688665230, Int.negSucc 29598144792, Int.ofNat 6782600140, Int.negSucc 1667799935,
    Int.ofNat 719552557, Int.negSucc 164992925, Int.negSucc 111283163, Int.ofNat 105073734, Int.ofNat 4593051, Int.negSucc 53086270, Int.ofNat 16432605, Int.ofNat 20617584,
    Int.negSucc 14988352, Int.negSucc 3922364, Int.ofNat 8940395, Int.negSucc 1704902, Int.negSucc 4774895, Int.ofNat 2862696, Int.ofNat 2285110, Int.negSucc 2944555,
    Int.negSucc 203774, Int.ofNat 2128301, Int.negSucc 905881, Int.negSucc 1097309, Int.ofNat 1121115, Int.ofNat 267291, Int.negSucc 774758, Int.ofNat 110108,
    Int.ofNat 339278, Int.negSucc 95292, Int.negSucc 176546, Int.ofNat 95948, Int.ofNat 75259, Int.negSucc 90393, Int.ofNat 13254, Int.ofNat 24669,
    Int.negSucc 10908, Int.negSucc 5049, Int.ofNat 3037, Int.ofNat 4563, Int.negSucc 6268, Int.ofNat 2963, Int.ofNat 328, Int.negSucc 1457,
    Int.ofNat 1119, Int.negSucc 491, Int.ofNat 106, Int.ofNat 26, Int.negSucc 39, Int.ofNat 23, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5601623391568, Int.ofNat 10788946605783, Int.negSucc 8682420889323, Int.ofNat 3895878384894, Int.ofNat 2230410713787, Int.negSucc 6410746510347, Int.ofNat 6449054031547, Int.negSucc 3258623925790,
    Int.negSucc 318635489707, Int.ofNat 2167834107679, Int.negSucc 2147801380436, Int.ofNat 1301554806939, Int.negSucc 546808551783, Int.ofNat 162598290471, Int.negSucc 34651534461, Int.ofNat 5930069138,
    Int.negSucc 1014182422, Int.ofNat 42798175, Int.ofNat 156292001, Int.negSucc 83762906, Int.negSucc 36343197, Int.ofNat 53268232, Int.ofNat 1524524, Int.negSucc 24773601,
    Int.ofNat 7486903, Int.ofNat 8072121, Int.negSucc 7304858, Int.negSucc 1088520, Int.ofNat 4787567, Int.negSucc 799724, Int.negSucc 2779088, Int.ofNat 1435621,
    Int.ofNat 1136660, Int.negSucc 1445709, Int.negSucc 104490, Int.ofNat 1110562, Int.negSucc 377149, Int.negSucc 610851, Int.ofNat 415599, Int.ofNat 200226,
    Int.negSucc 193894, Int.negSucc 106594, Int.ofNat 108823, Int.ofNat 58910, Int.negSucc 86862, Int.ofNat 6928, Int.ofNat 27595, Int.negSucc 4634,
    Int.negSucc 11654, Int.ofNat 2957, Int.ofNat 8161, Int.negSucc 8132, Int.ofNat 2275, Int.ofNat 1570, Int.negSucc 1900, Int.ofNat 850,
    Int.negSucc 84, Int.negSucc 120, Int.ofNat 68, Int.ofNat 0, Int.negSucc 24, Int.ofNat 20, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 2298437088085, Int.negSucc 4384367854476, Int.ofNat 3457052289188, Int.negSucc 1538618206366, Int.negSucc 762369615113, Int.ofNat 2185513594697, Int.negSucc 2001283489179, Int.ofNat 695721876565,
    Int.ofNat 597384957370, Int.negSucc 1136268416215, Int.ofNat 969240591545, Int.negSucc 549637221596, Int.ofNat 222285408606, Int.negSucc 64968542781, Int.ofNat 13895449556, Int.negSucc 2274842236,
    Int.ofNat 234251127, Int.ofNat 57036948, Int.negSucc 42965092, Int.negSucc 2498099, Int.ofNat 20586567, Int.negSucc 6289004, Int.negSucc 8950897, Int.ofNat 5550433,
    Int.ofNat 2658134, Int.negSucc 3573769, Int.ofNat 231346, Int.ofNat 1794416, Int.negSucc 760803, Int.negSucc 936853, Int.ofNat 763291, Int.ofNat 369452,
    Int.negSucc 630388, Int.negSucc 5151, Int.ofNat 480662, Int.negSucc 204326, Int.negSucc 292173, Int.ofNat 269572, Int.ofNat 60842, Int.negSucc 115841,
    Int.negSucc 41272, Int.ofNat 51744, Int.ofNat 59436, Int.negSucc 78432, Int.ofNat 4568, Int.ofNat 35952, Int.negSucc 16153, Int.negSucc 6291,
    Int.ofNat 3317, Int.ofNat 6986, Int.negSucc 7493, Int.ofNat 1115, Int.ofNat 3337, Int.negSucc 3334, Int.ofNat 1389, Int.ofNat 61,
    Int.negSucc 479, Int.ofNat 347, Int.negSucc 139, Int.ofNat 23, Int.ofNat 12, Int.negSucc 13, Int.ofNat 7, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1913644333405, Int.negSucc 3633995266815, Int.ofNat 2864877146740, Int.negSucc 1358262048559, Int.negSucc 425219461625, Int.ofNat 1570993723797, Int.negSucc 1539084620654, Int.ofNat 653389602691,
    Int.ofNat 282450321131, Int.negSucc 716081712633, Int.ofNat 647320639444, Int.negSucc 378652622956, Int.ofNat 156242303693, Int.negSucc 45669666461, Int.ofNat 9124715077, Int.negSucc 1183890038,
    Int.ofNat 163664071, Int.negSucc 82253449, Int.ofNat 6311723, Int.ofNat 37921608, Int.negSucc 15751796, Int.negSucc 12844408, Int.ofNat 11560101, Int.ofNat 1723782,
    Int.negSucc 6625871, Int.ofNat 2239249, Int.ofNat 2860021, Int.negSucc 2442652, Int.negSucc 956864, Int.ofNat 1765752, Int.negSucc 62289, Int.negSucc 1031206,
    Int.ofNat 551842, Int.ofNat 468120, Int.negSucc 636733, Int.negSucc 135058, Int.ofNat 543646, Int.negSucc 137160, Int.negSucc 208539, Int.ofNat 95308,
    Int.ofNat 36268, Int.ofNat 23344, Int.negSucc 73968, Int.ofNat 27885, Int.ofNat 20488, Int.negSucc 24135, Int.ofNat 15060, Int.negSucc 13598,
    Int.ofNat 11515, Int.negSucc 3756, Int.negSucc 3863, Int.ofNat 6411, Int.negSucc 4831, Int.ofNat 2249, Int.negSucc 476, Int.negSucc 283,
    Int.ofNat 436, Int.negSucc 353, Int.ofNat 225, Int.negSucc 123, Int.ofNat 58, Int.negSucc 24, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2670980504604, Int.ofNat 5055214299052, Int.negSucc 3985554979766, Int.ofNat 1998221739278, Int.ofNat 266872354588, Int.negSucc 1658321990592, Int.ofNat 1560033892065, Int.negSucc 450010885997,
    Int.negSucc 645380907927, Int.ofNat 1075166947152, Int.negSucc 893361790215, Int.ofNat 502768140566, Int.negSucc 203217055421, Int.ofNat 59011718705, Int.negSucc 11842743035, Int.ofNat 1443460645,
    Int.negSucc 91257585, Int.ofNat 62346420, Int.negSucc 23704940, Int.negSucc 27157931, Int.ofNat 18166397, Int.ofNat 7516284, Int.negSucc 10605539, Int.ofNat 287942,
    Int.ofNat 5584207, Int.negSucc 2652767, Int.negSucc 2294578, Int.ofNat 2320848, Int.ofNat 724230, Int.negSucc 1609319, Int.ofNat 167305, Int.ofNat 934002,
    Int.negSucc 609574, Int.negSucc 354567, Int.ofNat 552536, Int.ofNat 140007, Int.negSucc 490909, Int.ofNat 111122, Int.ofNat 218393, Int.negSucc 150482,
    Int.ofNat 21299, Int.negSucc 11822, Int.ofNat 24540, Int.negSucc 8283, Int.negSucc 10676, Int.ofNat 23320, Int.negSucc 30284, Int.ofNat 24123,
    Int.negSucc 7201, Int.negSucc 6823, Int.ofNat 10377, Int.negSucc 7062, Int.ofNat 3064, Int.negSucc 899, Int.ofNat 110, Int.ofNat 181,
    Int.negSucc 319, Int.ofNat 338, Int.negSucc 268, Int.ofNat 169, Int.negSucc 88, Int.ofNat 39, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1164577202285, Int.negSucc 2208649819218, Int.ofNat 1781157798830, Int.negSucc 1015685076021, Int.ofNat 149986067874, Int.ofNat 406885955357, Int.negSucc 436766663695, Int.ofNat 102006998607,
    Int.ofNat 244648278760, Int.negSucc 377311916627, Int.ofNat 309664524797, Int.negSucc 174460930501, Int.ofNat 71132719391, Int.negSucc 20923755921, Int.ofNat 4188672424, Int.negSucc 438767077,
    Int.negSucc 4702812, Int.negSucc 24637313, Int.ofNat 17371481, Int.ofNat 8904116, Int.negSucc 9701099, Int.negSucc 1797060, Int.ofNat 4925913, Int.negSucc 457594,
    Int.negSucc 2541736, Int.ofNat 1189464, Int.ofNat 1005089, Int.negSucc 929168, Int.negSucc 371171, Int.ofNat 666010, Int.ofNat 46787, Int.negSucc 525278,
    Int.ofNat 267269, Int.ofNat 194415, Int.negSucc 185656, Int.negSucc 145310, Int.ofNat 202054, Int.ofNat 39493, Int.negSucc 174980, Int.ofNat 102646,
    Int.negSucc 10055, Int.negSucc 9693, Int.ofNat 1377, Int.negSucc 6267, Int.ofNat 21585, Int.negSucc 30271, Int.ofNat 23456, Int.negSucc 6915,
    Int.negSucc 6605, Int.ofNat 10456, Int.negSucc 7468, Int.ofNat 3346, Int.negSucc 928, Int.ofNat 56, Int.ofNat 192, Int.negSucc 291,
    Int.ofNat 316, Int.negSucc 269, Int.ofNat 183, Int.negSucc 103, Int.ofNat 49, Int.negSucc 20, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 319143070836, Int.negSucc 585079588639, Int.ofNat 404649994143, Int.negSucc 105506120332, Int.negSucc 186000580743, Int.ofNat 294440099317, Int.negSucc 165850638824, Int.negSucc 74203906883,
    Int.ofNat 245862449191, Int.negSucc 269424869906, Int.ofNat 191066405643, Int.negSucc 97117784031, Int.ofNat 36149297618, Int.negSucc 9765421849, Int.ofNat 1831643002, Int.negSucc 189591132,
    Int.negSucc 2309171, Int.negSucc 10133554, Int.ofNat 8591431, Int.ofNat 2189831, Int.negSucc 4077691, Int.ofNat 760507, Int.ofNat 1779404, Int.negSucc 1511796,
    Int.negSucc 396183, Int.ofNat 1068549, Int.negSucc 88725, Int.negSucc 592621, Int.ofNat 216061, Int.ofNat 324154, Int.negSucc 370086, Int.ofNat 46626,
    Int.ofNat 198878, Int.negSucc 71867, Int.negSucc 167499, Int.ofNat 115479, Int.ofNat 107947, Int.negSucc 165906, Int.ofNat 62299, Int.ofNat 13877,
    Int.negSucc 16050, Int.ofNat 5362, Int.negSucc 13770, Int.ofNat 28870, Int.negSucc 30748, Int.ofNat 15187, Int.ofNat 4428, Int.negSucc 13665,
    Int.ofNat 11217, Int.negSucc 4975, Int.ofNat 923, Int.ofNat 385, Int.negSucc 575, Int.ofNat 597, Int.negSucc 555, Int.ofNat 403,
    Int.negSucc 213, Int.ofNat 71, Int.negSucc 3, Int.negSucc 14, Int.ofNat 12, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 877208532312, Int.ofNat 1638452371865, Int.negSucc 1253341555515, Int.ofNat 617179142264, Int.ofNat 32440444563, Int.negSucc 359031324889, Int.ofNat 238500812129, Int.ofNat 124057230194,
    Int.negSucc 408175088724, Int.ofNat 455844982665, Int.negSucc 329631333277, Int.ofNat 171333005801, Int.negSucc 65549886582, Int.ofNat 18245611371, Int.negSucc 3443928098, Int.ofNat 294441764,
    Int.ofNat 28306115, Int.ofNat 26515874, Int.negSucc 22789659, Int.negSucc 6476619, Int.ofNat 11056676, Int.negSucc 607067, Int.negSucc 5070829, Int.ofNat 2318391,
    Int.ofNat 1941881, Int.negSucc 2046344, Int.negSucc 392755, Int.ofNat 1200728, Int.negSucc 49877, Int.negSucc 763041, Int.ofNat 406115, Int.ofNat 265225,
    Int.negSucc 394312, Int.negSucc 27265, Int.ofNat 285143, Int.negSucc 26743, Int.negSucc 251268, Int.ofNat 162613, Int.ofNat 39003, Int.negSucc 76208,
    Int.ofNat 19753, Int.negSucc 5344, Int.ofNat 30510, Int.negSucc 40029, Int.ofNat 18828, Int.ofNat 10772, Int.negSucc 24670, Int.ofNat 19016,
    Int.negSucc 6435, Int.negSucc 1426, Int.ofNat 2912, Int.negSucc 1901, Int.ofNat 1156, Int.negSucc 930, Int.ofNat 708, Int.negSucc 359,
    Int.ofNat 52, Int.ofNat 100, Int.negSucc 121, Int.ofNat 85, Int.negSucc 45, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 746217755428, Int.negSucc 1399694475230, Int.ofNat 1097823085927, Int.negSucc 607832681908, Int.ofNat 109211826425, Int.ofNat 152018176407, Int.negSucc 88347993913, Int.negSucc 149692049341,
    Int.ofNat 332039274998, Int.negSucc 348441085903, Int.ofNat 246250720893, Int.negSucc 126716999194, Int.ofNat 48311285905, Int.negSucc 13421261802, Int.ofNat 2489523064, Int.negSucc 181668071,
    Int.negSucc 26647493, Int.negSucc 24727984, Int.ofNat 18390466, Int.ofNat 6718044, Int.negSucc 9340989, Int.negSucc 273017, Int.ofNat 4483789, Int.negSucc 1338460,
    Int.negSucc 2043074, Int.ofNat 1522154, Int.ofNat 562248, Int.negSucc 910044, Int.negSucc 148584, Int.ofNat 636896, Int.negSucc 169018, Int.negSucc 350272,
    Int.ofNat 303601, Int.ofNat 79625, Int.negSucc 180724, Int.negSucc 80995, Int.ofNat 219510, Int.negSucc 62455, Int.negSucc 93025, Int.ofNat 82588,
    Int.negSucc 26975, Int.ofNat 22816, Int.negSucc 35349, Int.ofNat 20301, Int.ofNat 11789, Int.negSucc 30919, Int.ofNat 26772, Int.negSucc 11030,
    Int.negSucc 1190, Int.ofNat 4890, Int.negSucc 3743, Int.ofNat 2165, Int.negSucc 1468, Int.ofNat 1107, Int.negSucc 637, Int.ofNat 152,
    Int.ofNat 145, Int.negSucc 225, Int.ofNat 180, Int.negSucc 107, Int.ofNat 51, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 133141966046, Int.ofNat 256952061594, Int.negSucc 229468863537, Int.ofNat 187370376659, Int.negSucc 139183699846, Int.ofNat 95205269590, Int.negSucc 61680589221, Int.ofNat 38850534949,
    Int.negSucc 23860753187, Int.ofNat 14052846636, Int.negSucc 7786351500, Int.ofNat 3941014016, Int.negSucc 1694211925, Int.ofNat 527158342, Int.negSucc 70905096, Int.negSucc 19285435,
    Int.ofNat 3815853, Int.ofNat 6406385, Int.negSucc 2029255, Int.negSucc 2397950, Int.ofNat 1603041, Int.ofNat 780650, Int.negSucc 927165, Int.negSucc 358377,
    Int.ofNat 715595, Int.negSucc 94896, Int.negSucc 273426, Int.ofNat 62492, Int.ofNat 179587, Int.negSucc 95781, Int.negSucc 126596, Int.ofNat 180162,
    Int.negSucc 49179, Int.negSucc 33102, Int.negSucc 38703, Int.ofNat 102040, Int.negSucc 34883, Int.negSucc 63295, Int.ofNat 80828, Int.negSucc 46816,
    Int.ofNat 26297, Int.negSucc 20825, Int.ofNat 5103, Int.ofNat 19048, Int.negSucc 31102, Int.ofNat 23462, Int.negSucc 7541, Int.negSucc 3109,
    Int.ofNat 5324, Int.negSucc 3590, Int.ofNat 2044, Int.negSucc 1479, Int.ofNat 1137, Int.negSucc 618, Int.ofNat 98, Int.ofNat 197,
    Int.negSucc 257, Int.ofNat 194, Int.negSucc 111, Int.ofNat 52, Int.negSucc 20, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 169061713361, Int.ofNat 312472315489, Int.negSucc 228970174460, Int.ofNat 96341817874, Int.ofNat 28195612888, Int.negSucc 71848571244, Int.ofNat 17614307471, Int.ofNat 76670485442,
    Int.negSucc 135877571995, Int.ofNat 131673845413, Int.negSucc 88350060143, Int.ofNat 43454595389, Int.negSucc 15832142403, Int.ofNat 4215022816, Int.negSucc 773129819, Int.ofNat 69978539,
    Int.ofNat 4422133, Int.ofNat 4656478, Int.negSucc 3888952, Int.negSucc 1076156, Int.ofNat 1726153, Int.negSucc 77242, Int.negSucc 928832, Int.ofNat 541944,
    Int.ofNat 285613, Int.negSucc 367584, Int.negSucc 82869, Int.ofNat 218724, Int.ofNat 21021, Int.negSucc 195162, Int.ofNat 145165, Int.negSucc 9147,
    Int.negSucc 34333, Int.negSucc 42217, Int.ofNat 79518, Int.ofNat 5229, Int.negSucc 89875, Int.ofNat 79863, Int.negSucc 31597, Int.ofNat 10297,
    Int.negSucc 5669, Int.negSucc 7753, Int.ofNat 25034, Int.negSucc 29120, Int.ofNat 16786, Int.negSucc 198, Int.negSucc 8225, Int.ofNat 7098,
    Int.negSucc 2868, Int.ofNat 554, Int.negSucc 355, Int.ofNat 531, Int.negSucc 277, Int.negSucc 130, Int.ofNat 324, Int.negSucc 276,
    Int.ofNat 142, Int.negSucc 41, Int.negSucc 3, Int.ofNat 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 20535003853, Int.negSucc 39599172405, Int.ofNat 35815235540, Int.negSucc 32003051724, Int.ofNat 31365576814, Int.negSucc 34749187526, Int.ofNat 38524288729, Int.negSucc 37452189040,
    Int.ofNat 29830669341, Int.negSucc 18889509272, Int.ofNat 9325599625, Int.negSucc 3513579896, Int.ofNat 979650349, Int.negSucc 189455559, Int.ofNat 19460697, Int.ofNat 409534,
    Int.ofNat 1119660, Int.negSucc 896075, Int.negSucc 277008, Int.ofNat 344002, Int.ofNat 100616, Int.negSucc 285302, Int.ofNat 130899, Int.ofNat 96750,
    Int.negSucc 117171, Int.negSucc 2816, Int.ofNat 22250, Int.ofNat 69148, Int.negSucc 118735, Int.ofNat 83975, Int.negSucc 28800, Int.ofNat 5881,
    Int.negSucc 15329, Int.ofNat 8332, Int.ofNat 37836, Int.negSucc 73094, Int.ofNat 59177, Int.negSucc 24936, Int.ofNat 4450, Int.ofNat 5615,
    Int.negSucc 16688, Int.ofNat 25005, Int.negSucc 22562, Int.ofNat 10538, Int.ofNat 1964, Int.negSucc 7420, Int.ofNat 5926, Int.negSucc 2454,
    Int.ofNat 602, Int.negSucc 403, Int.ofNat 483, Int.negSucc 219, Int.negSucc 151, Int.ofNat 320, Int.negSucc 269, Int.ofNat 140,
    Int.negSucc 41, Int.negSucc 3, Int.ofNat 13, Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6559614767, Int.ofNat 12950302673, Int.negSucc 12480733696, Int.ofNat 11798302713, Int.negSucc 10936821040, Int.ofNat 9760745114, Int.negSucc 8064205808, Int.ofNat 5879585108,
    Int.negSucc 3618477781, Int.ofNat 1808404096, Int.negSucc 707262149, Int.ofNat 207403716, Int.negSucc 42551602, Int.ofNat 4960349, Int.negSucc 107790, Int.ofNat 282350,
    Int.negSucc 229475, Int.negSucc 26727, Int.ofNat 37508, Int.ofNat 56540, Int.negSucc 67745, Int.ofNat 4894, Int.ofNat 60809, Int.negSucc 72819,
    Int.ofNat 49060, Int.negSucc 49662, Int.ofNat 74889, Int.negSucc 78890, Int.ofNat 51206, Int.negSucc 18389, Int.negSucc 3211, Int.ofNat 15622,
    Int.negSucc 29967, Int.ofNat 49615, Int.negSucc 56992, Int.ofNat 39984, Int.negSucc 13625, Int.negSucc 4445, Int.ofNat 14231, Int.negSucc 20598,
    Int.ofNat 21961, Int.negSucc 15920, Int.ofNat 5400, Int.ofNat 3392, Int.negSucc 6478, Int.ofNat 4820, Int.negSucc 2072, Int.ofNat 641,
    Int.negSucc 433, Int.ofNat 416, Int.negSucc 146, Int.negSucc 178, Int.ofNat 314, Int.negSucc 257, Int.ofNat 133, Int.negSucc 39,
    Int.negSucc 3, Int.ofNat 13, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1310417677, Int.negSucc 2566412972, Int.ofNat 2407236955, Int.negSucc 2154072813, Int.ofNat 1820991950, Int.negSucc 1426849820, Int.ofNat 1006409029, Int.negSucc 616155657,
    Int.ofNat 314607422, Int.negSucc 128340577, Int.ofNat 39797846, Int.negSucc 8741154, Int.ofNat 1174451, Int.negSucc 89658, Int.ofNat 80674, Int.negSucc 60051,
    Int.negSucc 662, Int.ofNat 15362, Int.negSucc 8789, Int.ofNat 22877, Int.negSucc 49357, Int.ofNat 69669, Int.negSucc 74194, Int.ofNat 66954,
    Int.negSucc 61354, Int.ofNat 56986, Int.negSucc 43014, Int.ofNat 18226, Int.ofNat 6572, Int.negSucc 24869, Int.ofNat 36954, Int.negSucc 44177,
    Int.ofNat 46282, Int.negSucc 39165, Int.ofNat 21406, Int.negSucc 1230, Int.negSucc 12402, Int.ofNat 18731, Int.negSucc 20204, Int.ofNat 17110,
    Int.negSucc 9905, Int.ofNat 1578, Int.ofNat 4107, Int.negSucc 5484, Int.ofNat 3846, Int.negSucc 1741, Int.ofNat 658, Int.negSucc 431,
    Int.ofNat 330, Int.negSucc 64, Int.negSucc 206, Int.ofNat 304, Int.negSucc 239, Int.ofNat 122, Int.negSucc 35, Int.negSucc 4,
    Int.ofNat 12, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 179436519, Int.ofNat 347996684, Int.negSucc 316699979, Int.ofNat 268817258, Int.negSucc 210282777, Int.ofNat 148666369, Int.negSucc 92380637, Int.ofNat 48685684,
    Int.negSucc 20842154, Int.ofNat 6874651, Int.negSucc 1625901, Int.ofNat 242021, Int.negSucc 15182, Int.negSucc 3440, Int.ofNat 17107, Int.negSucc 37254,
    Int.ofNat 48888, Int.negSucc 54653, Int.ofNat 62450, Int.negSucc 69266, Int.ofNat 70529, Int.negSucc 64846, Int.ofNat 53651, Int.negSucc 39918,
    Int.ofNat 24585, Int.negSucc 6426, Int.negSucc 13069, Int.ofNat 29443, Int.negSucc 39606, Int.ofNat 43416, Int.negSucc 41184, Int.ofNat 33376,
    Int.negSucc 20727, Int.ofNat 5140, Int.ofNat 8837, Int.negSucc 17009, Int.ofNat 19089, Int.negSucc 16885, Int.ofNat 11715, Int.negSucc 5017,
    Int.negSucc 949, Int.ofNat 4243, Int.negSucc 4520, Int.ofNat 3035, Int.negSucc 1459, Int.ofNat 639, Int.negSucc 391, Int.ofNat 230,
    Int.ofNat 17, Int.negSucc 230, Int.ofNat 288, Int.negSucc 216, Int.ofNat 108, Int.negSucc 30, Int.negSucc 5, Int.ofNat 12,
    Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18755220, Int.negSucc 36029793, Int.ofNat 31854003, Int.negSucc 25729144, Int.ofNat 18728412, Int.negSucc 12024608, Int.ofNat 6601953, Int.negSucc 2969250,
    Int.ofNat 1024419, Int.negSucc 232912, Int.ofNat 1817, Int.ofNat 43844, Int.negSucc 53061, Int.ofNat 58643, Int.negSucc 64358, Int.ofNat 66468,
    Int.negSucc 65909, Int.ofNat 62814, Int.negSucc 57393, Int.ofNat 48197, Int.negSucc 35929, Int.ofNat 21420, Int.negSucc 6049, Int.negSucc 8817,
    Int.ofNat 22477, Int.negSucc 33336, Int.ofNat 39804, Int.negSucc 40723, Int.ofNat 36524, Int.negSucc 28129, Int.ofNat 16873, Int.negSucc 4582,
    Int.negSucc 6659, Int.ofNat 14587, Int.negSucc 17680, Int.ofNat 16344, Int.negSucc 12197, Int.ofNat 6773, Int.negSucc 1465, Int.negSucc 2373,
    Int.ofNat 3986, Int.negSucc 3647, Int.ofNat 2380, Int.negSucc 1213, Int.ofNat 580, Int.negSucc 317, Int.ofNat 124, Int.ofNat 92,
    Int.negSucc 245, Int.ofNat 267, Int.negSucc 190, Int.ofNat 92, Int.negSucc 24, Int.negSucc 6, Int.ofNat 12, Int.negSucc 8,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1554213, Int.ofNat 2953933, Int.negSucc 2529732, Int.ofNat 1930151, Int.negSucc 1288163, Int.ofNat 723435, Int.negSucc 317423, Int.ofNat 81238,
    Int.ofNat 22761, Int.negSucc 56614, Int.ofNat 62577, Int.negSucc 62669, Int.ofNat 60208, Int.negSucc 56844, Int.ofNat 51257, Int.negSucc 43918,
    Int.ofNat 34933, Int.negSucc 24356, Int.ofNat 12859, Int.negSucc 486, Int.negSucc 11183, Int.ofNat 21940, Int.negSucc 30195, Int.ofNat 35797,
    Int.negSucc 37714, Int.ofNat 35911, Int.negSucc 30381, Int.ofNat 22061, Int.negSucc 12161, Int.ofNat 2087, Int.ofNat 6696, Int.negSucc 12930,
    Int.ofNat 15814, Int.negSucc 15232, Int.ofNat 11990, Int.negSucc 7451, Int.ofNat 2871, Int.ofNat 807, Int.negSucc 2968, Int.ofNat 3509,
    Int.negSucc 2892, Int.ofNat 1854, Int.negSucc 984, Int.ofNat 481, Int.negSucc 218, Int.ofNat 21, Int.ofNat 151, Int.negSucc 249,
    Int.ofNat 240, Int.negSucc 162, Int.ofNat 75, Int.negSucc 17, Int.negSucc 7, Int.ofNat 11, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 82073, Int.negSucc 150862, Int.ofNat 117111, Int.negSucc 70200, Int.ofNat 24604, Int.ofNat 12452, Int.negSucc 33848, Int.ofNat 43744,
    Int.negSucc 43781, Int.ofNat 41345, Int.negSucc 35675, Int.ofNat 30524, Int.negSucc 23021, Int.ofNat 16061, Int.negSucc 7271, Int.negSucc 838,
    Int.ofNat 9672, Int.negSucc 17489, Int.ofNat 24585, Int.negSucc 30066, Int.ofNat 33387, Int.negSucc 34567, Int.ofNat 32859, Int.negSucc 29008,
    Int.ofNat 22696, Int.negSucc 15122, Int.ofNat 6750, Int.ofNat 1117, Int.negSucc 7708, Int.ofNat 12187, Int.negSucc 14164, Int.ofNat 13653,
    Int.negSucc 11119, Int.ofNat 7403, Int.negSucc 3491, Int.ofNat 189, Int.ofNat 2027, Int.negSucc 3011, Int.ofNat 2942, Int.negSucc 2253,
    Int.ofNat 1421, Int.negSucc 762, Int.ofNat 353, Int.negSucc 107, Int.negSucc 67, Int.ofNat 192, Int.negSucc 240, Int.ofNat 209,
    Int.negSucc 132, Int.ofNat 58, Int.negSucc 11, Int.negSucc 7, Int.ofNat 10, Int.negSucc 7, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc4_p8 : List (List Int) := [
  [
    Int.ofNat 4258, Int.negSucc 8170, Int.ofNat 10629, Int.negSucc 11355, Int.ofNat 13136, Int.negSucc 11841, Int.ofNat 10676, Int.negSucc 6825,
    Int.ofNat 3454, Int.ofNat 1526, Int.negSucc 5956, Int.ofNat 11174, Int.negSucc 16000, Int.ofNat 20687, Int.negSucc 24987, Int.ofNat 28159,
    Int.negSucc 30754, Int.ofNat 31435, Int.negSucc 31245, Int.ofNat 28848, Int.negSucc 25438, Int.ofNat 20245, Int.negSucc 14351, Int.ofNat 7761,
    Int.negSucc 1329, Int.negSucc 4419, Int.ofNat 8928, Int.negSucc 11739, Int.ofNat 12731, Int.negSucc 11950, Int.ofNat 9772, Int.negSucc 6743,
    Int.ofNat 3510, Int.negSucc 670, Int.negSucc 1375, Int.ofNat 2483, Int.negSucc 2731, Int.ofNat 2366, Int.negSucc 1711, Int.ofNat 1051,
    Int.negSucc 544, Int.ofNat 212, Int.negSucc 2, Int.negSucc 134, Int.ofNat 211, Int.negSucc 221, Int.ofNat 174, Int.negSucc 104,
    Int.ofNat 43, Int.negSucc 6, Int.negSucc 8, Int.ofNat 9, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7317, Int.negSucc 16293, Int.ofNat 15171, Int.negSucc 17407, Int.ofNat 16930, Int.negSucc 19779, Int.ofNat 19896, Int.negSucc 23061,
    Int.ofNat 23452, Int.negSucc 26392, Int.ofNat 26653, Int.negSucc 28732, Int.ofNat 28411, Int.negSucc 28963, Int.ofNat 27603, Int.negSucc 26129,
    Int.ofNat 23426, Int.negSucc 19867, Int.ofNat 15884, Int.negSucc 10844, Int.ofNat 6191, Int.negSucc 926, Int.negSucc 3266, Int.ofNat 7218,
    Int.negSucc 9688, Int.ofNat 11184, Int.negSucc 11218, Int.ofNat 10167, Int.negSucc 8174, Int.ofNat 5667, Int.negSucc 3053, Int.ofNat 727,
    Int.ofNat 1025, Int.negSucc 2073, Int.ofNat 2444, Int.negSucc 2289, Int.ofNat 1819, Int.negSucc 1246, Int.ofNat 729, Int.negSucc 339,
    Int.ofNat 79, Int.ofNat 83, Int.negSucc 176, Int.ofNat 210, Int.negSucc 193, Int.ofNat 140, Int.negSucc 78, Int.ofNat 29,
    Int.negSucc 1, Int.negSucc 8, Int.ofNat 8, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12686, Int.ofNat 25653, Int.negSucc 25378, Int.ofNat 25671, Int.negSucc 25312, Int.ofNat 25538, Int.negSucc 24922, Int.ofNat 24901,
    Int.negSucc 23803, Int.ofNat 23293, Int.negSucc 21502, Int.ofNat 20264, Int.negSucc 17664, Int.ofNat 15556, Int.negSucc 12224, Int.ofNat 9317,
    Int.negSucc 5601, Int.ofNat 2276, Int.ofNat 1216, Int.negSucc 4272, Int.ofNat 6808, Int.negSucc 8798, Int.ofNat 9790, Int.negSucc 10156,
    Int.ofNat 9477, Int.negSucc 8269, Int.ofNat 6412, Int.negSucc 4373, Int.ofNat 2287, Int.negSucc 468, Int.negSucc 930, Int.ofNat 1810,
    Int.negSucc 2178, Int.ofNat 2124, Int.negSucc 1789, Int.ofNat 1321, Int.negSucc 848, Int.ofNat 451, Int.negSucc 159, Int.negSucc 31,
    Int.ofNat 142, Int.negSucc 192, Int.ofNat 194, Int.negSucc 159, Int.ofNat 107, Int.negSucc 55, Int.ofNat 18, Int.ofNat 1,
    Int.negSucc 8, Int.ofNat 7, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8043, Int.negSucc 14926, Int.ofNat 15727, Int.negSucc 14227, Int.ofNat 14619, Int.negSucc 12787, Int.ofNat 12695, Int.negSucc 10547,
    Int.ofNat 9894, Int.negSucc 7498, Int.ofNat 6252, Int.negSucc 3752, Int.ofNat 1992, Int.ofNat 377, Int.negSucc 2410, Int.ofNat 4347,
    Int.negSucc 6242, Int.ofNat 7438, Int.negSucc 8704, Int.ofNat 8945, Int.negSucc 9197, Int.ofNat 8466, Int.negSucc 7644, Int.ofNat 6191,
    Int.negSucc 4662, Int.ofNat 2975, Int.negSucc 1391, Int.ofNat 32, Int.ofNat 1011, Int.negSucc 1669, Int.ofNat 1958, Int.negSucc 1929,
    Int.ofNat 1673, Int.negSucc 1295, Int.ofNat 886, Int.negSucc 516, Int.ofNat 223, Int.negSucc 17, Int.negSucc 109, Int.ofNat 171,
    Int.negSucc 186, Int.ofNat 166, Int.negSucc 125, Int.ofNat 77, Int.negSucc 36, Int.ofNat 9, Int.ofNat 3, Int.negSucc 7,
    Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1099, Int.ofNat 1088, Int.negSucc 1884, Int.ofNat 467, Int.negSucc 957, Int.negSucc 723, Int.ofNat 516, Int.negSucc 2366,
    Int.ofNat 2404, Int.negSucc 4262, Int.ofNat 4478, Int.negSucc 6116, Int.ofNat 6405, Int.negSucc 7562, Int.ofNat 7774, Int.negSucc 8225,
    Int.ofNat 8189, Int.negSucc 7838, Int.ofNat 7414, Int.negSucc 6365, Int.ofNat 5530, Int.negSucc 4091, Int.ofNat 2998, Int.negSucc 1586,
    Int.ofNat 543, Int.ofNat 475, Int.negSucc 1150, Int.ofNat 1602, Int.negSucc 1773, Int.ofNat 1724, Int.negSucc 1509, Int.ofNat 1196,
    Int.negSucc 850, Int.ofNat 525, Int.negSucc 254, Int.ofNat 52, Int.ofNat 79, Int.negSucc 150, Int.ofNat 174, Int.negSucc 164,
    Int.ofNat 133, Int.negSucc 92, Int.ofNat 52, Int.negSucc 22, Int.ofNat 3, Int.ofNat 5, Int.negSucc 6, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2747, Int.ofNat 5595, Int.negSucc 5604, Int.ofNat 5818, Int.negSucc 5903, Int.ofNat 6205, Int.negSucc 6309, Int.ofNat 6641,
    Int.negSucc 6687, Int.ofNat 6965, Int.negSucc 6867, Int.ofNat 6988, Int.negSucc 6673, Int.ofNat 6540, Int.negSucc 5971, Int.ofNat 5529,
    Int.negSucc 4732, Int.ofNat 4002, Int.negSucc 3076, Int.ofNat 2177, Int.negSucc 1279, Int.ofNat 414, Int.ofNat 287, Int.negSucc 909,
    Int.ofNat 1292, Int.negSucc 1550, Int.ofNat 1593, Int.negSucc 1515, Int.ofNat 1312, Int.negSucc 1049, Int.ofNat 759, Int.negSucc 484,
    Int.ofNat 248, Int.negSucc 65, Int.negSucc 59, Int.ofNat 131, Int.negSucc 160, Int.ofNat 157, Int.negSucc 133, Int.ofNat 99,
    Int.negSucc 63, Int.ofNat 33, Int.negSucc 11, Int.negSucc 0, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2987, Int.negSucc 5379, Int.ofNat 5936, Int.negSucc 5309, Int.ofNat 5807, Int.negSucc 5145, Int.ofNat 5541, Int.negSucc 4843,
    Int.ofNat 5082, Int.negSucc 4356, Int.ofNat 4379, Int.negSucc 3649, Int.ofNat 3418, Int.negSucc 2722, Int.ofNat 2248, Int.negSucc 1635,
    Int.ofNat 995, Int.negSucc 507, Int.negSucc 154, Int.ofNat 486, Int.negSucc 1009, Int.ofNat 1171, Int.negSucc 1439, Int.ofNat 1433,
    Int.negSucc 1432, Int.ofNat 1284, Int.negSucc 1101, Int.ofNat 871, Int.negSucc 631, Int.ofNat 406, Int.negSucc 210, Int.ofNat 56,
    Int.ofNat 51, Int.negSucc 117, Int.ofNat 146, Int.negSucc 147, Int.ofNat 129, Int.negSucc 100, Int.ofNat 69, Int.negSucc 40,
    Int.ofNat 18, Int.negSucc 4, Int.negSucc 2, Int.ofNat 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1582, Int.ofNat 2639, Int.negSucc 3089, Int.ofNat 2491, Int.negSucc 2864, Int.ofNat 2197, Int.negSucc 2482, Int.ofNat 1765,
    Int.negSucc 1947, Int.ofNat 1217, Int.negSucc 1278, Int.ofNat 593, Int.negSucc 526, Int.negSucc 44, Int.ofNat 224, Int.negSucc 618,
    Int.ofNat 860, Int.negSucc 1045, Int.ofNat 1273, Int.negSucc 1263, Int.ofNat 1395, Int.negSucc 1246, Int.ofNat 1238, Int.negSucc 1021,
    Int.ofNat 891, Int.negSucc 669, Int.ofNat 490, Int.negSucc 306, Int.ofNat 153, Int.negSucc 31, Int.negSucc 55, Int.ofNat 109,
    Int.negSucc 133, Int.ofNat 135, Int.negSucc 120, Int.ofNat 96, Int.negSucc 69, Int.ofNat 44, Int.negSucc 23, Int.ofNat 9,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p9 : List (List Int) := [
  [
    Int.ofNat 277, Int.negSucc 458, Int.ofNat 506, Int.negSucc 357, Int.ofNat 363, Int.negSucc 163, Int.ofNat 138, Int.ofNat 101,
    Int.negSucc 146, Int.ofNat 407, Int.negSucc 458, Int.ofNat 709, Int.negSucc 753, Int.ofNat 956, Int.negSucc 980, Int.ofNat 1102,
    Int.negSucc 1093, Int.ofNat 1114, Int.negSucc 1064, Int.ofNat 987, Int.negSucc 895, Int.ofNat 752, Int.negSucc 629, Int.ofNat 465,
    Int.negSucc 335, Int.ofNat 195, Int.negSucc 88, Int.negSucc 3, Int.ofNat 65, Int.negSucc 104, Int.ofNat 122, Int.negSucc 121,
    Int.ofNat 109, Int.negSucc 89, Int.ofNat 66, Int.negSucc 44, Int.ofNat 26, Int.negSucc 12, Int.ofNat 2, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 320, Int.negSucc 444, Int.ofNat 656, Int.negSucc 479, Int.ofNat 699, Int.negSucc 544, Int.ofNat 759, Int.negSucc 626,
    Int.ofNat 817, Int.negSucc 709, Int.ofNat 853, Int.negSucc 770, Int.ofNat 846, Int.negSucc 788, Int.ofNat 785, Int.negSucc 746,
    Int.ofNat 668, Int.negSucc 637, Int.ofNat 508, Int.negSucc 471, Int.ofNat 327, Int.negSucc 276, Int.ofNat 152, Int.negSucc 95,
    Int.ofNat 9, Int.ofNat 37, Int.negSucc 80, Int.ofNat 102, Int.negSucc 111, Int.ofNat 108, Int.negSucc 96, Int.ofNat 79,
    Int.negSucc 60, Int.ofNat 41, Int.negSucc 25, Int.ofNat 13, Int.negSucc 4, Int.negSucc 0, Int.ofNat 2, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 377, Int.ofNat 530, Int.negSucc 752, Int.ofNat 527, Int.negSucc 743, Int.ofNat 520, Int.negSucc 722, Int.ofNat 505,
    Int.negSucc 680, Int.ofNat 479, Int.negSucc 611, Int.ofNat 438, Int.negSucc 510, Int.ofNat 380, Int.negSucc 384, Int.ofNat 303,
    Int.negSucc 245, Int.ofNat 209, Int.negSucc 113, Int.ofNat 107, Int.negSucc 6, Int.ofNat 11, Int.ofNat 65, Int.negSucc 61,
    Int.ofNat 99, Int.negSucc 96, Int.ofNat 102, Int.negSucc 93, Int.ofNat 82, Int.negSucc 67, Int.ofNat 52, Int.negSucc 36,
    Int.ofNat 23, Int.negSucc 13, Int.ofNat 5, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 231, Int.negSucc 348, Int.ofNat 457, Int.negSucc 335, Int.ofNat 437, Int.negSucc 309, Int.ofNat 402, Int.negSucc 270,
    Int.ofNat 350, Int.negSucc 222, Int.ofNat 281, Int.negSucc 166, Int.ofNat 198, Int.negSucc 107, Int.ofNat 109, Int.negSucc 49,
    Int.ofNat 23, Int.ofNat 3, Int.negSucc 45, Int.ofNat 46, Int.negSucc 88, Int.ofNat 75, Int.negSucc 102, Int.ofNat 85,
    Int.negSucc 92, Int.ofNat 76, Int.negSucc 69, Int.ofNat 55, Int.negSucc 42, Int.ofNat 30, Int.negSucc 20, Int.ofNat 11,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92, Int.ofNat 174, Int.negSucc 180, Int.ofNat 164, Int.negSucc 166, Int.ofNat 143, Int.negSucc 143, Int.ofNat 114,
    Int.negSucc 111, Int.ofNat 78, Int.negSucc 74, Int.ofNat 38, Int.negSucc 34, Int.ofNat 0, Int.ofNat 5, Int.negSucc 33,
    Int.ofNat 40, Int.negSucc 58, Int.ofNat 63, Int.negSucc 70, Int.ofNat 73, Int.negSucc 70, Int.ofNat 68, Int.negSucc 59,
    Int.ofNat 52, Int.negSucc 42, Int.ofNat 33, Int.negSucc 23, Int.ofNat 15, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 72, Int.ofNat 33, Int.negSucc 67, Int.ofNat 26, Int.negSucc 56, Int.ofNat 16, Int.negSucc 41,
    Int.ofNat 4, Int.negSucc 22, Int.negSucc 7, Int.negSucc 1, Int.negSucc 19, Int.ofNat 18, Int.negSucc 28, Int.ofNat 35,
    Int.negSucc 35, Int.ofNat 45, Int.negSucc 37, Int.ofNat 47, Int.negSucc 36, Int.ofNat 41, Int.negSucc 29, Int.ofNat 29,
    Int.negSucc 20, Int.ofNat 16, Int.negSucc 10, Int.ofNat 6, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7, Int.ofNat 25, Int.ofNat 15, Int.ofNat 23, Int.ofNat 17, Int.ofNat 19, Int.ofNat 19, Int.ofNat 14,
    Int.ofNat 21, Int.ofNat 6, Int.ofNat 23, Int.negSucc 2, Int.ofNat 22, Int.negSucc 11, Int.ofNat 20, Int.negSucc 18,
    Int.ofNat 17, Int.negSucc 22, Int.ofNat 14, Int.negSucc 22, Int.ofNat 10, Int.negSucc 17, Int.ofNat 7, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9, Int.negSucc 7, Int.negSucc 19, Int.negSucc 7, Int.negSucc 19, Int.negSucc 6, Int.negSucc 19, Int.negSucc 4,
    Int.negSucc 18, Int.negSucc 2, Int.negSucc 16, Int.ofNat 0, Int.negSucc 13, Int.ofNat 3, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 5, Int.ofNat 7, Int.negSucc 2, Int.ofNat 7, Int.negSucc 0, Int.ofNat 5, Int.ofNat 0, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bxc4_M : List (List Int) := st_LHA_bxc4_p0 ++ st_LHA_bxc4_p1 ++ st_LHA_bxc4_p2 ++ st_LHA_bxc4_p3 ++ st_LHA_bxc4_p4 ++ st_LHA_bxc4_p5 ++ st_LHA_bxc4_p6 ++ st_LHA_bxc4_p7 ++ st_LHA_bxc4_p8 ++ st_LHA_bxc4_p9
def st_LHA_bxc4 : List (List Int) × Nat := (st_LHA_bxc4_M, 5253895343520546)
private def bx_LHA_4_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1054231257835125311, Int.negSucc 1357358751646767284, Int.negSucc 141232542833571718, Int.ofNat 928713723813953702, Int.negSucc 337895145186953894, Int.negSucc 959887653096165847, Int.ofNat 1792820886600024109, Int.negSucc 1625043839801178932,
    Int.ofNat 828457195094470957, Int.negSucc 85198377899165749, Int.negSucc 247267131907731726, Int.ofNat 242118177747531350, Int.negSucc 127110047651224481, Int.ofNat 43145965478224586, Int.negSucc 10529516626681487, Int.ofNat 2959447644711272,
    Int.negSucc 1223701888820295, Int.ofNat 228402629100894, Int.ofNat 172694565031308, Int.negSucc 106987831119236, Int.negSucc 32027414449200, Int.ofNat 53386978615076, Int.negSucc 2905485067330, Int.negSucc 23158109586055,
    Int.ofNat 8343921243308, Int.ofNat 8339133956428, Int.negSucc 6738153936340, Int.negSucc 1890772092872, Int.ofNat 4062539820788, Int.negSucc 340520551773, Int.negSucc 2138401552919, Int.ofNat 975777307151,
    Int.ofNat 984872564062, Int.negSucc 1036106892511, Int.negSucc 248511300425, Int.ofNat 745556416541, Int.negSucc 74363828624, Int.negSucc 427600283877, Int.ofNat 153191274559, Int.ofNat 179911347254,
    Int.negSucc 124160009360, Int.negSucc 30918033881, Int.ofNat 51669754889, Int.ofNat 18210351608, Int.negSucc 34458408452, Int.negSucc 21232089426, Int.ofNat 27250888020, Int.ofNat 4833704173,
    Int.ofNat 2507941703, Int.negSucc 8337758786, Int.negSucc 8612279728, Int.ofNat 5802419052, Int.ofNat 2789559861, Int.ofNat 2749673050, Int.negSucc 1510785704, Int.negSucc 1576948855,
    Int.negSucc 447497316, Int.negSucc 340540066, Int.ofNat 388842698, Int.ofNat 83514601, Int.ofNat 142270664, Int.ofNat 24492721, Int.ofNat 16985122, Int.ofNat 1472480,
    Int.ofNat 618850, Int.negSucc 101541, Int.negSucc 40217, Int.negSucc 18470, Int.negSucc 5159, Int.negSucc 1104, Int.negSucc 240, Int.negSucc 35,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1357358751646767284, Int.ofNat 1462452518257460230, Int.ofNat 944660883469583249, Int.negSucc 1938296532633359804, Int.ofNat 454756690050266024, Int.ofNat 2134747720788605533, Int.negSucc 3646635441369718194, Int.ofNat 3184249594203223738,
    Int.negSucc 1560788498337066184, Int.ofNat 109586348808843131, Int.ofNat 511748718791517527, Int.negSucc 479093306093626148, Int.ofNat 245936155164475013, Int.negSucc 81744284952272923, Int.ofNat 19584742440165036, Int.negSucc 5596124223742064,
    Int.ofNat 2359488195345471, Int.negSucc 415028984815677, Int.negSucc 355081159115319, Int.ofNat 208684447337942, Int.ofNat 68139950420516, Int.negSucc 106197614443631, Int.ofNat 4142705710375, Int.ofNat 46504330694362,
    Int.negSucc 16037006413962, Int.negSucc 16950676227650, Int.ofNat 13195373799924, Int.ofNat 4049204267281, Int.negSucc 8120049461087, Int.ofNat 540008660914, Int.ofNat 4389320617771, Int.negSucc 1944813702592,
    Int.negSucc 1995797166710, Int.ofNat 2129951527239, Int.ofNat 455189855951, Int.negSucc 1500404879925, Int.ofNat 181803551196, Int.ofNat 780354728597, Int.negSucc 327100809401, Int.negSucc 278858101358,
    Int.ofNat 239649166693, Int.ofNat 17497427784, Int.negSucc 44390666133, Int.ofNat 6697503071, Int.negSucc 6144584236, Int.negSucc 22382830909, Int.negSucc 11739158596, Int.ofNat 56731998235,
    Int.negSucc 5889676995, Int.negSucc 26218273486, Int.negSucc 3886619039, Int.ofNat 864882556, Int.ofNat 13302766404, Int.ofNat 815071032, Int.negSucc 1334891029, Int.negSucc 2820086803,
    Int.negSucc 2060370623, Int.ofNat 467500662, Int.ofNat 22375834, Int.ofNat 560913136, Int.ofNat 113793662, Int.ofNat 109714023, Int.ofNat 14681938, Int.ofNat 7859071,
    Int.ofNat 98717, Int.negSucc 1913, Int.negSucc 108054, Int.negSucc 34893, Int.negSucc 9742, Int.negSucc 2385, Int.negSucc 418, Int.negSucc 80,
    Int.negSucc 10, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 141232542833571718, Int.ofNat 944660883469583249, Int.negSucc 1982839611112553455, Int.ofNat 1694126049821468329, Int.ofNat 342470772981583545, Int.negSucc 2740053732476328539, Int.ofNat 3760558752102484586, Int.negSucc 2952109544883407578,
    Int.ofNat 1272581484514644339, Int.ofNat 59885157215955579, Int.negSucc 553402229305710381, Int.ofNat 460071576983513380, Int.negSucc 221107676874002861, Int.ofNat 68880283823809944, Int.negSucc 15619878915610770, Int.ofNat 4770545006434573,
    Int.negSucc 2123585325207692, Int.ofNat 297124707939389, Int.ofNat 380039876293374, Int.negSucc 191700866999745, Int.negSucc 79798931987479, Int.ofNat 103726469386812, Int.ofNat 1130027371611, Int.negSucc 47193597960126,
    Int.ofNat 14043883864865, Int.ofNat 17847563121411, Int.negSucc 12668620161338, Int.negSucc 4571004306522, Int.ofNat 7999751227063, Int.negSucc 249683514620, Int.negSucc 4359630517956, Int.ofNat 1745583072867,
    Int.ofNat 2097081541557, Int.negSucc 1997941451002, Int.negSucc 603797789297, Int.ofNat 1483301795803, Int.negSucc 85373223678, Int.negSucc 868954739663, Int.ofNat 278508527278, Int.ofNat 374354745177,
    Int.negSucc 240911130492, Int.negSucc 68763868564, Int.ofNat 103082368714, Int.ofNat 37310146981, Int.negSucc 69577733586, Int.negSucc 42588502728, Int.ofNat 56221663630, Int.ofNat 9791865401,
    Int.ofNat 3287752746, Int.negSucc 16634638840, Int.negSucc 16682896336, Int.ofNat 11941884879, Int.ofNat 5578161809, Int.ofNat 5223163885, Int.negSucc 3088889145, Int.negSucc 3167088248,
    Int.negSucc 836287713, Int.negSucc 644540721, Int.ofNat 779295956, Int.ofNat 168578657, Int.ofNat 277021344, Int.ofNat 47360659, Int.ofNat 32327423, Int.ofNat 2713480,
    Int.ofNat 1114872, Int.negSucc 206264, Int.negSucc 80934, Int.negSucc 35473, Int.negSucc 9840, Int.negSucc 2074, Int.negSucc 447, Int.negSucc 66,
    Int.negSucc 11, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 928713723813953702, Int.negSucc 1938296532633359804, Int.ofNat 1694126049821468329, Int.negSucc 388089609903935137, Int.negSucc 1762333201098632410, Int.ofNat 3501982912436965949, Int.negSucc 3717320712172077874, Int.ofNat 2473398946320983667,
    Int.negSucc 807789822812225394, Int.negSucc 296187809817902362, Int.ofNat 591786002745029088, Int.negSucc 418676114742406599, Int.ofNat 180737606304524440, Int.negSucc 50130777574058755, Int.ofNat 10426208323397126, Int.negSucc 3796618411688320,
    Int.ofNat 1800310658033573, Int.negSucc 120484843462610, Int.negSucc 409395111886334, Int.ofNat 160280362255747, Int.ofNat 97682684059172, Int.negSucc 98490094504670, Int.negSucc 9577300412073, Int.ofNat 47627274737254,
    Int.negSucc 10616909657167, Int.negSucc 19087676549746, Int.ofNat 11470868613160, Int.ofNat 5580194740496, Int.negSucc 7811383690237, Int.negSucc 312362493914, Int.ofNat 4522338390270, Int.negSucc 1528251634236,
    Int.negSucc 2229767449452, Int.ofNat 1966261870824, Int.ofNat 659968870469, Int.negSucc 1470780619032, Int.ofNat 51122632559, Int.ofNat 800024012433, Int.negSucc 261663468094, Int.negSucc 305495006885,
    Int.ofNat 217493236006, Int.ofNat 34277598477, Int.negSucc 39339522535, Int.negSucc 1333199361, Int.negSucc 9776341041, Int.negSucc 16791746589, Int.negSucc 9461751286, Int.ofNat 54479491389,
    Int.negSucc 6990781339, Int.negSucc 27033402020, Int.negSucc 2743558090, Int.ofNat 1737865228, Int.ofNat 13044354058, Int.ofNat 488012506, Int.negSucc 1645641109, Int.negSucc 2738174023,
    Int.negSucc 1970279640, Int.ofNat 524187808, Int.ofNat 50414433, Int.ofNat 543886878, Int.ofNat 109753062, Int.ofNat 101691271, Int.ofNat 13241706, Int.ofNat 6868196,
    Int.ofNat 7475, Int.negSucc 38707, Int.negSucc 102878, Int.negSucc 32771, Int.negSucc 8760, Int.negSucc 2113, Int.negSucc 361, Int.negSucc 68,
    Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 337895145186953894, Int.ofNat 454756690050266024, Int.ofNat 342470772981583545, Int.negSucc 1762333201098632410, Int.ofNat 3260025164737259360, Int.negSucc 3913046239120395817, Int.ofNat 3246266769044493445, Int.negSucc 1705167735157756515,
    Int.ofNat 233986450962562078, Int.ofNat 526410432401707073, Int.negSucc 590148720783061653, Int.ofNat 347967468863375749, Int.negSucc 128971342581915900, Int.ofNat 29577653520472871, Int.negSucc 5691130523674249, Int.ofNat 3045365473361862,
    Int.negSucc 1434310281165371, Int.negSucc 92823369105300, Int.ofNat 426834077246434, Int.negSucc 111635951850454, Int.negSucc 118614500501541, Int.ofNat 88403614462349, Int.ofNat 21055123177328, Int.negSucc 47329199166008,
    Int.ofNat 5704514953990, Int.ofNat 20498096513850, Int.negSucc 9822327320156, Int.negSucc 6713476784677, Int.ofNat 7368405809090, Int.ofNat 1026218769569, Int.negSucc 4481219431988, Int.ofNat 1092153475474,
    Int.ofNat 2424692182657, Int.negSucc 1735238149191, Int.negSucc 907066244285, Int.ofNat 1431114975411, Int.ofNat 103860495610, Int.negSucc 894315774851, Int.ofNat 191230709963, Int.ofNat 411212953185,
    Int.negSucc 215428185090, Int.negSucc 87556509433, Int.ofNat 100538740297, Int.ofNat 39372694527, Int.negSucc 70631725442, Int.negSucc 42567530077, Int.ofNat 60869787846, Int.ofNat 9949586887,
    Int.negSucc 1806803091, Int.negSucc 16374604763, Int.negSucc 14956620301, Int.ofNat 12870585594, Int.ofNat 5506054921, Int.ofNat 4391654725, Int.negSucc 3268121730, Int.negSucc 3184795804,
    Int.negSucc 661518329, Int.negSucc 538188401, Int.ofNat 780314874, Int.ofNat 171595876, Int.ofNat 254911564, Int.ofNat 42614199, Int.ofNat 27739210, Int.ofNat 2083279,
    Int.ofNat 791111, Int.negSucc 211357, Int.negSucc 80664, Int.negSucc 31259, Int.negSucc 8487, Int.negSucc 1709, Int.negSucc 359, Int.negSucc 51,
    Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 959887653096165847, Int.ofNat 2134747720788605533, Int.negSucc 2740053732476328539, Int.ofNat 3501982912436965949, Int.negSucc 3913046239120395817, Int.ofNat 3490976195882753217, Int.negSucc 2245401709530318339, Int.ofNat 752095907417022886,
    Int.ofNat 307999260967506400, Int.negSucc 662470108371512909, Int.ofNat 520408817329696558, Int.negSucc 250975249941989962, Int.ofNat 74607667856890147, Int.negSucc 12198404633061324, Int.ofNat 2845554595651123, Int.negSucc 2661466347019286,
    Int.ofNat 1015763447416783, Int.ofNat 317431476163696, Int.negSucc 413575685829702, Int.ofNat 45449082729857, Int.ofNat 137690597321733, Int.negSucc 71886356661076, Int.negSucc 34255993799047, Int.ofNat 44957603741890,
    Int.ofNat 687639622808, Int.negSucc 21571971313610, Int.ofNat 7284472721079, Int.ofNat 8126970018903, Int.negSucc 6705712896773, Int.negSucc 1946793561649, Int.ofNat 4531129684391, Int.negSucc 637166264605,
    Int.negSucc 2583191402536, Int.ofNat 1562412364528, Int.ofNat 1032481002776, Int.negSucc 1355246134473, Int.negSucc 207258561914, Int.ofNat 809469441011, Int.negSucc 124239391458, Int.negSucc 347203611506,
    Int.ofNat 167616289744, Int.ofNat 65103639978, Int.negSucc 27251026920, Int.negSucc 17256033383, Int.negSucc 17225452369, Int.negSucc 5102723185, Int.negSucc 4895045463, Int.ofNat 49145313437,
    Int.negSucc 9184463976, Int.negSucc 28106856486, Int.negSucc 403942862, Int.ofNat 3342780932, Int.ofNat 12392128607, Int.negSucc 174189505, Int.negSucc 2206859666, Int.negSucc 2548602867,
    Int.negSucc 1781236254, Int.ofNat 625369086, Int.ofNat 99365073, Int.ofNat 508266315, Int.ofNat 101154284, Int.ofNat 86794724, Int.ofNat 10626808, Int.ofNat 5157206,
    Int.negSucc 135939, Int.negSucc 92355, Int.negSucc 91963, Int.negSucc 28462, Int.negSucc 7021, Int.negSucc 1642, Int.negSucc 266, Int.negSucc 48,
    Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1792820886600024109, Int.negSucc 3646635441369718194, Int.ofNat 3760558752102484586, Int.negSucc 3717320712172077874, Int.ofNat 3246266769044493445, Int.negSucc 2245401709530318339, Int.ofNat 963866528656384836, Int.ofNat 118690100912118298,
    Int.negSucc 650117308905272794, Int.ofNat 644415741491812717, Int.negSucc 384401291568300179, Int.ofNat 145330582739372835, Int.negSucc 29480990369862301, Int.ofNat 1976840727688631, Int.negSucc 2285081135802092, Int.ofNat 2435435090617082,
    Int.negSucc 503404711420689, Int.negSucc 513217231824854, Int.ofNat 351283412403701, Int.ofNat 33434122663081, Int.negSucc 147948360349275, Int.ofNat 47463949909782, Int.ofNat 47610568723457, Int.negSucc 39732757117778,
    Int.negSucc 8155813182572, Int.ofNat 21817463133504, Int.negSucc 4110992448519, Int.negSucc 9304251899094, Int.ofNat 5569519455420, Int.ofNat 2963605421494, Int.negSucc 4262948215814, Int.negSucc 55317667578,
    Int.ofNat 2768376343459, Int.negSucc 1187408996871, Int.negSucc 1336133670608, Int.ofNat 1254009323312, Int.ofNat 404515436649, Int.negSucc 883096968033, Int.ofNat 39036887264, Int.ofNat 448630348211,
    Int.negSucc 163889778655, Int.negSucc 111320816343, Int.ofNat 90734017277, Int.ofNat 40538459010, Int.negSucc 69250667465, Int.negSucc 41197484866, Int.ofNat 66766313566, Int.ofNat 9493265769,
    Int.negSucc 9853904125, Int.negSucc 15478633221, Int.negSucc 11811656559, Int.ofNat 14125102404, Int.ofNat 5167884687, Int.ofNat 3014391680, Int.negSucc 3487974819, Int.negSucc 3146102767,
    Int.negSucc 378127976, Int.negSucc 373223373, Int.ofNat 770219807, Int.ofNat 171747504, Int.ofNat 219788931, Int.ofNat 35193914, Int.ofNat 21155539, Int.ofNat 1229093,
    Int.ofNat 380989, Int.negSucc 207975, Int.negSucc 75824, Int.negSucc 24920, Int.negSucc 6515, Int.negSucc 1219, Int.negSucc 245, Int.negSucc 32,
    Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1625043839801178932, Int.ofNat 3184249594203223738, Int.negSucc 2952109544883407578, Int.ofNat 2473398946320983667, Int.negSucc 1705167735157756515, Int.ofNat 752095907417022886, Int.ofNat 118690100912118298, Int.negSucc 631318810492969368,
    Int.ofNat 702293491402277214, Int.negSucc 485326096813531166, Int.ofNat 220957722078232629, Int.negSucc 57382358379205665, Int.ofNat 2930796851048045, Int.ofNat 353553474966464, Int.ofNat 3042095036906174, Int.negSucc 1948795777266724,
    Int.negSucc 89981173498943, Int.ofNat 619086108101716, Int.negSucc 231358567667057, Int.negSucc 112203056034239, Int.ofNat 141899545495743, Int.negSucc 16012376926009, Int.negSucc 58036913897473, Int.ofNat 30409851940317,
    Int.ofNat 16075194685629, Int.negSucc 20601214337437, Int.ofNat 102538482786, Int.ofNat 10278194886445, Int.negSucc 4076886328075, Int.negSucc 3981097217767, Int.ofNat 3927345066576, Int.ofNat 723735262996,
    Int.negSucc 2795458526778, Int.ofNat 816137816516, Int.ofNat 1463319529867, Int.negSucc 1056849144657, Int.negSucc 563442943805, Int.ofNat 750202649219, Int.ofNat 86033342685, Int.negSucc 378423098570,
    Int.ofNat 83623615061, Int.ofNat 102365658895, Int.negSucc 5556844727, Int.negSucc 39579477766, Int.negSucc 28371262897, Int.ofNat 13032874285, Int.ofNat 1716791576, Int.ofNat 39364009051,
    Int.negSucc 12305951350, Int.negSucc 28346581274, Int.ofNat 3148505412, Int.ofNat 5340374020, Int.ofNat 11110123524, Int.negSucc 1154098128, Int.negSucc 2891359049, Int.negSucc 2209346848,
    Int.negSucc 1484142033, Int.ofNat 746247800, Int.ofNat 155741371, Int.ofNat 452290293, Int.ofNat 87498925, Int.ofNat 67257013, Int.ofNat 7339890, Int.ofNat 3178677,
    Int.negSucc 270664, Int.negSucc 134522, Int.negSucc 75322, Int.negSucc 22255, Int.negSucc 4930, Int.negSucc 1097, Int.negSucc 164, Int.negSucc 28,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_4_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 828457195094470957, Int.negSucc 1560788498337066184, Int.ofNat 1272581484514644339, Int.negSucc 807789822812225394, Int.ofNat 233986450962562078, Int.ofNat 307999260967506400, Int.negSucc 650117308905272794, Int.ofNat 702293491402277214,
    Int.negSucc 522373684435764367, Int.ofNat 270043476462000262, Int.negSucc 84840674664272328, Int.ofNat 6586175776619009, Int.ofNat 4198291545071440, Int.ofNat 2036770520073777, Int.negSucc 3436255761918687, Int.ofNat 973799525761361,
    Int.ofNat 620043613428003, Int.negSucc 571431452952901, Int.ofNat 66893181906384, Int.ofNat 170950269617797, Int.negSucc 114281622661394, Int.negSucc 19181536554623, Int.ofNat 62381277908198, Int.negSucc 17176897983790,
    Int.negSucc 23034040846917, Int.ofNat 17345119396708, Int.ofNat 4202694650218, Int.negSucc 10387806479688, Int.ofNat 2004696429367, Int.ofNat 4895661275376, Int.negSucc 3165153970303, Int.negSucc 1573370091884,
    Int.ofNat 2788589402041, Int.negSucc 284031833340, Int.negSucc 1721748633203, Int.ofNat 848656828578, Int.ofNat 755886618792, Int.negSucc 760223075994, Int.negSucc 168867855749, Int.ofNat 448197832996,
    Int.negSucc 79751746098, Int.negSucc 126546748502, Int.ofNat 67076494500, Int.ofNat 36824483959, Int.negSucc 60880520548, Int.negSucc 36517120836, Int.ofNat 70773225378, Int.ofNat 7404772142,
    Int.negSucc 19728365214, Int.negSucc 13270853683, Int.negSucc 7095482818, Int.ofNat 15217873518, Int.ofNat 4293628820, Int.ofNat 1165139265, Int.negSucc 3624766320, Int.negSucc 2967002419,
    Int.negSucc 8678645, Int.negSucc 171834182, Int.ofNat 734742177, Int.ofNat 163650943, Int.ofNat 174868382, Int.ofNat 25995337, Int.ofNat 13920889, Int.ofNat 383475,
    Int.ofNat 18608, Int.negSucc 186938, Int.negSucc 63917, Int.negSucc 17566, Int.negSucc 4337, Int.negSucc 736, Int.negSucc 139, Int.negSucc 16,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 85198377899165749, Int.ofNat 109586348808843131, Int.ofNat 59885157215955579, Int.negSucc 296187809817902362, Int.ofNat 526410432401707073, Int.negSucc 662470108371512909, Int.ofNat 644415741491812717, Int.negSucc 485326096813531166,
    Int.ofNat 270043476462000262, Int.negSucc 96407865905538243, Int.ofNat 10191881529927627, Int.ofNat 7373253409407985, Int.negSucc 102139986648775, Int.negSucc 4344629483181306, Int.ofNat 2434683040156221, Int.ofNat 214563889584843,
    Int.negSucc 862596662856074, Int.ofNat 358780022679778, Int.ofNat 98588864586586, Int.negSucc 188487184273304, Int.ofNat 65846823026775, Int.ofNat 51287775671930, Int.negSucc 57307954417170, Int.ofNat 700175851581,
    Int.ofNat 27582533812462, Int.negSucc 11885458978353, Int.negSucc 8430669479181, Int.ofNat 9626936154341, Int.ofNat 289818744800, Int.negSucc 5407262845262, Int.ofNat 2202270035307, Int.ofNat 2260185165536,
    Int.negSucc 2473123962142, Int.negSucc 277277464755, Int.ofNat 1729834509142, Int.negSucc 490532515629, Int.negSucc 920971811487, Int.ofNat 550255735804, Int.ofNat 340437744578, Int.negSucc 360142870949,
    Int.negSucc 31325301238, Int.ofNat 131015071695, Int.ofNat 25561485265, Int.negSucc 63385434054, Int.negSucc 41706100133, Int.ofNat 36437984672, Int.ofNat 9355381659, Int.ofNat 23959482992,
    Int.negSucc 15751888988, Int.negSucc 26284069862, Int.ofNat 7706701765, Int.ofNat 7126901336, Int.ofNat 8948164408, Int.negSucc 2349327584, Int.negSucc 3503528188, Int.negSucc 1683370458,
    Int.negSucc 1084832285, Int.ofNat 850587565, Int.ofNat 202015181, Int.ofNat 376375203, Int.ofNat 69144844, Int.ofNat 46149145, Int.ofNat 4035134, Int.ofNat 1413308,
    Int.negSucc 341966, Int.negSucc 144679, Int.negSucc 54792, Int.negSucc 15141, Int.negSucc 2950, Int.negSucc 610, Int.negSucc 82, Int.negSucc 13,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 247267131907731726, Int.ofNat 511748718791517527, Int.negSucc 553402229305710381, Int.ofNat 591786002745029088, Int.negSucc 590148720783061653, Int.ofNat 520408817329696558, Int.negSucc 384401291568300179, Int.ofNat 220957722078232629,
    Int.negSucc 84840674664272328, Int.ofNat 10191881529927627, Int.ofNat 8562332719179276, Int.negSucc 1836205464216228, Int.negSucc 4590120624370528, Int.ofNat 3793032615554160, Int.negSucc 505345736569019, Int.negSucc 1004568296046016,
    Int.ofNat 701165188293904, Int.negSucc 62568526659727, Int.negSucc 206740421570157, Int.ofNat 155440881510518, Int.negSucc 6382890686038, Int.negSucc 71962155459171, Int.ofNat 41686350708964, Int.ofNat 16041119149544,
    Int.negSucc 27753653908143, Int.ofNat 4380366211716, Int.ofNat 11649292965382, Int.negSucc 7480977071694, Int.negSucc 2827724677648, Int.ofNat 5489180641395, Int.negSucc 864919567063, Int.negSucc 2930742542756,
    Int.ofNat 2074928037271, Int.ofNat 862229567919, Int.negSucc 1778198499611, Int.ofNat 167020917559, Int.ofNat 1016083681651, Int.negSucc 453393724519, Int.negSucc 384488578402, Int.ofNat 362406360885,
    Int.ofNat 30758790996, Int.negSucc 114059405123, Int.ofNat 25419243268, Int.ofNat 22745221898, Int.negSucc 40462093990, Int.negSucc 26304824478, Int.ofNat 68331779397, Int.ofNat 2596996911,
    Int.negSucc 29149031374, Int.negSucc 8962132933, Int.negSucc 1081508002, Int.ofNat 15436955160, Int.ofNat 2653512277, Int.negSucc 949299100, Int.negSucc 3513773466, Int.negSucc 2571215817,
    Int.ofNat 398564608, Int.ofNat 31352259, Int.ofNat 661157500, Int.ofNat 143382586, Int.ofNat 125334473, Int.ofNat 16388986, Int.ofNat 7426977, Int.negSucc 241824,
    Int.negSucc 200484, Int.negSucc 147175, Int.negSucc 46253, Int.negSucc 10602, Int.negSucc 2414, Int.negSucc 362, Int.negSucc 62, Int.negSucc 6,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 242118177747531350, Int.negSucc 479093306093626148, Int.ofNat 460071576983513380, Int.negSucc 418676114742406599, Int.ofNat 347967468863375749, Int.negSucc 250975249941989962, Int.ofNat 145330582739372835, Int.negSucc 57382358379205665,
    Int.ofNat 6586175776619009, Int.ofNat 7373253409407985, Int.negSucc 1836205464216228, Int.negSucc 4583522357455473, Int.ofNat 4588891746493215, Int.negSucc 1202494954103222, Int.negSucc 992174753843904, Int.ofNat 1018904506160125,
    Int.negSucc 273846806989643, Int.negSucc 175282100769669, Int.ofNat 219705202458945, Int.negSucc 83035852229032, Int.negSucc 47854695458069, Int.ofNat 74177890621932, Int.negSucc 17306465958663, Int.negSucc 29491130503682,
    Int.ofNat 22723886755034, Int.ofNat 3875719771056, Int.negSucc 12992724588186, Int.ofNat 4265077768033, Int.ofNat 4922017928046, Int.negSucc 4730433496785, Int.negSucc 604371026076, Int.ofNat 3208523102419,
    Int.negSucc 1287820177556, Int.negSucc 1444891566841, Int.ofNat 1525361376683, Int.ofNat 307833821873, Int.negSucc 1093309212065, Int.ofNat 171722692547, Int.ofNat 555121977579, Int.negSucc 253669186488,
    Int.negSucc 150441742740, Int.ofNat 129712742981, Int.ofNat 58134015508, Int.negSucc 78706675277, Int.negSucc 52853837946, Int.ofNat 60614400980, Int.ofNat 15638386309, Int.ofNat 3218884956,
    Int.negSucc 18160041039, Int.negSucc 20556003868, Int.ofNat 12586519384, Int.ofNat 7859258253, Int.ofNat 5796961665, Int.negSucc 3512966403, Int.negSucc 3803883136, Int.negSucc 972036263,
    Int.negSucc 620087986, Int.ofNat 896656493, Int.ofNat 221330755, Int.ofNat 285557740, Int.ofNat 47979244, Int.ofNat 26820047, Int.ofNat 1352745, Int.ofNat 202600,
    Int.negSucc 327177, Int.negSucc 120951, Int.negSucc 34099, Int.negSucc 8598, Int.negSucc 1444, Int.negSucc 269, Int.negSucc 31, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 127110047651224481, Int.ofNat 245936155164475013, Int.negSucc 221107676874002861, Int.ofNat 180737606304524440, Int.negSucc 128971342581915900, Int.ofNat 74607667856890147, Int.negSucc 29480990369862301, Int.ofNat 2930796851048045,
    Int.ofNat 4198291545071440, Int.negSucc 102139986648775, Int.negSucc 4590120624370528, Int.ofNat 4588891746493215, Int.negSucc 1490845504630965, Int.negSucc 929408269346480, Int.ofNat 1240039553637897, Int.negSucc 477794468352892,
    Int.negSucc 119838103970329, Int.ofNat 256788655924653, Int.negSucc 150367714128656, Int.ofNat 537782716456, Int.ofNat 80084667881991, Int.negSucc 55960701911863, Int.negSucc 10148159853842, Int.ofNat 35186070447399,
    Int.negSucc 12460514198888, Int.negSucc 11334942779300, Int.ofNat 11814021348719, Int.negSucc 182378268785, Int.negSucc 6361675531684, Int.ofNat 3392964141555, Int.ofNat 2046031185978, Int.negSucc 3173256757797,
    Int.ofNat 475316744713, Int.ofNat 1799956752665, Int.negSucc 1211140285615, Int.negSucc 655989838904, Int.ofNat 974494169912, Int.ofNat 36680412942, Int.negSucc 507628332860, Int.ofNat 163401209000,
    Int.ofNat 136188821601, Int.negSucc 58100055349, Int.negSucc 29166794846, Int.negSucc 5647019682, Int.negSucc 5631824925, Int.negSucc 9562280771, Int.ofNat 54606764696, Int.negSucc 5313273318,
    Int.negSucc 34597443396, Int.negSucc 2059843858, Int.ofNat 5169849664, Int.ofNat 13972540751, Int.ofNat 247849368, Int.negSucc 2941927266, Int.negSucc 2996176586, Int.negSucc 1934456787,
    Int.ofNat 765629256, Int.ofNat 193731314, Int.ofNat 545259461, Int.ofNat 111062813, Int.ofNat 77899229, Int.ofNat 7980929, Int.ofNat 2704527, Int.negSucc 535144,
    Int.negSucc 256094, Int.negSucc 97578, Int.negSucc 27527, Int.negSucc 5241, Int.negSucc 1067, Int.negSucc 136, Int.negSucc 20, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43145965478224586, Int.negSucc 81744284952272923, Int.ofNat 68880283823809944, Int.negSucc 50130777574058755, Int.ofNat 29577653520472871, Int.negSucc 12198404633061324, Int.ofNat 1976840727688631, Int.ofNat 353553474966464,
    Int.ofNat 2036770520073777, Int.negSucc 4344629483181306, Int.ofNat 3793032615554160, Int.negSucc 1202494954103222, Int.negSucc 929408269346480, Int.ofNat 1318322022760342, Int.negSucc 605077210135115, Int.negSucc 68997619926456,
    Int.ofNat 277090536218515, Int.negSucc 196832413822605, Int.ofNat 48871286986814, Int.ofNat 62513020619798, Int.negSucc 81753786235061, Int.ofNat 22616274772883, Int.ofNat 32409955328207, Int.negSucc 30697576248923,
    Int.negSucc 536619858315, Int.ofNat 15527496833907, Int.negSucc 7845387121794, Int.negSucc 3813009734367, Int.ofNat 6454307532478, Int.negSucc 1251382441200, Int.negSucc 3230859385818, Int.ofNat 2600504609026,
    Int.ofNat 577134888867, Int.negSucc 2058148668779, Int.ofNat 658556697305, Int.ofNat 1057194206626, Int.negSucc 862419128115, Int.negSucc 308965686730, Int.ofNat 595139071071, Int.negSucc 55571600500,
    Int.negSucc 216892122045, Int.ofNat 81315977191, Int.ofNat 73120597127, Int.negSucc 72138776695, Int.negSucc 53921636424, Int.ofNat 76678024880, Int.ofNat 16746823036, Int.negSucc 19556657535,
    Int.negSucc 17346683674, Int.negSucc 10817074955, Int.ofNat 16434291690, Int.ofNat 6701140537, Int.ofNat 1893622892, Int.negSucc 4247462846, Int.negSucc 3580000807, Int.negSucc 151278625,
    Int.negSucc 164047678, Int.ofNat 850262852, Int.ofNat 204226927, Int.ofNat 190501422, Int.ofNat 27362867, Int.ofNat 12027647, Int.negSucc 295526, Int.negSucc 361327,
    Int.negSucc 245133, Int.negSucc 78754, Int.negSucc 17311, Int.negSucc 3859, Int.negSucc 544, Int.negSucc 87, Int.negSucc 8, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10529516626681487, Int.ofNat 19584742440165036, Int.negSucc 15619878915610770, Int.ofNat 10426208323397126, Int.negSucc 5691130523674249, Int.ofNat 2845554595651123, Int.negSucc 2285081135802092, Int.ofNat 3042095036906174,
    Int.negSucc 3436255761918687, Int.ofNat 2434683040156221, Int.negSucc 505345736569019, Int.negSucc 992174753843904, Int.ofNat 1240039553637897, Int.negSucc 605077210135115, Int.negSucc 48185828856987, Int.ofNat 286750911820254,
    Int.negSucc 223703874010951, Int.ofNat 82268053571000, Int.ofNat 36937321857524, Int.negSucc 88837267382721, Int.ofNat 54151783081497, Int.ofNat 14712090484445, Int.negSucc 41651799094001, Int.ofNat 16564093168060,
    Int.ofNat 12578067054312, Int.negSucc 15135501756309, Int.ofNat 2143768064581, Int.ofNat 6702659898087, Int.negSucc 5172348574142, Int.negSucc 948662408025, Int.ofNat 3715182241076, Int.negSucc 1576355932929,
    Int.negSucc 1417261149394, Int.ofNat 1832032010535, Int.negSucc 19979774430, Int.negSucc 1220923716918, Int.ofNat 481158652867, Int.ofNat 548795455900, Int.negSucc 420940882307, Int.negSucc 107275855372,
    Int.ofNat 180677284350, Int.ofNat 33855197071, Int.negSucc 76664694859, Int.negSucc 44055136803, Int.ofNat 38336775539, Int.ofNat 10853051961, Int.ofNat 27410006622, Int.negSucc 14743392196,
    Int.negSucc 32230473114, Int.ofNat 6902455727, Int.ofNat 9724585692, Int.ofNat 10266095763, Int.negSucc 2489301477, Int.negSucc 4284514211, Int.negSucc 2010058162, Int.negSucc 1127049684,
    Int.ofNat 998129956, Int.ofNat 277723768, Int.ofNat 397381899, Int.ofNat 72092766, Int.ofNat 39229911, Int.ofNat 2086517, Int.ofNat 106838, Int.negSucc 524745,
    Int.negSucc 198697, Int.negSucc 52013, Int.negSucc 12775, Int.negSucc 1988, Int.negSucc 346, Int.negSucc 36, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2959447644711272, Int.negSucc 5596124223742064, Int.ofNat 4770545006434573, Int.negSucc 3796618411688320, Int.ofNat 3045365473361862, Int.negSucc 2661466347019286, Int.ofNat 2435435090617082, Int.negSucc 1948795777266724,
    Int.ofNat 973799525761361, Int.ofNat 214563889584843, Int.negSucc 1004568296046016, Int.ofNat 1018904506160125, Int.negSucc 477794468352892, Int.negSucc 68997619926456, Int.ofNat 286750911820254, Int.negSucc 232814462070156,
    Int.ofNat 98168035250417, Int.ofNat 17813276892609, Int.negSucc 84210629310524, Int.ofNat 75197360469041, Int.negSucc 9269235728044, Int.negSucc 41252780010782, Int.ofNat 33588502490507, Int.ofNat 2311907493528,
    Int.negSucc 19028050230864, Int.ofNat 9684289399658, Int.ofNat 3913622999803, Int.negSucc 7606551695187, Int.ofNat 2628646379422, Int.ofNat 3039149676491, Int.negSucc 3523783030773, Int.ofNat 282626948813,
    Int.ofNat 2068304614133, Int.negSucc 1465362630915, Int.negSucc 598542719881, Int.ofNat 1257649577545, Int.negSucc 174195005352, Int.negSucc 650300645985, Int.ofNat 353428587970, Int.ofNat 160393895223,
    Int.negSucc 167496253690, Int.negSucc 6556893758, Int.ofNat 47150485836, Int.negSucc 34696437495, Int.negSucc 36450849090, Int.ofNat 73278585661, Int.ofNat 8956600901, Int.negSucc 37321906819,
    Int.negSucc 11033311362, Int.ofNat 1170084703, Int.ofNat 17376110900, Int.ofNat 3348308765, Int.negSucc 2023849024, Int.negSucc 4120870272, Int.negSucc 2761398893, Int.ofNat 614441986,
    Int.ofNat 187145684, Int.ofNat 702710698, Int.ofNat 154591857, Int.ofNat 105516205, Int.ofNat 11028076, Int.ofNat 3048581, Int.negSucc 885166, Int.negSucc 429224,
    Int.negSucc 141723, Int.negSucc 38710, Int.negSucc 6699, Int.negSucc 1261, Int.negSucc 142, Int.negSucc 18, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1223701888820295, Int.ofNat 2359488195345471, Int.negSucc 2123585325207692, Int.ofNat 1800310658033573, Int.negSucc 1434310281165371, Int.ofNat 1015763447416783, Int.negSucc 503404711420689, Int.negSucc 89981173498943,
    Int.ofNat 620043613428003, Int.negSucc 862596662856074, Int.ofNat 701165188293904, Int.negSucc 273846806989643, Int.negSucc 119838103970329, Int.ofNat 277090536218515, Int.negSucc 223703874010951, Int.ofNat 98168035250417,
    Int.ofNat 11259631266641, Int.negSucc 78654297512184, Int.ofNat 84757391504550, Int.negSucc 29673009291289, Int.negSucc 33185822278370, Int.ofNat 45324760640554, Int.negSucc 11948603068335, Int.negSucc 17751049911095,
    Int.ofNat 17185805745643, Int.negSucc 1370497817908, Int.negSucc 7831717182445, Int.ofNat 5988783997875, Int.ofNat 530705732113, Int.negSucc 4130953482264, Int.ofNat 2336920877237, Int.ofNat 1129492927509,
    Int.negSucc 2236631264892, Int.ofNat 619828676892, Int.ofNat 1181349141066, Int.negSucc 1039060410692, Int.negSucc 313820606937, Int.ofNat 762696912653, Int.negSucc 100929879199, Int.negSucc 307631563703,
    Int.ofNat 118070738482, Int.ofNat 112384492020, Int.negSucc 86714531908, Int.negSucc 73218393173, Int.ofNat 75146442524, Int.ofNat 25988868625, Int.negSucc 8655371360, Int.negSucc 21123151429,
    Int.negSucc 20201725763, Int.ofNat 15599217645, Int.ofNat 10378052910, Int.ofNat 4560225197, Int.negSucc 4643872353, Int.negSucc 4493254740, Int.negSucc 694693645, Int.negSucc 322901163,
    Int.ofNat 1021773361, Int.ofNat 269156972, Int.ofNat 242935047, Int.ofNat 35593499, Int.ofNat 13613005, Int.negSucc 842968, Int.negSucc 734565, Int.negSucc 347735,
    Int.negSucc 107170, Int.negSucc 20854, Int.negSucc 4264, Int.negSucc 519, Int.negSucc 71, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 228402629100894, Int.negSucc 415028984815677, Int.ofNat 297124707939389, Int.negSucc 120484843462610, Int.negSucc 92823369105300, Int.ofNat 317431476163696, Int.negSucc 513217231824854, Int.ofNat 619086108101716,
    Int.negSucc 571431452952901, Int.ofNat 358780022679778, Int.negSucc 62568526659727, Int.negSucc 175282100769669, Int.ofNat 256788655924653, Int.negSucc 196832413822605, Int.ofNat 82268053571000, Int.ofNat 17813276892609,
    Int.negSucc 78654297512184, Int.ofNat 86987639469465, Int.negSucc 40671706447507, Int.negSucc 24123240611313, Int.ofNat 50728980217431, Int.negSucc 25072041565041, Int.negSucc 12284814274328, Int.ofNat 22579322320644,
    Int.negSucc 8107682168740, Int.negSucc 6326925274318, Int.ofNat 8442411809516, Int.negSucc 2651041819893, Int.negSucc 3154060752086, Int.ofNat 4035682170352, Int.negSucc 718211612227, Int.negSucc 2077916092286,
    Int.ofNat 1813472488825, Int.ofNat 191839990155, Int.negSucc 1379196408156, Int.ofNat 574143407029, Int.ofNat 626586027245, Int.negSucc 558239790747, Int.negSucc 97236033653, Int.ofNat 250240302477,
    Int.ofNat 510168599, Int.negSucc 86473096837, Int.negSucc 23555375190, Int.ofNat 25530901828, Int.negSucc 375481163, Int.ofNat 43482385168, Int.negSucc 7430188683, Int.negSucc 41252580658,
    Int.ofNat 1207478328, Int.ofNat 11155318556, Int.ofNat 13843633316, Int.negSucc 1364452101, Int.negSucc 4809535158, Int.negSucc 2928665379, Int.negSucc 1525738573, Int.ofNat 1113777843,
    Int.ofNat 356305151, Int.ofNat 484089417, Int.ofNat 90160555, Int.ofNat 43327176, Int.ofNat 1311684, Int.negSucc 714716, Int.negSucc 757364, Int.negSucc 269885,
    Int.negSucc 60003, Int.negSucc 13379, Int.negSucc 1770, Int.negSucc 260, Int.negSucc 21, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 172694565031308, Int.negSucc 355081159115319, Int.ofNat 380039876293374, Int.negSucc 409395111886334, Int.ofNat 426834077246434, Int.negSucc 413575685829702, Int.ofNat 351283412403701, Int.negSucc 231358567667057,
    Int.ofNat 66893181906384, Int.ofNat 98588864586586, Int.negSucc 206740421570157, Int.ofNat 219705202458945, Int.negSucc 150367714128656, Int.ofNat 48871286986814, Int.ofNat 36937321857524, Int.negSucc 84210629310524,
    Int.ofNat 84757391504550, Int.negSucc 40671706447507, Int.negSucc 20180661905073, Int.ofNat 52106552461549, Int.negSucc 33992303089039, Int.negSucc 5686406328964, Int.ofNat 24872905388785, Int.negSucc 14663604441747,
    Int.negSucc 3289452967454, Int.ofNat 9883566087306, Int.negSucc 5428254923782, Int.negSucc 1312698726097, Int.ofNat 4590502440477, Int.negSucc 2703041917519, Int.negSucc 1127451471591, Int.ofNat 2517835821634,
    Int.negSucc 1030823346095, Int.negSucc 1024879542764, Int.ofNat 1372500849503, Int.negSucc 64823227782, Int.negSucc 848557116998, Int.ofNat 430130019808, Int.ofNat 260758583559, Int.negSucc 265024244772,
    Int.negSucc 25032456225, Int.ofNat 102406095815, Int.negSucc 41379580067, Int.negSucc 64054249023, Int.ofNat 82082242906, Int.ofNat 23323756896, Int.negSucc 39970467427, Int.negSucc 17998888893,
    Int.negSucc 1640594791, Int.ofNat 19983189783, Int.ofNat 6121330886, Int.negSucc 1657497627, Int.negSucc 5155249771, Int.negSucc 3439961496, Int.ofNat 577927368, Int.ofNat 258821442,
    Int.ofNat 830617946, Int.ofNat 189780513, Int.ofNat 113746115, Int.ofNat 9992977, Int.ofNat 1134469, Int.negSucc 1419589, Int.negSucc 612595, Int.negSucc 159558,
    Int.negSucc 39035, Int.negSucc 5624, Int.negSucc 885, Int.negSucc 76, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 106987831119236, Int.ofNat 208684447337942, Int.negSucc 191700866999745, Int.ofNat 160280362255747, Int.negSucc 111635951850454, Int.ofNat 45449082729857, Int.ofNat 33434122663081, Int.negSucc 112203056034239,
    Int.ofNat 170950269617797, Int.negSucc 188487184273304, Int.ofNat 155440881510518, Int.negSucc 83035852229032, Int.ofNat 537782716456, Int.ofNat 62513020619798, Int.negSucc 88837267382721, Int.ofNat 75197360469041,
    Int.negSucc 29673009291289, Int.negSucc 24123240611313, Int.ofNat 52106552461549, Int.negSucc 37207953311912, Int.negSucc 1284682694032, Int.ofNat 25383851415950, Int.negSucc 19629794548423, Int.ofNat 539215780978,
    Int.ofNat 10302695728050, Int.negSucc 7866862682874, Int.ofNat 691151554083, Int.ofNat 4028129756280, Int.negSucc 4047852803715, Int.ofNat 486607328379, Int.ofNat 2414315031265, Int.negSucc 2021809438772,
    Int.negSucc 179304903649, Int.ofNat 1502744096846, Int.negSucc 870931300224, Int.negSucc 568114975743, Int.ofNat 874062651040, Int.negSucc 18572693178, Int.negSucc 426519632665, Int.ofNat 118336745653,
    Int.ofNat 165853821863, Int.negSucc 93649882914, Int.negSucc 94895522977, Int.ofNat 77212595166, Int.ofNat 35370066712, Int.negSucc 5338698964, Int.negSucc 23599919644, Int.negSucc 26573054968,
    Int.ofNat 15450757832, Int.ofNat 14006638193, Int.ofNat 6052985848, Int.negSucc 5344421745, Int.negSucc 5426541882, Int.negSucc 981548615, Int.negSucc 292810927, Int.ofNat 1196476578,
    Int.ofNat 334113424, Int.ofNat 257708838, Int.ofNat 34364423, Int.ofNat 8971081, Int.negSucc 2112085, Int.negSucc 1230243, Int.negSucc 391549, Int.negSucc 106011,
    Int.negSucc 16709, Int.negSucc 2814, Int.negSucc 257, Int.negSucc 24, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32027414449200, Int.ofNat 68139950420516, Int.negSucc 79798931987479, Int.ofNat 97682684059172, Int.negSucc 118614500501541, Int.ofNat 137690597321733, Int.negSucc 147948360349275, Int.ofNat 141899545495743,
    Int.negSucc 114281622661394, Int.ofNat 65846823026775, Int.negSucc 6382890686038, Int.negSucc 47854695458069, Int.ofNat 80084667881991, Int.negSucc 81753786235061, Int.ofNat 54151783081497, Int.negSucc 9269235728044,
    Int.negSucc 33185822278370, Int.ofNat 50728980217431, Int.negSucc 33992303089039, Int.negSucc 1284682694032, Int.ofNat 25469911402430, Int.negSucc 22284364673414, Int.ofNat 3416174613126, Int.ofNat 10063235351860,
    Int.negSucc 9944265084671, Int.ofNat 2578792515091, Int.ofNat 3264239550984, Int.negSucc 4647553644548, Int.ofNat 2187326507259, Int.ofNat 1530792181260, Int.negSucc 2716115424120, Int.ofNat 928197797009,
    Int.ofNat 1061880315678, Int.negSucc 1423088680186, Int.ofNat 215256073644, Int.ofNat 882459202904, Int.negSucc 558520912311, Int.negSucc 237736558311, Int.ofNat 329213302975, Int.ofNat 23567951023,
    Int.negSucc 125726104795, Int.negSucc 18428966428, Int.ofNat 35915350492, Int.negSucc 6495034973, Int.ofNat 46435093168, Int.negSucc 1574681787, Int.negSucc 48741179689, Int.negSucc 2212444806,
    Int.ofNat 14422200418, Int.ofNat 16339155749, Int.negSucc 1232071890, Int.negSucc 5934184429, Int.negSucc 3561123050, Int.negSucc 1599567380, Int.ofNat 1344269566, Int.ofNat 475395309,
    Int.ofNat 512107463, Int.ofNat 89864179, Int.ofNat 32263057, Int.negSucc 1753694, Int.negSucc 2095950, Int.negSucc 883684, Int.negSucc 268073, Int.negSucc 46511,
    Int.negSucc 8399, Int.negSucc 814, Int.negSucc 82, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53386978615076, Int.negSucc 106197614443631, Int.ofNat 103726469386812, Int.negSucc 98490094504670, Int.ofNat 88403614462349, Int.negSucc 71886356661076, Int.ofNat 47463949909782, Int.negSucc 16012376926009,
    Int.negSucc 19181536554623, Int.ofNat 51287775671930, Int.negSucc 71962155459171, Int.ofNat 74177890621932, Int.negSucc 55960701911863, Int.ofNat 22616274772883, Int.ofNat 14712090484445, Int.negSucc 41252780010782,
    Int.ofNat 45324760640554, Int.negSucc 25072041565041, Int.negSucc 5686406328964, Int.ofNat 25383851415950, Int.negSucc 22284364673414, Int.ofNat 4380292568994, Int.ofNat 9777114565463, Int.negSucc 11078557869281,
    Int.ofNat 4065660030742, Int.ofNat 2699941025650, Int.negSucc 4867576261024, Int.ofNat 3230416390557, Int.ofNat 365251357576, Int.negSucc 2895076762227, Int.ofNat 2012585441764, Int.ofNat 415607167549,
    Int.negSucc 1648858951897, Int.ofNat 989638495613, Int.ofNat 485273336887, Int.negSucc 1010273253432, Int.ofNat 251731672587, Int.ofNat 461283639409, Int.negSucc 288990943541, Int.negSucc 114965514742,
    Int.ofNat 144855363137, Int.negSucc 14800392529, Int.negSucc 89212698475, Int.ofNat 82105498736, Int.ofNat 37606590888, Int.negSucc 47639264679, Int.negSucc 23877207913, Int.ofNat 304979120,
    Int.ofNat 23180591397, Int.ofNat 7617139292, Int.negSucc 2856350222, Int.negSucc 6257775141, Int.negSucc 3759381479, Int.ofNat 869542938, Int.ofNat 475693772, Int.ofNat 893872177,
    Int.ofNat 196423735, Int.ofNat 89342380, Int.ofNat 2772052, Int.negSucc 2676039, Int.negSucc 1822082, Int.negSucc 630939, Int.negSucc 121493, Int.negSucc 23575,
    Int.negSucc 2429, Int.negSucc 255, Int.negSucc 11, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2905485067330, Int.ofNat 4142705710375, Int.ofNat 1130027371611, Int.negSucc 9577300412073, Int.ofNat 21055123177328, Int.negSucc 34255993799047, Int.ofNat 47610568723457, Int.negSucc 58036913897473,
    Int.ofNat 62381277908198, Int.negSucc 57307954417170, Int.ofNat 41686350708964, Int.negSucc 17306465958663, Int.negSucc 10148159853842, Int.ofNat 32409955328207, Int.negSucc 41651799094001, Int.ofNat 33588502490507,
    Int.negSucc 11948603068335, Int.negSucc 12284814274328, Int.ofNat 24872905388785, Int.negSucc 19629794548423, Int.ofNat 3416174613126, Int.ofNat 9777114565463, Int.negSucc 11340000805227, Int.ofNat 4848429037550,
    Int.ofNat 2111921448393, Int.negSucc 4925125969992, Int.ofNat 3692700422640, Int.negSucc 577576607858, Int.negSucc 2406793357329, Int.ofNat 2723689276706, Int.negSucc 398636673277, Int.negSucc 1552135501922,
    Int.ofNat 1438588374720, Int.negSucc 65004496414, Int.negSucc 1019983536060, Int.ofNat 742334204324, Int.ofNat 299887275179, Int.negSucc 544633178276, Int.ofNat 10759823049, Int.ofNat 257177500773,
    Int.negSucc 73139415634, Int.negSucc 138317485791, Int.ofNat 84368296125, Int.ofNat 55439966808, Int.negSucc 15488543916, Int.negSucc 30267121228, Int.negSucc 26853590129, Int.ofNat 18813380417,
    Int.ofNat 17621270493, Int.ofNat 5180466483, Int.negSucc 7059535952, Int.negSucc 6306020829, Int.negSucc 682783056, Int.ofNat 78481304, Int.ofNat 1353730937, Int.ofNat 368764931,
    Int.ofNat 210408789, Int.ofNat 18518823, Int.negSucc 1053957, Int.negSucc 3388895, Int.negSucc 1380165, Int.negSucc 298235, Int.negSucc 62352, Int.negSucc 6823,
    Int.negSucc 747, Int.negSucc 33, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23158109586055, Int.ofNat 46504330694362, Int.negSucc 47193597960126, Int.ofNat 47627274737254, Int.negSucc 47329199166008, Int.ofNat 44957603741890, Int.negSucc 39732757117778, Int.ofNat 30409851940317,
    Int.negSucc 17176897983790, Int.ofNat 700175851581, Int.ofNat 16041119149544, Int.negSucc 29491130503682, Int.ofNat 35186070447399, Int.negSucc 30697576248923, Int.ofNat 16564093168060, Int.ofNat 2311907493528,
    Int.negSucc 17751049911095, Int.ofNat 22579322320644, Int.negSucc 14663604441747, Int.ofNat 539215780978, Int.ofNat 10063235351860, Int.negSucc 11078557869281, Int.ofNat 4848429037550, Int.ofNat 1788498199399,
    Int.negSucc 4893432059505, Int.ofNat 4091026522987, Int.negSucc 1188880646911, Int.negSucc 1739541504232, Int.ofNat 2959103124021, Int.negSucc 1371647553635, Int.negSucc 1123019395897, Int.ofNat 1719444298386,
    Int.negSucc 626456385610, Int.negSucc 649409444907, Int.ofNat 1007668966777, Int.negSucc 180640172082, Int.negSucc 534748394557, Int.ofNat 289370019223, Int.ofNat 175215239066, Int.negSucc 162293290409,
    Int.negSucc 72666879473, Int.ofNat 69715940609, Int.ofNat 12279300505, Int.ofNat 31015952667, Int.negSucc 5246953130, Int.negSucc 53195509494, Int.negSucc 403924517, Int.ofNat 21122998986,
    Int.ofNat 16932172511, Int.negSucc 3464039112, Int.negSucc 7910404640, Int.negSucc 3507018990, Int.negSucc 1058245961, Int.ofNat 1714888369, Int.ofNat 593957472, Int.ofNat 436543318,
    Int.ofNat 58827049, Int.ofNat 7725179, Int.negSucc 5537771, Int.negSucc 2797676, Int.negSucc 688840, Int.negSucc 155663, Int.negSucc 18088, Int.negSucc 2062,
    Int.negSucc 95, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 8343921243308, Int.negSucc 16037006413962, Int.ofNat 14043883864865, Int.negSucc 10616909657167, Int.ofNat 5704514953990, Int.ofNat 687639622808, Int.negSucc 8155813182572, Int.ofNat 16075194685629,
    Int.negSucc 23034040846917, Int.ofNat 27582533812462, Int.negSucc 27753653908143, Int.ofNat 22723886755034, Int.negSucc 12460514198888, Int.negSucc 536619858315, Int.ofNat 12578067054312, Int.negSucc 19028050230864,
    Int.ofNat 17185805745643, Int.negSucc 8107682168740, Int.negSucc 3289452967454, Int.ofNat 10302695728050, Int.negSucc 9944265084671, Int.ofNat 4065660030742, Int.ofNat 2111921448393, Int.negSucc 4893432059505,
    Int.ofNat 4318511091831, Int.negSucc 1516938670405, Int.negSucc 1465109755285, Int.ofNat 2955891048861, Int.negSucc 2104594755053, Int.negSucc 513856170124, Int.ofNat 1971200413272, Int.negSucc 1183717784613,
    Int.negSucc 264025253271, Int.ofNat 1073931355249, Int.negSucc 702874910325, Int.negSucc 271254347409, Int.ofNat 600171564069, Int.negSucc 103304433051, Int.negSucc 262615338044, Int.ofNat 110990610353,
    Int.ofNat 60265892202, Int.negSucc 90664750681, Int.ofNat 63175445586, Int.ofNat 46065459049, Int.negSucc 59508171864, Int.negSucc 27791795493, Int.ofNat 10305664110, Int.ofNat 27297002367,
    Int.ofNat 5839981404, Int.negSucc 6480335036, Int.negSucc 7079306696, Int.negSucc 3215831620, Int.ofNat 1626906737, Int.ofNat 795475247, Int.ofNat 809250637, Int.ofNat 144983118,
    Int.ofNat 34287054, Int.negSucc 7452946, Int.negSucc 5226814, Int.negSucc 1498633, Int.negSucc 367393, Int.negSucc 45329, Int.negSucc 5371, Int.negSucc 254,
    Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8339133956428, Int.negSucc 16950676227650, Int.ofNat 17847563121411, Int.negSucc 19087676549746, Int.ofNat 20498096513850, Int.negSucc 21571971313610, Int.ofNat 21817463133504, Int.negSucc 20601214337437,
    Int.ofNat 17345119396708, Int.negSucc 11885458978353, Int.ofNat 4380366211716, Int.ofNat 3875719771056, Int.negSucc 11334942779300, Int.ofNat 15527496833907, Int.negSucc 15135501756309, Int.ofNat 9684289399658,
    Int.negSucc 1370497817908, Int.negSucc 6326925274318, Int.ofNat 9883566087306, Int.negSucc 7866862682874, Int.ofNat 2578792515091, Int.ofNat 2699941025650, Int.negSucc 4925125969992, Int.ofNat 4091026522987,
    Int.negSucc 1516938670405, Int.negSucc 1461249490244, Int.ofNat 2939885247797, Int.negSucc 2307972615138, Int.negSucc 14965920824, Int.ofNat 2001424309807, Int.negSucc 1658908687487, Int.negSucc 11052991841,
    Int.ofNat 1066780469286, Int.negSucc 968572831855, Int.ofNat 58126117841, Int.ofNat 712877410360, Int.negSucc 422781784984, Int.negSucc 270275538903, Int.ofNat 310559477005, Int.ofNat 36402851280,
    Int.negSucc 193660096094, Int.ofNat 71419093810, Int.ofNat 90410848923, Int.negSucc 37458624514, Int.negSucc 45532728335, Int.negSucc 15961463640, Int.ofNat 28338056975, Int.ofNat 18842650370,
    Int.ofNat 43503808, Int.negSucc 9791853692, Int.negSucc 6343443000, Int.ofNat 590022625, Int.ofNat 793126439, Int.ofNat 1344629003, Int.ofNat 304849860, Int.ofNat 98377390,
    Int.negSucc 6502692, Int.negSucc 8912238, Int.negSucc 3073917, Int.negSucc 820963, Int.negSucc 107518, Int.negSucc 13228, Int.negSucc 640, Int.negSucc 18,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6738153936340, Int.ofNat 13195373799924, Int.negSucc 12668620161338, Int.ofNat 11470868613160, Int.negSucc 9822327320156, Int.ofNat 7284472721079, Int.negSucc 4110992448519, Int.ofNat 102538482786,
    Int.ofNat 4202694650218, Int.negSucc 8430669479181, Int.ofNat 11649292965382, Int.negSucc 12992724588186, Int.ofNat 11814021348719, Int.negSucc 7845387121794, Int.ofNat 2143768064581, Int.ofNat 3913622999803,
    Int.negSucc 7831717182445, Int.ofNat 8442411809516, Int.negSucc 5428254923782, Int.ofNat 691151554083, Int.ofNat 3264239550984, Int.negSucc 4867576261024, Int.ofNat 3692700422640, Int.negSucc 1188880646911,
    Int.negSucc 1465109755285, Int.ofNat 2939885247797, Int.negSucc 2279266606144, Int.ofNat 219917744582, Int.ofNat 1743081070790, Int.negSucc 1931048210352, Int.ofNat 294135995232, Int.ofNat 1014418632140,
    Int.negSucc 1012087628282, Int.ofNat 309799270821, Int.ofNat 533485561891, Int.negSucc 614759992285, Int.negSucc 82573539586, Int.ofNat 392196419645, Int.negSucc 60853239239, Int.negSucc 212227064711,
    Int.ofNat 82151043783, Int.ofNat 82549240182, Int.negSucc 1632720082, Int.negSucc 32971504472, Int.negSucc 47293875913, Int.ofNat 13247529679, Int.ofNat 29220943464, Int.ofNat 12246708130,
    Int.negSucc 9073822794, Int.negSucc 9738981368, Int.negSucc 1888368537, Int.ofNat 282486732, Int.ofNat 1989698265, Int.ofNat 565156105, Int.ofNat 232282298, Int.ofNat 3459230,
    Int.negSucc 13610101, Int.negSucc 5949098, Int.negSucc 1739195, Int.negSucc 241685, Int.negSucc 30837, Int.negSucc 1527, Int.negSucc 45, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1890772092872, Int.ofNat 4049204267281, Int.negSucc 4571004306522, Int.ofNat 5580194740496, Int.negSucc 6713476784677, Int.ofNat 8126970018903, Int.negSucc 9304251899094, Int.ofNat 10278194886445,
    Int.negSucc 10387806479688, Int.ofNat 9626936154341, Int.negSucc 7480977071694, Int.ofNat 4265077768033, Int.negSucc 182378268785, Int.negSucc 3813009734367, Int.ofNat 6702659898087, Int.negSucc 7606551695187,
    Int.ofNat 5988783997875, Int.negSucc 2651041819893, Int.negSucc 1312698726097, Int.ofNat 4028129756280, Int.negSucc 4647553644548, Int.ofNat 3230416390557, Int.negSucc 577576607858, Int.negSucc 1739541504232,
    Int.ofNat 2955891048861, Int.negSucc 2307972615138, Int.ofNat 219917744582, Int.ofNat 1565399221909, Int.negSucc 2012291450406, Int.ofNat 702370104134, Int.ofNat 893829242672, Int.negSucc 1106595385757,
    Int.ofNat 494277238214, Int.ofNat 249151499796, Int.negSucc 648889789240, Int.ofNat 255233506405, Int.ofNat 304464512521, Int.negSucc 255012625146, Int.negSucc 102993433343, Int.ofNat 131739039961,
    Int.negSucc 2055497913, Int.ofNat 18287926480, Int.ofNat 18898006993, Int.negSucc 65067695481, Int.negSucc 18221480881, Int.ofNat 28247098667, Int.ofNat 27772375229, Int.negSucc 2341688411,
    Int.negSucc 11865411336, Int.negSucc 5979163678, Int.negSucc 1132279588, Int.ofNat 2567076289, Int.ofNat 934461126, Int.ofNat 482500415, Int.ofNat 34403216, Int.negSucc 17862652,
    Int.negSucc 10870845, Int.negSucc 3497439, Int.negSucc 515422, Int.negSucc 68127, Int.negSucc 3449, Int.negSucc 104, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4062539820788, Int.negSucc 8120049461087, Int.ofNat 7999751227063, Int.negSucc 7811383690237, Int.ofNat 7368405809090, Int.negSucc 6705712896773, Int.ofNat 5569519455420, Int.negSucc 4076886328075,
    Int.ofNat 2004696429367, Int.ofNat 289818744800, Int.negSucc 2827724677648, Int.ofNat 4922017928046, Int.negSucc 6361675531684, Int.ofNat 6454307532478, Int.negSucc 5172348574142, Int.ofNat 2628646379422,
    Int.ofNat 530705732113, Int.negSucc 3154060752086, Int.ofNat 4590502440477, Int.negSucc 4047852803715, Int.ofNat 2187326507259, Int.ofNat 365251357576, Int.negSucc 2406793357329, Int.ofNat 2959103124021,
    Int.negSucc 2104594755053, Int.negSucc 14965920824, Int.ofNat 1743081070790, Int.negSucc 2012291450406, Int.ofNat 910874421506, Int.ofNat 774650365962, Int.negSucc 1333932945670, Int.ofNat 666421725032,
    Int.ofNat 131823806403, Int.negSucc 625519206187, Int.ofNat 538315390669, Int.ofNat 120684754787, Int.negSucc 465258138249, Int.ofNat 94862242933, Int.ofNat 213943996495, Int.negSucc 142346955567,
    Int.ofNat 5571542183, Int.ofNat 96347889755, Int.negSucc 55218477058, Int.negSucc 56279089883, Int.ofNat 9967475041, Int.ofNat 40843843346, Int.ofNat 11266655396, Int.negSucc 10523935216,
    Int.negSucc 11119902632, Int.negSucc 3824806731, Int.ofNat 2726601045, Int.ofNat 1376643581, Int.ofNat 907322330, Int.ofNat 106636038, Int.negSucc 17899235, Int.negSucc 18766217,
    Int.negSucc 6684016, Int.negSucc 1043897, Int.negSucc 142791, Int.negSucc 7392, Int.negSucc 226, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 340520551773, Int.ofNat 540008660914, Int.negSucc 249683514620, Int.negSucc 312362493914, Int.ofNat 1026218769569, Int.negSucc 1946793561649, Int.ofNat 2963605421494, Int.negSucc 3981097217767,
    Int.ofNat 4895661275376, Int.negSucc 5407262845262, Int.ofNat 5489180641395, Int.negSucc 4730433496785, Int.ofNat 3392964141555, Int.negSucc 1251382441200, Int.negSucc 948662408025, Int.ofNat 3039149676491,
    Int.negSucc 4130953482264, Int.ofNat 4035682170352, Int.negSucc 2703041917519, Int.ofNat 486607328379, Int.ofNat 1530792181260, Int.negSucc 2895076762227, Int.ofNat 2723689276706, Int.negSucc 1371647553635,
    Int.negSucc 513856170124, Int.ofNat 2001424309807, Int.negSucc 1931048210352, Int.ofNat 702370104134, Int.ofNat 774650365962, Int.negSucc 1465030112450, Int.ofNat 792815844470, Int.ofNat 217313938696,
    Int.negSucc 636171076602, Int.ofNat 594053450082, Int.negSucc 34368880202, Int.negSucc 547625316730, Int.ofNat 284380336634, Int.ofNat 258978179526, Int.negSucc 277779158554, Int.negSucc 17861696467,
    Int.ofNat 165030893812, Int.negSucc 23227208611, Int.negSucc 82853312765, Int.negSucc 22621028998, Int.ofNat 43584022082, Int.ofNat 29055477554, Int.negSucc 3494968243, Int.negSucc 15678361279,
    Int.negSucc 7957586387, Int.ofNat 1933124137, Int.ofNat 1780532587, Int.ofNat 1568256603, Int.ofNat 250610911, Int.negSucc 6295883, Int.negSucc 30620175, Int.negSucc 12153086,
    Int.negSucc 2009685, Int.negSucc 284205, Int.negSucc 15040, Int.negSucc 469, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2138401552919, Int.ofNat 4389320617771, Int.negSucc 4359630517956, Int.ofNat 4522338390270, Int.negSucc 4481219431988, Int.ofNat 4531129684391, Int.negSucc 4262948215814, Int.ofNat 3927345066576,
    Int.negSucc 3165153970303, Int.ofNat 2202270035307, Int.negSucc 864919567063, Int.negSucc 604371026076, Int.ofNat 2046031185978, Int.negSucc 3230859385818, Int.ofNat 3715182241076, Int.negSucc 3523783030773,
    Int.ofNat 2336920877237, Int.negSucc 718211612227, Int.negSucc 1127451471591, Int.ofNat 2414315031265, Int.negSucc 2716115424120, Int.ofNat 2012585441764, Int.negSucc 398636673277, Int.negSucc 1123019395897,
    Int.ofNat 1971200413272, Int.negSucc 1658908687487, Int.ofNat 294135995232, Int.ofNat 893829242672, Int.negSucc 1333932945670, Int.ofNat 792815844470, Int.ofNat 292332970438, Int.negSucc 670372491455,
    Int.ofNat 473243988597, Int.negSucc 96662730563, Int.negSucc 435469439847, Int.ofNat 384791248737, Int.ofNat 184505789289, Int.negSucc 345749253295, Int.ofNat 2671459553, Int.ofNat 186922057731,
    Int.ofNat 1681545878, Int.negSucc 78984841726, Int.negSucc 54799924468, Int.ofNat 28992601060, Int.ofNat 44026990723, Int.ofNat 10504049581, Int.negSucc 16935112564, Int.negSucc 13277465560,
    Int.negSucc 479630192, Int.ofNat 1938569803, Int.ofNat 2514977875, Int.ofNat 506688118, Int.ofNat 29206520, Int.negSucc 47245122, Int.negSucc 21044770, Int.negSucc 3680686,
    Int.negSucc 537631, Int.negSucc 29078, Int.negSucc 923, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 975777307151, Int.negSucc 1944813702592, Int.ofNat 1745583072867, Int.negSucc 1528251634236, Int.ofNat 1092153475474, Int.negSucc 637166264605, Int.negSucc 55317667578, Int.ofNat 723735262996,
    Int.negSucc 1573370091884, Int.ofNat 2260185165536, Int.negSucc 2930742542756, Int.ofNat 3208523102419, Int.negSucc 3173256757797, Int.ofNat 2600504609026, Int.negSucc 1576355932929, Int.ofNat 282626948813,
    Int.ofNat 1129492927509, Int.negSucc 2077916092286, Int.ofNat 2517835821634, Int.negSucc 2021809438772, Int.ofNat 928197797009, Int.ofNat 415607167549, Int.negSucc 1552135501922, Int.ofNat 1719444298386,
    Int.negSucc 1183717784613, Int.negSucc 11052991841, Int.ofNat 1014418632140, Int.negSucc 1106595385757, Int.ofNat 666421725032, Int.ofNat 217313938696, Int.negSucc 670372491455, Int.ofNat 392389117559,
    Int.negSucc 98318175765, Int.negSucc 232049666685, Int.ofNat 390443454475, Int.negSucc 16217977469, Int.negSucc 324403415059, Int.ofNat 111544939199, Int.ofNat 142750823835, Int.negSucc 18623168524,
    Int.negSucc 34399280780, Int.negSucc 64555113743, Int.negSucc 5726567917, Int.ofNat 46327981600, Int.ofNat 30978191528, Int.negSucc 11585924637, Int.negSucc 19004652031, Int.negSucc 5174861893,
    Int.ofNat 1552435715, Int.ofNat 3766557648, Int.ofNat 921403575, Int.ofNat 106038159, Int.negSucc 68965958, Int.negSucc 34740010, Int.negSucc 6417711, Int.negSucc 967374,
    Int.negSucc 53466, Int.negSucc 1727, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 984872564062, Int.negSucc 1995797166710, Int.ofNat 2097081541557, Int.negSucc 2229767449452, Int.ofNat 2424692182657, Int.negSucc 2583191402536, Int.ofNat 2768376343459, Int.negSucc 2795458526778,
    Int.ofNat 2788589402041, Int.negSucc 2473123962142, Int.ofNat 2074928037271, Int.negSucc 1287820177556, Int.ofNat 475316744713, Int.ofNat 577134888867, Int.negSucc 1417261149394, Int.ofNat 2068304614133,
    Int.negSucc 2236631264892, Int.ofNat 1813472488825, Int.negSucc 1030823346095, Int.negSucc 179304903649, Int.ofNat 1061880315678, Int.negSucc 1648858951897, Int.ofNat 1438588374720, Int.negSucc 626456385610,
    Int.negSucc 264025253271, Int.ofNat 1066780469286, Int.negSucc 1012087628282, Int.ofNat 494277238214, Int.ofNat 131823806403, Int.negSucc 636171076602, Int.ofNat 473243988597, Int.negSucc 98318175765,
    Int.negSucc 131681083640, Int.ofNat 362476982693, Int.negSucc 238681723209, Int.negSucc 248358835707, Int.ofNat 294523856421, Int.ofNat 45650244156, Int.negSucc 103518312537, Int.ofNat 46110436113,
    Int.negSucc 33915711665, Int.negSucc 57305473464, Int.ofNat 27042360190, Int.ofNat 55454171823, Int.ofNat 3224011328, Int.negSucc 23928575981, Int.negSucc 12614613759, Int.ofNat 281464655,
    Int.ofNat 5295036594, Int.ofNat 1539345389, Int.ofNat 245455792, Int.negSucc 95301206, Int.negSucc 54718926, Int.negSucc 10660298, Int.negSucc 1656775, Int.negSucc 93566,
    Int.negSucc 3077, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1036106892511, Int.ofNat 2129951527239, Int.negSucc 1997941451002, Int.ofNat 1966261870824, Int.negSucc 1735238149191, Int.ofNat 1562412364528, Int.negSucc 1187408996871, Int.ofNat 816137816516,
    Int.negSucc 284031833340, Int.negSucc 277277464755, Int.ofNat 862229567919, Int.negSucc 1444891566841, Int.ofNat 1799956752665, Int.negSucc 2058148668779, Int.ofNat 1832032010535, Int.negSucc 1465362630915,
    Int.ofNat 619828676892, Int.ofNat 191839990155, Int.negSucc 1024879542764, Int.ofNat 1502744096846, Int.negSucc 1423088680186, Int.ofNat 989638495613, Int.negSucc 65004496414, Int.negSucc 649409444907,
    Int.ofNat 1073931355249, Int.negSucc 968572831855, Int.ofNat 309799270821, Int.ofNat 249151499796, Int.negSucc 625519206187, Int.ofNat 594053450082, Int.negSucc 96662730563, Int.negSucc 232049666685,
    Int.ofNat 362476982693, Int.negSucc 335807862631, Int.negSucc 184460845196, Int.ofNat 471284266764, Int.negSucc 63062010735, Int.negSucc 232707747467, Int.ofNat 143138353903, Int.ofNat 38486657831,
    Int.negSucc 117132008442, Int.negSucc 16978082050, Int.ofNat 80185542778, Int.ofNat 28602698726, Int.negSucc 26754715966, Int.negSucc 22848946921, Int.negSucc 2162884631, Int.ofNat 7018942602,
    Int.ofNat 2391022871, Int.ofNat 468872226, Int.negSucc 124770244, Int.negSucc 82306762, Int.negSucc 16879245, Int.negSucc 2702485, Int.negSucc 155944, Int.negSucc 5222,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 248511300425, Int.ofNat 455189855951, Int.negSucc 603797789297, Int.ofNat 659968870469, Int.negSucc 907066244285, Int.ofNat 1032481002776, Int.negSucc 1336133670608, Int.ofNat 1463319529867,
    Int.negSucc 1721748633203, Int.ofNat 1729834509142, Int.negSucc 1778198499611, Int.ofNat 1525361376683, Int.negSucc 1211140285615, Int.ofNat 658556697305, Int.negSucc 19979774430, Int.negSucc 598542719881,
    Int.ofNat 1181349141066, Int.negSucc 1379196408156, Int.ofNat 1372500849503, Int.negSucc 870931300224, Int.ofNat 215256073644, Int.ofNat 485273336887, Int.negSucc 1019983536060, Int.ofNat 1007668966777,
    Int.negSucc 702874910325, Int.ofNat 58126117841, Int.ofNat 533485561891, Int.negSucc 648889789240, Int.ofNat 538315390669, Int.negSucc 34368880202, Int.negSucc 435469439847, Int.ofNat 390443454475,
    Int.negSucc 238681723209, Int.negSucc 184460845196, Int.ofNat 544672402380, Int.negSucc 133897077501, Int.negSucc 350802156624, Int.ofNat 229558677484, Int.ofNat 131992618380, Int.negSucc 174118332025,
    Int.negSucc 79674122068, Int.ofNat 101511092152, Int.ofNat 62855830801, Int.negSucc 26616259305, Int.negSucc 35364722907, Int.negSucc 5894566335, Int.ofNat 8812350464, Int.ofNat 3478889071,
    Int.ofNat 791863211, Int.negSucc 154964260, Int.negSucc 118322340, Int.negSucc 25489383, Int.negSucc 4200828, Int.negSucc 247676, Int.negSucc 8448, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 745556416541, Int.negSucc 1500404879925, Int.ofNat 1483301795803, Int.negSucc 1470780619032, Int.ofNat 1431114975411, Int.negSucc 1355246134473, Int.ofNat 1254009323312, Int.negSucc 1056849144657,
    Int.ofNat 848656828578, Int.negSucc 490532515629, Int.ofNat 167020917559, Int.ofNat 307833821873, Int.negSucc 655989838904, Int.ofNat 1057194206626, Int.negSucc 1220923716918, Int.ofNat 1257649577545,
    Int.negSucc 1039060410692, Int.ofNat 574143407029, Int.negSucc 64823227782, Int.negSucc 568114975743, Int.ofNat 882459202904, Int.negSucc 1010273253432, Int.ofNat 742334204324, Int.negSucc 180640172082,
    Int.negSucc 271254347409, Int.ofNat 712877410360, Int.negSucc 614759992285, Int.ofNat 255233506405, Int.ofNat 120684754787, Int.negSucc 547625316730, Int.ofNat 384791248737, Int.negSucc 16217977469,
    Int.negSucc 248358835707, Int.ofNat 471284266764, Int.negSucc 133897077501, Int.negSucc 398605304840, Int.ofNat 280201757862, Int.ofNat 210941505239, Int.negSucc 218046338815, Int.negSucc 146043321021,
    Int.ofNat 117153002109, Int.ofNat 101217488622, Int.negSucc 23536598878, Int.negSucc 49060064671, Int.negSucc 10742498671, Int.ofNat 10529286293, Int.ofNat 4765321539, Int.ofNat 1216887993,
    Int.negSucc 182956572, Int.negSucc 162685095, Int.negSucc 36727328, Int.negSucc 6225754, Int.negSucc 375053, Int.negSucc 13034, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74363828624, Int.ofNat 181803551196, Int.negSucc 85373223678, Int.ofNat 51122632559, Int.ofNat 103860495610, Int.negSucc 207258561914, Int.ofNat 404515436649, Int.negSucc 563442943805,
    Int.ofNat 755886618792, Int.negSucc 920971811487, Int.ofNat 1016083681651, Int.negSucc 1093309212065, Int.ofNat 974494169912, Int.negSucc 862419128115, Int.ofNat 481158652867, Int.negSucc 174195005352,
    Int.negSucc 313820606937, Int.ofNat 626586027245, Int.negSucc 848557116998, Int.ofNat 874062651040, Int.negSucc 558520912311, Int.ofNat 251731672587, Int.ofNat 299887275179, Int.negSucc 534748394557,
    Int.ofNat 600171564069, Int.negSucc 422781784984, Int.negSucc 82573539586, Int.ofNat 304464512521, Int.negSucc 465258138249, Int.ofNat 284380336634, Int.ofNat 184505789289, Int.negSucc 324403415059,
    Int.ofNat 294523856421, Int.negSucc 63062010735, Int.negSucc 350802156624, Int.ofNat 280201757862, Int.ofNat 241812797619, Int.negSucc 241757089643, Int.negSucc 196809195281, Int.ofNat 126701589317,
    Int.ofNat 136679086369, Int.negSucc 18589786739, Int.negSucc 62375463609, Int.negSucc 16202456811, Int.ofNat 12035897177, Int.ofNat 6167071606, Int.ofNat 1726830019, Int.negSucc 205998884,
    Int.negSucc 214075499, Int.negSucc 50514800, Int.negSucc 8800801, Int.negSucc 541743, Int.negSucc 19189, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 427600283877, Int.ofNat 780354728597, Int.negSucc 868954739663, Int.ofNat 800024012433, Int.negSucc 894315774851, Int.ofNat 809469441011, Int.negSucc 883096968033, Int.ofNat 750202649219,
    Int.negSucc 760223075994, Int.ofNat 550255735804, Int.negSucc 453393724519, Int.ofNat 171722692547, Int.ofNat 36680412942, Int.negSucc 308965686730, Int.ofNat 548795455900, Int.negSucc 650300645985,
    Int.ofNat 762696912653, Int.negSucc 558239790747, Int.ofNat 430130019808, Int.negSucc 18572693178, Int.negSucc 237736558311, Int.ofNat 461283639409, Int.negSucc 544633178276, Int.ofNat 289370019223,
    Int.negSucc 103304433051, Int.negSucc 270275538903, Int.ofNat 392196419645, Int.negSucc 255012625146, Int.ofNat 94862242933, Int.ofNat 258978179526, Int.negSucc 345749253295, Int.ofNat 111544939199,
    Int.ofNat 45650244156, Int.negSucc 232707747467, Int.ofNat 229558677484, Int.ofNat 210941505239, Int.negSucc 241757089643, Int.negSucc 215825839204, Int.ofNat 131019778094, Int.ofNat 161792015887,
    Int.negSucc 13609236341, Int.negSucc 73562116237, Int.negSucc 21490316083, Int.ofNat 13237818778, Int.ofNat 7559842761, Int.ofNat 2282032566, Int.negSucc 222298844, Int.negSucc 269763041,
    Int.negSucc 66343509, Int.negSucc 11871031, Int.negSucc 746727, Int.negSucc 26969, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 153191274559, Int.negSucc 327100809401, Int.ofNat 278508527278, Int.negSucc 261663468094, Int.ofNat 191230709963, Int.negSucc 124239391458, Int.ofNat 39036887264, Int.ofNat 86033342685,
    Int.negSucc 168867855749, Int.ofNat 340437744578, Int.negSucc 384488578402, Int.ofNat 555121977579, Int.negSucc 507628332860, Int.ofNat 595139071071, Int.negSucc 420940882307, Int.ofNat 353428587970,
    Int.negSucc 100929879199, Int.negSucc 97236033653, Int.ofNat 260758583559, Int.negSucc 426519632665, Int.ofNat 329213302975, Int.negSucc 288990943541, Int.ofNat 10759823049, Int.ofNat 175215239066,
    Int.negSucc 262615338044, Int.ofNat 310559477005, Int.negSucc 60853239239, Int.negSucc 102993433343, Int.ofNat 213943996495, Int.negSucc 277779158554, Int.ofNat 2671459553, Int.ofNat 142750823835,
    Int.negSucc 103518312537, Int.ofNat 143138353903, Int.ofNat 131992618380, Int.negSucc 218046338815, Int.negSucc 196809195281, Int.ofNat 131019778094, Int.ofNat 170871347834, Int.negSucc 10510552583,
    Int.negSucc 81023485845, Int.negSucc 25701980652, Int.ofNat 14091145809, Int.ofNat 8794191496, Int.ofNat 2823076954, Int.negSucc 231578158, Int.negSucc 325701230, Int.negSucc 83225535,
    Int.negSucc 15283741, Int.negSucc 982535, Int.negSucc 36195, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 179911347254, Int.negSucc 278858101358, Int.ofNat 374354745177, Int.negSucc 305495006885, Int.ofNat 411212953185, Int.negSucc 347203611506, Int.ofNat 448630348211, Int.negSucc 378423098570,
    Int.ofNat 448197832996, Int.negSucc 360142870949, Int.ofNat 362406360885, Int.negSucc 253669186488, Int.ofNat 163401209000, Int.negSucc 55571600500, Int.negSucc 107275855372, Int.ofNat 160393895223,
    Int.negSucc 307631563703, Int.ofNat 250240302477, Int.negSucc 265024244772, Int.ofNat 118336745653, Int.ofNat 23567951023, Int.negSucc 114965514742, Int.ofNat 257177500773, Int.negSucc 162293290409,
    Int.ofNat 110990610353, Int.ofNat 36402851280, Int.negSucc 212227064711, Int.ofNat 131739039961, Int.negSucc 142346955567, Int.negSucc 17861696467, Int.ofNat 186922057731, Int.negSucc 18623168524,
    Int.ofNat 46110436113, Int.ofNat 38486657831, Int.negSucc 174118332025, Int.negSucc 146043321021, Int.ofNat 126701589317, Int.ofNat 161792015887, Int.negSucc 10510552583, Int.negSucc 83643975903,
    Int.negSucc 28041093007, Int.ofNat 14592908223, Int.ofNat 9720506337, Int.ofNat 3279990487, Int.negSucc 235140122, Int.negSucc 376935678, Int.negSucc 99746677, Int.negSucc 18787199,
    Int.negSucc 1234468, Int.negSucc 46404, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 124160009360, Int.ofNat 239649166693, Int.negSucc 240911130492, Int.ofNat 217493236006, Int.negSucc 215428185090, Int.ofNat 167616289744, Int.negSucc 163889778655, Int.ofNat 83623615061,
    Int.negSucc 79751746098, Int.negSucc 31325301238, Int.ofNat 30758790996, Int.negSucc 150441742740, Int.ofNat 136188821601, Int.negSucc 216892122045, Int.ofNat 180677284350, Int.negSucc 167496253690,
    Int.ofNat 118070738482, Int.ofNat 510168599, Int.negSucc 25032456225, Int.ofNat 165853821863, Int.negSucc 125726104795, Int.ofNat 144855363137, Int.negSucc 73139415634, Int.negSucc 72666879473,
    Int.ofNat 60265892202, Int.negSucc 193660096094, Int.ofNat 82151043783, Int.negSucc 2055497913, Int.ofNat 5571542183, Int.ofNat 165030893812, Int.ofNat 1681545878, Int.negSucc 34399280780,
    Int.negSucc 33915711665, Int.negSucc 117132008442, Int.negSucc 79674122068, Int.ofNat 117153002109, Int.ofNat 136679086369, Int.negSucc 13609236341, Int.negSucc 81023485845, Int.negSucc 28041093007,
    Int.ofNat 14757476178, Int.ofNat 10217589455, Int.ofNat 3586293626, Int.negSucc 235348315, Int.negSucc 418289420, Int.negSucc 114237172, Int.negSucc 22053607, Int.negSucc 1481361,
    Int.negSucc 56845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30918033881, Int.ofNat 17497427784, Int.negSucc 68763868564, Int.ofNat 34277598477, Int.negSucc 87556509433, Int.ofNat 65103639978, Int.negSucc 111320816343, Int.ofNat 102365658895,
    Int.negSucc 126546748502, Int.ofNat 131015071695, Int.negSucc 114059405123, Int.ofNat 129712742981, Int.negSucc 58100055349, Int.ofNat 81315977191, Int.ofNat 33855197071, Int.negSucc 6556893758,
    Int.ofNat 112384492020, Int.negSucc 86473096837, Int.ofNat 102406095815, Int.negSucc 93649882914, Int.negSucc 18428966428, Int.negSucc 14800392529, Int.negSucc 138317485791, Int.ofNat 69715940609,
    Int.negSucc 90664750681, Int.ofNat 71419093810, Int.ofNat 82549240182, Int.ofNat 18287926480, Int.ofNat 96347889755, Int.negSucc 23227208611, Int.negSucc 78984841726, Int.negSucc 64555113743,
    Int.negSucc 57305473464, Int.negSucc 16978082050, Int.ofNat 101511092152, Int.ofNat 101217488622, Int.negSucc 18589786739, Int.negSucc 73562116237, Int.negSucc 25701980652, Int.ofNat 14592908223,
    Int.ofNat 10217589455, Int.ofNat 3694193538, Int.negSucc 234672492, Int.negSucc 445203044, Int.negSucc 125039083, Int.negSucc 24726066, Int.negSucc 1698146, Int.negSucc 66550,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51669754889, Int.negSucc 44390666133, Int.ofNat 103082368714, Int.negSucc 39339522535, Int.ofNat 100538740297, Int.negSucc 27251026920, Int.ofNat 90734017277, Int.negSucc 5556844727,
    Int.ofNat 67076494500, Int.ofNat 25561485265, Int.ofNat 25419243268, Int.ofNat 58134015508, Int.negSucc 29166794846, Int.ofNat 73120597127, Int.negSucc 76664694859, Int.ofNat 47150485836,
    Int.negSucc 86714531908, Int.negSucc 23555375190, Int.negSucc 41379580067, Int.negSucc 94895522977, Int.ofNat 35915350492, Int.negSucc 89212698475, Int.ofNat 84368296125, Int.ofNat 12279300505,
    Int.ofNat 63175445586, Int.ofNat 90410848923, Int.negSucc 1632720082, Int.ofNat 18898006993, Int.negSucc 55218477058, Int.negSucc 82853312765, Int.negSucc 54799924468, Int.negSucc 5726567917,
    Int.ofNat 27042360190, Int.ofNat 80185542778, Int.ofNat 62855830801, Int.negSucc 23536598878, Int.negSucc 62375463609, Int.negSucc 21490316083, Int.ofNat 14091145809, Int.ofNat 9720506337,
    Int.ofNat 3586293626, Int.negSucc 234672492, Int.negSucc 454545894, Int.negSucc 130814134, Int.negSucc 26481327, Int.negSucc 1859874, Int.negSucc 74473, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18210351608, Int.ofNat 6697503071, Int.ofNat 37310146981, Int.negSucc 1333199361, Int.ofNat 39372694527, Int.negSucc 17256033383, Int.ofNat 40538459010, Int.negSucc 39579477766,
    Int.ofNat 36824483959, Int.negSucc 63385434054, Int.ofNat 22745221898, Int.negSucc 78706675277, Int.negSucc 5647019682, Int.negSucc 72138776695, Int.negSucc 44055136803, Int.negSucc 34696437495,
    Int.negSucc 73218393173, Int.ofNat 25530901828, Int.negSucc 64054249023, Int.ofNat 77212595166, Int.negSucc 6495034973, Int.ofNat 82105498736, Int.ofNat 55439966808, Int.ofNat 31015952667,
    Int.ofNat 46065459049, Int.negSucc 37458624514, Int.negSucc 32971504472, Int.negSucc 65067695481, Int.negSucc 56279089883, Int.negSucc 22621028998, Int.ofNat 28992601060, Int.ofNat 46327981600,
    Int.ofNat 55454171823, Int.ofNat 28602698726, Int.negSucc 26616259305, Int.negSucc 49060064671, Int.negSucc 16202456811, Int.ofNat 13237818778, Int.ofNat 8794191496, Int.ofNat 3279990487,
    Int.negSucc 235348315, Int.negSucc 445203044, Int.negSucc 130814134, Int.negSucc 27093467, Int.negSucc 1946380, Int.negSucc 79669, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34458408452, Int.negSucc 6144584236, Int.negSucc 69577733586, Int.negSucc 9776341041, Int.negSucc 70631725442, Int.negSucc 17225452369, Int.negSucc 69250667465, Int.negSucc 28371262897,
    Int.negSucc 60880520548, Int.negSucc 41706100133, Int.negSucc 40462093990, Int.negSucc 52853837946, Int.negSucc 5631824925, Int.negSucc 53921636424, Int.ofNat 38336775539, Int.negSucc 36450849090,
    Int.ofNat 75146442524, Int.negSucc 375481163, Int.ofNat 82082242906, Int.ofNat 35370066712, Int.ofNat 46435093168, Int.ofNat 37606590888, Int.negSucc 15488543916, Int.negSucc 5246953130,
    Int.negSucc 59508171864, Int.negSucc 45532728335, Int.negSucc 47293875913, Int.negSucc 18221480881, Int.ofNat 9967475041, Int.ofNat 43584022082, Int.ofNat 44026990723, Int.ofNat 30978191528,
    Int.ofNat 3224011328, Int.negSucc 26754715966, Int.negSucc 35364722907, Int.negSucc 10742498671, Int.ofNat 12035897177, Int.ofNat 7559842761, Int.ofNat 2823076954, Int.negSucc 235140122,
    Int.negSucc 418289420, Int.negSucc 125039083, Int.negSucc 26481327, Int.negSucc 1946380, Int.negSucc 81480, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21232089426, Int.negSucc 22382830909, Int.negSucc 42588502728, Int.negSucc 16791746589, Int.negSucc 42567530077, Int.negSucc 5102723185, Int.negSucc 41197484866, Int.ofNat 13032874285,
    Int.negSucc 36517120836, Int.ofNat 36437984672, Int.negSucc 26304824478, Int.ofNat 60614400980, Int.negSucc 9562280771, Int.ofNat 76678024880, Int.ofNat 10853051961, Int.ofNat 73278585661,
    Int.ofNat 25988868625, Int.ofNat 43482385168, Int.ofNat 23323756896, Int.negSucc 5338698964, Int.negSucc 1574681787, Int.negSucc 47639264679, Int.negSucc 30267121228, Int.negSucc 53195509494,
    Int.negSucc 27791795493, Int.negSucc 15961463640, Int.ofNat 13247529679, Int.ofNat 28247098667, Int.ofNat 40843843346, Int.ofNat 29055477554, Int.ofNat 10504049581, Int.negSucc 11585924637,
    Int.negSucc 23928575981, Int.negSucc 22848946921, Int.negSucc 5894566335, Int.ofNat 10529286293, Int.ofNat 6167071606, Int.ofNat 2282032566, Int.negSucc 231578158, Int.negSucc 376935678,
    Int.negSucc 114237172, Int.negSucc 24726066, Int.negSucc 1859874, Int.negSucc 79669, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27250888020, Int.negSucc 11739158596, Int.ofNat 56221663630, Int.negSucc 9461751286, Int.ofNat 60869787846, Int.negSucc 4895045463, Int.ofNat 66766313566, Int.ofNat 1716791576,
    Int.ofNat 70773225378, Int.ofNat 9355381659, Int.ofNat 68331779397, Int.ofNat 15638386309, Int.ofNat 54606764696, Int.ofNat 16746823036, Int.ofNat 27410006622, Int.ofNat 8956600901,
    Int.negSucc 8655371360, Int.negSucc 7430188683, Int.negSucc 39970467427, Int.negSucc 23599919644, Int.negSucc 48741179689, Int.negSucc 23877207913, Int.negSucc 26853590129, Int.negSucc 403924517,
    Int.ofNat 10305664110, Int.ofNat 28338056975, Int.ofNat 29220943464, Int.ofNat 27772375229, Int.ofNat 11266655396, Int.negSucc 3494968243, Int.negSucc 16935112564, Int.negSucc 19004652031,
    Int.negSucc 12614613759, Int.negSucc 2162884631, Int.ofNat 8812350464, Int.ofNat 4765321539, Int.ofNat 1726830019, Int.negSucc 222298844, Int.negSucc 325701230, Int.negSucc 99746677,
    Int.negSucc 22053607, Int.negSucc 1698146, Int.negSucc 74473, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4833704173, Int.ofNat 56731998235, Int.ofNat 9791865401, Int.ofNat 54479491389, Int.ofNat 9949586887, Int.ofNat 49145313437, Int.ofNat 9493265769, Int.ofNat 39364009051,
    Int.ofNat 7404772142, Int.ofNat 23959482992, Int.ofNat 2596996911, Int.ofNat 3218884956, Int.negSucc 5313273318, Int.negSucc 19556657535, Int.negSucc 14743392196, Int.negSucc 37321906819,
    Int.negSucc 21123151429, Int.negSucc 41252580658, Int.negSucc 17998888893, Int.negSucc 26573054968, Int.negSucc 2212444806, Int.ofNat 304979120, Int.ofNat 18813380417, Int.ofNat 21122998986,
    Int.ofNat 27297002367, Int.ofNat 18842650370, Int.ofNat 12246708130, Int.negSucc 2341688411, Int.negSucc 10523935216, Int.negSucc 15678361279, Int.negSucc 13277465560, Int.negSucc 5174861893,
    Int.ofNat 281464655, Int.ofNat 7018942602, Int.ofNat 3478889071, Int.ofNat 1216887993, Int.negSucc 205998884, Int.negSucc 269763041, Int.negSucc 83225535, Int.negSucc 18787199,
    Int.negSucc 1481361, Int.negSucc 66550, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 2507941703, Int.negSucc 5889676995, Int.ofNat 3287752746, Int.negSucc 6990781339, Int.negSucc 1806803091, Int.negSucc 9184463976, Int.negSucc 9853904125, Int.negSucc 12305951350,
    Int.negSucc 19728365214, Int.negSucc 15751888988, Int.negSucc 29149031374, Int.negSucc 18160041039, Int.negSucc 34597443396, Int.negSucc 17346683674, Int.negSucc 32230473114, Int.negSucc 11033311362,
    Int.negSucc 20201725763, Int.ofNat 1207478328, Int.negSucc 1640594791, Int.ofNat 15450757832, Int.ofNat 14422200418, Int.ofNat 23180591397, Int.ofNat 17621270493, Int.ofNat 16932172511,
    Int.ofNat 5839981404, Int.ofNat 43503808, Int.negSucc 9073822794, Int.negSucc 11865411336, Int.negSucc 11119902632, Int.negSucc 7957586387, Int.negSucc 479630192, Int.ofNat 1552435715,
    Int.ofNat 5295036594, Int.ofNat 2391022871, Int.ofNat 791863211, Int.negSucc 182956572, Int.negSucc 214075499, Int.negSucc 66343509, Int.negSucc 15283741, Int.negSucc 1234468,
    Int.negSucc 56845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8337758786, Int.negSucc 26218273486, Int.negSucc 16634638840, Int.negSucc 27033402020, Int.negSucc 16374604763, Int.negSucc 28106856486, Int.negSucc 15478633221, Int.negSucc 28346581274,
    Int.negSucc 13270853683, Int.negSucc 26284069862, Int.negSucc 8962132933, Int.negSucc 20556003868, Int.negSucc 2059843858, Int.negSucc 10817074955, Int.ofNat 6902455727, Int.ofNat 1170084703,
    Int.ofNat 15599217645, Int.ofNat 11155318556, Int.ofNat 19983189783, Int.ofNat 14006638193, Int.ofNat 16339155749, Int.ofNat 7617139292, Int.ofNat 5180466483, Int.negSucc 3464039112,
    Int.negSucc 6480335036, Int.negSucc 9791853692, Int.negSucc 9738981368, Int.negSucc 5979163678, Int.negSucc 3824806731, Int.ofNat 1933124137, Int.ofNat 1938569803, Int.ofNat 3766557648,
    Int.ofNat 1539345389, Int.ofNat 468872226, Int.negSucc 154964260, Int.negSucc 162685095, Int.negSucc 50514800, Int.negSucc 11871031, Int.negSucc 982535, Int.negSucc 46404,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8612279728, Int.negSucc 3886619039, Int.negSucc 16682896336, Int.negSucc 2743558090, Int.negSucc 14956620301, Int.negSucc 403942862, Int.negSucc 11811656559, Int.ofNat 3148505412,
    Int.negSucc 7095482818, Int.ofNat 7706701765, Int.negSucc 1081508002, Int.ofNat 12586519384, Int.ofNat 5169849664, Int.ofNat 16434291690, Int.ofNat 9724585692, Int.ofNat 17376110900,
    Int.ofNat 10378052910, Int.ofNat 13843633316, Int.ofNat 6121330886, Int.ofNat 6052985848, Int.negSucc 1232071890, Int.negSucc 2856350222, Int.negSucc 7059535952, Int.negSucc 7910404640,
    Int.negSucc 7079306696, Int.negSucc 6343443000, Int.negSucc 1888368537, Int.negSucc 1132279588, Int.ofNat 2726601045, Int.ofNat 1780532587, Int.ofNat 2514977875, Int.ofNat 921403575,
    Int.ofNat 245455792, Int.negSucc 124770244, Int.negSucc 118322340, Int.negSucc 36727328, Int.negSucc 8800801, Int.negSucc 746727, Int.negSucc 36195, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5802419052, Int.ofNat 864882556, Int.ofNat 11941884879, Int.ofNat 1737865228, Int.ofNat 12870585594, Int.ofNat 3342780932, Int.ofNat 14125102404, Int.ofNat 5340374020,
    Int.ofNat 15217873518, Int.ofNat 7126901336, Int.ofNat 15436955160, Int.ofNat 7859258253, Int.ofNat 13972540751, Int.ofNat 6701140537, Int.ofNat 10266095763, Int.ofNat 3348308765,
    Int.ofNat 4560225197, Int.negSucc 1364452101, Int.negSucc 1657497627, Int.negSucc 5344421745, Int.negSucc 5934184429, Int.negSucc 6257775141, Int.negSucc 6306020829, Int.negSucc 3507018990,
    Int.negSucc 3215831620, Int.ofNat 590022625, Int.ofNat 282486732, Int.ofNat 2567076289, Int.ofNat 1376643581, Int.ofNat 1568256603, Int.ofNat 506688118, Int.ofNat 106038159,
    Int.negSucc 95301206, Int.negSucc 82306762, Int.negSucc 25489383, Int.negSucc 6225754, Int.negSucc 541743, Int.negSucc 26969, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2789559861, Int.ofNat 13302766404, Int.ofNat 5578161809, Int.ofNat 13044354058, Int.ofNat 5506054921, Int.ofNat 12392128607, Int.ofNat 5167884687, Int.ofNat 11110123524,
    Int.ofNat 4293628820, Int.ofNat 8948164408, Int.ofNat 2653512277, Int.ofNat 5796961665, Int.ofNat 247849368, Int.ofNat 1893622892, Int.negSucc 2489301477, Int.negSucc 2023849024,
    Int.negSucc 4643872353, Int.negSucc 4809535158, Int.negSucc 5155249771, Int.negSucc 5426541882, Int.negSucc 3561123050, Int.negSucc 3759381479, Int.negSucc 682783056, Int.negSucc 1058245961,
    Int.ofNat 1626906737, Int.ofNat 793126439, Int.ofNat 1989698265, Int.ofNat 934461126, Int.ofNat 907322330, Int.ofNat 250610911, Int.ofNat 29206520, Int.negSucc 68965958,
    Int.negSucc 54718926, Int.negSucc 16879245, Int.negSucc 4200828, Int.negSucc 375053, Int.negSucc 19189, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2749673050, Int.ofNat 815071032, Int.ofNat 5223163885, Int.ofNat 488012506, Int.ofNat 4391654725, Int.negSucc 174189505, Int.ofNat 3014391680, Int.negSucc 1154098128,
    Int.ofNat 1165139265, Int.negSucc 2349327584, Int.negSucc 949299100, Int.negSucc 3512966403, Int.negSucc 2941927266, Int.negSucc 4247462846, Int.negSucc 4284514211, Int.negSucc 4120870272,
    Int.negSucc 4493254740, Int.negSucc 2928665379, Int.negSucc 3439961496, Int.negSucc 981548615, Int.negSucc 1599567380, Int.ofNat 869542938, Int.ofNat 78481304, Int.ofNat 1714888369,
    Int.ofNat 795475247, Int.ofNat 1344629003, Int.ofNat 565156105, Int.ofNat 482500415, Int.ofNat 106636038, Int.negSucc 6295883, Int.negSucc 47245122, Int.negSucc 34740010,
    Int.negSucc 10660298, Int.negSucc 2702485, Int.negSucc 247676, Int.negSucc 13034, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1510785704, Int.negSucc 1334891029, Int.negSucc 3088889145, Int.negSucc 1645641109, Int.negSucc 3268121730, Int.negSucc 2206859666, Int.negSucc 3487974819, Int.negSucc 2891359049,
    Int.negSucc 3624766320, Int.negSucc 3503528188, Int.negSucc 3513773466, Int.negSucc 3803883136, Int.negSucc 2996176586, Int.negSucc 3580000807, Int.negSucc 2010058162, Int.negSucc 2761398893,
    Int.negSucc 694693645, Int.negSucc 1525738573, Int.ofNat 577927368, Int.negSucc 292810927, Int.ofNat 1344269566, Int.ofNat 475693772, Int.ofNat 1353730937, Int.ofNat 593957472,
    Int.ofNat 809250637, Int.ofNat 304849860, Int.ofNat 232282298, Int.ofNat 34403216, Int.negSucc 17899235, Int.negSucc 30620175, Int.negSucc 21044770, Int.negSucc 6417711,
    Int.negSucc 1656775, Int.negSucc 155944, Int.negSucc 8448, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1576948855, Int.negSucc 2820086803, Int.negSucc 3167088248, Int.negSucc 2738174023, Int.negSucc 3184795804, Int.negSucc 2548602867, Int.negSucc 3146102767, Int.negSucc 2209346848,
    Int.negSucc 2967002419, Int.negSucc 1683370458, Int.negSucc 2571215817, Int.negSucc 972036263, Int.negSucc 1934456787, Int.negSucc 151278625, Int.negSucc 1127049684, Int.ofNat 614441986,
    Int.negSucc 322901163, Int.ofNat 1113777843, Int.ofNat 258821442, Int.ofNat 1196476578, Int.ofNat 475395309, Int.ofNat 893872177, Int.ofNat 368764931, Int.ofNat 436543318,
    Int.ofNat 144983118, Int.ofNat 98377390, Int.ofNat 3459230, Int.negSucc 17862652, Int.negSucc 18766217, Int.negSucc 12153086, Int.negSucc 3680686, Int.negSucc 967374,
    Int.negSucc 93566, Int.negSucc 5222, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r0_e0_M : List (List Int) := bx_LHA_4_r0_e0_p0 ++ bx_LHA_4_r0_e0_p1 ++ bx_LHA_4_r0_e0_p2 ++ bx_LHA_4_r0_e0_p3 ++ bx_LHA_4_r0_e0_p4 ++ bx_LHA_4_r0_e0_p5 ++ bx_LHA_4_r0_e0_p6
private def bx_LHA_4_r0_e0 : List (List Int) × Nat := (bx_LHA_4_r0_e0_M, 3854999760831648)
private def bx_LHA_4_r0 : List (List (List Int) × Nat) := [bx_LHA_4_r0_e0]

private def bx_LHA_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 13043283409009630492, Int.negSucc 26907487116683662120, Int.ofNat 26639266172297396775, Int.negSucc 20746034038698606047, Int.ofNat 9190589368274728908, Int.ofNat 2476302305615188224, Int.negSucc 8323960102915133358, Int.ofNat 7232326030687246211,
    Int.negSucc 2760736082188641354, Int.negSucc 921902653490265857, Int.ofNat 2164037536052404708, Int.negSucc 1704210881508217848, Int.ofNat 854661626720682891, Int.negSucc 298141094251033711, Int.ofNat 73305812682097902, Int.negSucc 12848572929683542,
    Int.ofNat 1746576318240830, Int.negSucc 226588454690299, Int.ofNat 1355232800688, Int.ofNat 62131442407322, Int.negSucc 33404276236900, Int.negSucc 18051084014166, Int.ofNat 20011731113227, Int.ofNat 1078739810696,
    Int.negSucc 8056915865075, Int.ofNat 3408067245358, Int.ofNat 2074987081559, Int.negSucc 3170354918467, Int.ofNat 91170734354, Int.ofNat 1889427612514, Int.negSucc 713050614319, Int.negSucc 708323947297,
    Int.ofNat 753056401187, Int.negSucc 8328916191, Int.negSucc 535703510044, Int.ofNat 266424578096, Int.ofNat 251732464044, Int.negSucc 246906248586, Int.negSucc 69625519460, Int.ofNat 134745554981,
    Int.ofNat 15621733568, Int.negSucc 57278790642, Int.ofNat 12086374846, Int.ofNat 15623132735, Int.negSucc 21319982996, Int.negSucc 6009132365, Int.ofNat 3845061126, Int.ofNat 18647536655,
    Int.ofNat 7720106254, Int.negSucc 15591779438, Int.negSucc 11678501761, Int.ofNat 1615336174, Int.ofNat 8830436682, Int.ofNat 4045333364, Int.ofNat 35224440, Int.negSucc 2031120522,
    Int.negSucc 2499464789, Int.negSucc 530579644, Int.ofNat 18748422, Int.ofNat 301099288, Int.ofNat 322053646, Int.ofNat 129582874, Int.ofNat 85555736, Int.ofNat 21048961,
    Int.ofNat 10660826, Int.ofNat 1873180, Int.ofNat 771437, Int.ofNat 101818, Int.ofNat 35025, Int.ofNat 3542, Int.ofNat 1032, Int.ofNat 80,
    Int.ofNat 20, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26907487116683662120, Int.ofNat 54555032047405149175, Int.negSucc 52037054128414110476, Int.ofNat 38701201073482553422, Int.negSucc 15469238702130513615, Int.negSucc 6760476856892696890, Int.ofNat 17091288509947176095, Int.negSucc 14086727071730165099,
    Int.ofNat 5011579627584938102, Int.ofNat 2123649015525136089, Int.negSucc 4371582738663312629, Int.ofNat 3350227288396086957, Int.negSucc 1650509341901256082, Int.ofNat 565768235186907720, Int.negSucc 136162722634543270, Int.ofNat 23222154602360068,
    Int.negSucc 3077686935775557, Int.ofNat 398352092580168, Int.ofNat 5791893080961, Int.negSucc 125320886224413, Int.ofNat 64882585246658, Int.ofNat 37314074761719, Int.negSucc 39576755123087, Int.negSucc 2771918200310,
    Int.ofNat 16108356395763, Int.negSucc 6551430494148, Int.negSucc 4332940682561, Int.ofNat 6322803917849, Int.negSucc 40863959238, Int.negSucc 3842828525694, Int.ofNat 1448469088169, Int.ofNat 1457952250712,
    Int.negSucc 1545921384480, Int.ofNat 46455211331, Int.ofNat 1048457662935, Int.negSucc 591913412359, Int.negSucc 473887806806, Int.ofNat 487984650462, Int.ofNat 107083776208, Int.negSucc 213680745294,
    Int.ofNat 5355122913, Int.ofNat 78394254613, Int.negSucc 18585553464, Int.negSucc 4662581475, Int.negSucc 8291295933, Int.negSucc 48294042538, Int.ofNat 30577437446, Int.ofNat 44771008113,
    Int.negSucc 2825277287, Int.negSucc 24811928690, Int.negSucc 20867387477, Int.ofNat 3321821348, Int.ofNat 13540569501, Int.ofNat 11745730814, Int.negSucc 501384643, Int.negSucc 5777637391,
    Int.negSucc 3146114355, Int.negSucc 2024921620, Int.ofNat 262501934, Int.ofNat 730769610, Int.ofNat 469836588, Int.ofNat 372844856, Int.ofNat 113053682, Int.ofNat 64561671,
    Int.ofNat 13267343, Int.ofNat 6023788, Int.ofNat 911969, Int.ofNat 341970, Int.ofNat 39363, Int.ofNat 12432, Int.ofNat 1100, Int.ofNat 296,
    Int.ofNat 20, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26639266172297396775, Int.negSucc 52037054128414110476, Int.ofNat 45351616857633495674, Int.negSucc 29302796268636013141, Int.ofNat 7015759253955645239, Int.ofNat 11464710053645914391, Int.negSucc 17868961908303178084, Int.ofNat 12738979363894172710,
    Int.negSucc 3495175153470370059, Int.negSucc 2886378903230337351, Int.ofNat 4450732899391904504, Int.negSucc 3161051454219885101, Int.ofNat 1477284999007267513, Int.negSucc 479793987020012591, Int.ofNat 107858333893870971, Int.negSucc 16824810146115905,
    Int.ofNat 2066664979620417, Int.negSucc 271795801800803, Int.negSucc 26382477665544, Int.ofNat 127372921244418, Int.negSucc 58676804424493, Int.negSucc 41076422331654, Int.ofNat 38201371637271, Int.ofNat 4578571426561,
    Int.negSucc 16271311409061, Int.ofNat 5998482607584, Int.ofNat 4645137025118, Int.negSucc 6181744032368, Int.negSucc 180716832845, Int.ofNat 3830211537008, Int.negSucc 1249408536091, Int.negSucc 1513241135648,
    Int.ofNat 1462003519894, Int.ofNat 61959714507, Int.negSucc 1090182567844, Int.ofNat 489353571343, Int.ofNat 533462096501, Int.negSucc 478110562496, Int.negSucc 157715917757, Int.ofNat 266882682955,
    Int.ofNat 38545342133, Int.negSucc 115141500220, Int.ofNat 22195205976, Int.ofNat 31485666808, Int.negSucc 43631590107, Int.negSucc 11154515100, Int.ofNat 9713275527, Int.ofNat 36584377252,
    Int.ofNat 13990567992, Int.negSucc 31551765208, Int.negSucc 22794328522, Int.ofNat 3905338171, Int.ofNat 17822871624, Int.ofNat 7825724197, Int.negSucc 254057936, Int.negSucc 4110327040,
    Int.negSucc 4931916798, Int.negSucc 1001359003, Int.ofNat 85008762, Int.ofNat 605712723, Int.ofNat 638141879, Int.ofNat 253316849, Int.ofNat 166139163, Int.ofNat 40514013,
    Int.ofNat 20406998, Int.ofNat 3556278, Int.ofNat 1456786, Int.ofNat 190612, Int.ofNat 65205, Int.ofNat 6529, Int.ofNat 1892, Int.ofNat 145,
    Int.ofNat 36, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20746034038698606047, Int.ofNat 38701201073482553422, Int.negSucc 29302796268636013141, Int.ofNat 13143962671030653133, Int.ofNat 4914514459010450150, Int.negSucc 16714365321796226220, Int.ofNat 17516044946696595534, Int.negSucc 9979930856063648521,
    Int.ofNat 1105240060803810587, Int.ofNat 3889406360605641548, Int.negSucc 4426517248861222179, Int.ofNat 2809600397417062049, Int.negSucc 1203633097367943997, Int.ofNat 355087209784846714, Int.negSucc 70024268795415172, Int.ofNat 9116598747126661,
    Int.negSucc 1008560142736169, Int.ofNat 152111215252408, Int.ofNat 50143973419319, Int.negSucc 128720289041144, Int.ofNat 48037650889050, Int.ofNat 46540567719982, Int.negSucc 35426301145068, Int.negSucc 7508673247817,
    Int.ofNat 16226682327515, Int.negSucc 4878114619414, Int.negSucc 5269881193326, Int.ofNat 5965333261704, Int.ofNat 674275724288, Int.negSucc 3916531401780, Int.ofNat 1092238909992, Int.ofNat 1632882060775,
    Int.negSucc 1447471331345, Int.negSucc 108222733380, Int.ofNat 1073598478043, Int.negSucc 499133717253, Int.negSucc 527635814242, Int.ofNat 450623676718, Int.ofNat 146293947021, Int.negSucc 203616065299,
    Int.negSucc 13746086245, Int.ofNat 77596686996, Int.negSucc 11603307415, Int.negSucc 7724292921, Int.negSucc 10229486020, Int.negSucc 45923159621, Int.ofNat 32653041462, Int.ofNat 44953020559,
    Int.negSucc 5664283223, Int.negSucc 26313353037, Int.negSucc 19449103342, Int.ofNat 4914652726, Int.ofNat 13691353579, Int.ofNat 11063582528, Int.negSucc 943460615, Int.negSucc 5947741349,
    Int.negSucc 3035079783, Int.negSucc 1848889145, Int.ofNat 317918200, Int.ofNat 749519885, Int.ofNat 458090059, Int.ofNat 357369357, Int.ofNat 106189075, Int.ofNat 59935253,
    Int.ofNat 12112414, Int.ofNat 5440704, Int.ofNat 809979, Int.ofNat 300431, Int.ofNat 33949, Int.ofNat 10597, Int.ofNat 918, Int.ofNat 243,
    Int.ofNat 16, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9190589368274728908, Int.negSucc 15469238702130513615, Int.ofNat 7015759253955645239, Int.ofNat 4914514459010450150, Int.negSucc 15377986740664514275, Int.ofNat 19025628346257601621, Int.negSucc 14501744675436889235, Int.ofNat 5705777269940122018,
    Int.ofNat 1705826302780613716, Int.negSucc 4730298006452014940, Int.ofNat 4126791110435330654, Int.negSucc 2282083049267172869, Int.ofNat 863656702099213679, Int.negSucc 218191949657121324, Int.ofNat 33721774385788103, Int.negSucc 3021668415580104,
    Int.ofNat 385823567393995, Int.negSucc 84965663655716, Int.negSucc 73187728381136, Int.ofNat 127040344002796, Int.negSucc 32387675910324, Int.negSucc 52999844050814, Int.ofNat 30831020596207, Int.ofNat 11315917096898,
    Int.negSucc 15942491580510, Int.ofNat 3418894985083, Int.ofNat 5896304088324, Int.negSucc 5521282152633, Int.negSucc 1239488046790, Int.ofNat 3873449107943, Int.negSucc 694467189835, Int.negSucc 1759019546100,
    Int.ofNat 1298774945442, Int.ofNat 291147878997, Int.negSucc 1124674713480, Int.ofNat 352104917718, Int.ofNat 612608545999, Int.negSucc 423467608880, Int.negSucc 209366423706, Int.ofNat 254571911165,
    Int.ofNat 59636298556, Int.negSucc 114984711525, Int.ofNat 16100850268, Int.ofNat 31581514812, Int.negSucc 46236058291, Int.negSucc 8295679935, Int.ofNat 15639982930, Int.ofNat 34138590570,
    Int.ofNat 9536419643, Int.negSucc 32395733786, Int.negSucc 20920648176, Int.ofNat 5854776813, Int.ofNat 18177617574, Int.ofNat 6997338488, Int.negSucc 1199131485, Int.negSucc 4224415358,
    Int.negSucc 4712335429, Int.negSucc 824885425, Int.ofNat 219409229, Int.ofNat 612840105, Int.ofNat 618534353, Int.ofNat 236010243, Int.ofNat 151747190, Int.ofNat 36034172,
    Int.ofNat 17852566, Int.ofNat 3034628, Int.ofNat 1223138, Int.ofNat 155865, Int.ofNat 52419, Int.ofNat 5093, Int.ofNat 1448, Int.ofNat 107,
    Int.ofNat 26, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2476302305615188224, Int.negSucc 6760476856892696890, Int.ofNat 11464710053645914391, Int.negSucc 16714365321796226220, Int.ofNat 19025628346257601621, Int.negSucc 16013371669614126187, Int.ofNat 8636144229151609132, Int.negSucc 718461725653646834,
    Int.negSucc 4112797577392257891, Int.ofNat 4965390719563293520, Int.negSucc 3447231265987285351, Int.ofNat 1623006067113019513, Int.negSucc 515669397497926815, Int.ofNat 99722616642254229, Int.negSucc 8547045583546252, Int.ofNat 227011862221565,
    Int.negSucc 274384454755072, Int.ofNat 44108557422965, Int.ofNat 97256419565656, Int.negSucc 120130804310447, Int.ofNat 12029613278328, Int.ofNat 58582224197417, Int.negSucc 23732526390938, Int.negSucc 15643197104638,
    Int.ofNat 14910511975546, Int.negSucc 1383907312400, Int.negSucc 6645293060667, Int.ofNat 4908178871317, Int.ofNat 2016380190084, Int.negSucc 3841356111166, Int.ofNat 341243089453, Int.ofNat 1890074594360,
    Int.negSucc 1191200403208, Int.negSucc 401974207189, Int.ofNat 1080769894363, Int.negSucc 300587059027, Int.negSucc 613810539420, Int.ofNat 361761517831, Int.ofNat 217666528079, Int.negSucc 176026042503,
    Int.negSucc 50701748514, Int.ofNat 73349326188, Int.ofNat 2355380806, Int.negSucc 13523075113, Int.negSucc 13854685542, Int.negSucc 40423067068, Int.ofNat 36342978027, Int.ofNat 44433568364,
    Int.negSucc 11208810253, Int.negSucc 28799644288, Int.negSucc 16389062494, Int.ofNat 7981183373, Int.ofNat 13779242938, Int.ofNat 9601186373, Int.negSucc 1774701641, Int.negSucc 6203247091,
    Int.negSucc 2792256216, Int.negSucc 1502801800, Int.ofNat 417071685, Int.ofNat 776579215, Int.ofNat 432968068, Int.ofNat 326760363, Int.ofNat 93287393, Int.ofNat 51434007,
    Int.ofNat 10049942, Int.ofNat 4417355, Int.ofNat 635509, Int.ofNat 230537, Int.ofNat 25080, Int.ofNat 7642, Int.ofNat 633, Int.ofNat 163,
    Int.ofNat 10, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8323960102915133358, Int.ofNat 17091288509947176095, Int.negSucc 17868961908303178084, Int.ofNat 17516044946696595534, Int.negSucc 14501744675436889235, Int.ofNat 8636144229151609132, Int.negSucc 1755986388803156440, Int.negSucc 3400609734734068713,
    Int.ofNat 5258234081041201438, Int.negSucc 4360538944560363528, Int.ofNat 2455598784210193650, Int.negSucc 949554927226555354, Int.ofNat 228955264403061477, Int.negSucc 23144891228513415, Int.negSucc 1812370178509276, Int.negSucc 264114705983044,
    Int.ofNat 328666284644432, Int.ofNat 24340475850379, Int.negSucc 118809773307084, Int.ofNat 104612237085079, Int.ofNat 12290581216641, Int.negSucc 61514639210163, Int.ofNat 13961606663922, Int.ofNat 19716577611351,
    Int.negSucc 12971806207127, Int.negSucc 892266022159, Int.ofNat 7106320662115, Int.negSucc 3917268587679, Int.negSucc 2801905007948, Int.ofNat 3584632366454, Int.ofNat 260771261085, Int.negSucc 2006187851368,
    Int.ofNat 940642320200, Int.ofNat 635385802872, Int.negSucc 1109764838751, Int.ofNat 110021998606, Int.ofNat 704601403896, Int.negSucc 311105843002, Int.negSucc 280127944803, Int.ofNat 220165721858,
    Int.ofNat 90808219642, Int.negSucc 108514329901, Int.ofNat 5758897732, Int.ofNat 29696623376, Int.negSucc 49292875559, Int.negSucc 2718161760, Int.ofNat 24863530260, Int.ofNat 29079889689,
    Int.ofNat 1907959991, Int.negSucc 32924330954, Int.negSucc 17242565409, Int.ofNat 8812453817, Int.ofNat 18333387093, Int.ofNat 5529985225, Int.negSucc 2662504954, Int.negSucc 4316920319,
    Int.negSucc 4292652814, Int.negSucc 543365434, Int.ofNat 415907592, Int.ofNat 614187256, Int.ofNat 581049448, Int.ofNat 208167565, Int.ofNat 129543452, Int.ofNat 29428025,
    Int.ofNat 14179390, Int.ofNat 2310440, Int.ofNat 905954, Int.ofNat 110310, Int.ofNat 36029, Int.ofNat 3321, Int.ofNat 914, Int.ofNat 63,
    Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7232326030687246211, Int.negSucc 14086727071730165099, Int.ofNat 12738979363894172710, Int.negSucc 9979930856063648521, Int.ofNat 5705777269940122018, Int.negSucc 718461725653646834, Int.negSucc 3400609734734068713, Int.ofNat 5293727248498659919,
    Int.negSucc 4832744484761979003, Int.ofNat 3096967188342621662, Int.negSucc 1400640855587000446, Int.ofNat 408473238127311054, Int.negSucc 52464379498905846, Int.negSucc 6785522395393810, Int.ofNat 1259001497538191, Int.ofNat 1083426447483049,
    Int.negSucc 166213761567538, Int.negSucc 113824168912863, Int.ofNat 124013673310555, Int.negSucc 78730692355586, Int.negSucc 37808449610244, Int.ofNat 59059660039497, Int.negSucc 1578558166888, Int.negSucc 22669304810129,
    Int.ofNat 9758301067168, Int.ofNat 3434843136217, Int.negSucc 7343370575787, Int.ofNat 2706350944636, Int.ofNat 3623930394542, Int.negSucc 3207698952055, Int.negSucc 776920954111, Int.ofNat 2021662541285,
    Int.negSucc 695905343038, Int.negSucc 774775508816, Int.ofNat 988058634787, Int.ofNat 10447153997, Int.negSucc 683998513021, Int.ofNat 202075677502, Int.ofNat 301551512004, Int.negSucc 118958940281,
    Int.negSucc 100003756278, Int.ofNat 60903083957, Int.ofNat 22099802703, Int.negSucc 21204717898, Int.negSucc 18274883516, Int.negSucc 30535546292, Int.ofNat 40490549956, Int.ofNat 41503070032,
    Int.negSucc 18959337833, Int.negSucc 31144606582, Int.negSucc 11380648321, Int.ofNat 12166589550, Int.ofNat 13400496562, Int.ofNat 7224292933, Int.negSucc 2868802257, Int.negSucc 6381081403,
    Int.negSucc 2387946764, Int.negSucc 1007163862, Int.ofNat 536818515, Int.ofNat 793373302, Int.ofNat 392366099, Int.ofNat 282349937, Int.ofNat 75990018, Int.ofNat 40446954,
    Int.ofNat 7507669, Int.ofNat 3192115, Int.ofNat 435497, Int.ofNat 152633, Int.ofNat 15640, Int.ofNat 4589, Int.ofNat 353, Int.ofNat 87,
    Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 2760736082188641354, Int.ofNat 5011579627584938102, Int.negSucc 3495175153470370059, Int.ofNat 1105240060803810587, Int.ofNat 1705826302780613716, Int.negSucc 4112797577392257891, Int.ofNat 5258234081041201438, Int.negSucc 4832744484761979003,
    Int.ofNat 3336069028404667963, Int.negSucc 1691125010757602428, Int.ofNat 573653019059476225, Int.negSucc 91624442443222426, Int.negSucc 13279012568516360, Int.ofNat 5783083154187220, Int.ofNat 2122104242929153, Int.negSucc 929215160232385,
    Int.negSucc 195130860028779, Int.ofNat 143845890211948, Int.negSucc 105162310201476, Int.ofNat 44993560219521, Int.ofNat 60517204554920, Int.negSucc 49438008729045, Int.negSucc 12043063970049, Int.ofNat 23166926073890,
    Int.negSucc 5358096389443, Int.negSucc 5680734082187, Int.ofNat 6910188148997, Int.negSucc 1073894262038, Int.negSucc 4280417482121, Int.ofNat 2522357902986, Int.ofNat 1480955609531, Int.negSucc 1987894003707,
    Int.ofNat 328921496740, Int.ofNat 992590283016, Int.negSucc 948101349348, Int.negSucc 224389430954, Int.ofNat 741862505688, Int.negSucc 124650432862, Int.negSucc 339265900710, Int.ofNat 148091699345,
    Int.ofNat 122284073884, Int.negSucc 87667380806, Int.negSucc 7925735909, Int.ofNat 23124000038, Int.negSucc 50777325531, Int.ofNat 6423127890, Int.ofNat 35825928396, Int.ofNat 20225651082,
    Int.negSucc 8686492847, Int.negSucc 31841661024, Int.negSucc 11178997951, Int.ofNat 12213787428, Int.ofNat 17668077933, Int.ofNat 3381209909, Int.negSucc 4426164590, Int.negSucc 4255720529,
    Int.negSucc 3620913122, Int.negSucc 184183733, Int.ofNat 633213802, Int.ofNat 597048834, Int.ofNat 521430056, Int.ofNat 171862113, Int.ofNat 102231824, Int.ofNat 21818875,
    Int.ofNat 10104642, Int.ofNat 1548822, Int.ofNat 583585, Int.ofNat 66445, Int.ofNat 20789, Int.ofNat 1771, Int.ofNat 464, Int.ofNat 29,
    Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 921902653490265857, Int.ofNat 2123649015525136089, Int.negSucc 2886378903230337351, Int.ofNat 3889406360605641548, Int.negSucc 4730298006452014940, Int.ofNat 4965390719563293520, Int.negSucc 4360538944560363528, Int.ofNat 3096967188342621662,
    Int.negSucc 1691125010757602428, Int.ofNat 641486291146895672, Int.negSucc 121040400935496445, Int.negSucc 18386421238501735, Int.ofNat 12473970899367251, Int.ofNat 2692087950111121, Int.negSucc 2576597539273011, Int.negSucc 152432274094514,
    Int.ofNat 370316763654628, Int.negSucc 71486027817662, Int.ofNat 80079304425032, Int.negSucc 8970896668682, Int.negSucc 75581077189670, Int.ofNat 31417652982365, Int.ofNat 24823236306906, Int.negSucc 20344098695135,
    Int.ofNat 142414348475, Int.ofNat 7360694188518, Int.negSucc 5925881400357, Int.negSucc 609384057176, Int.ofNat 4651431013120, Int.negSucc 1618354650910, Int.negSucc 1979654795896, Int.ofNat 1724363415404,
    Int.ofNat 49215728642, Int.negSucc 1084356804838, Int.ofNat 701710466793, Int.ofNat 396724606577, Int.negSucc 661834291223, Int.negSucc 31681815773, Int.ofNat 358970908259, Int.negSucc 24282022415,
    Int.negSucc 147155572309, Int.ofNat 35496291802, Int.ofNat 43202922864, Int.negSucc 29177106664, Int.negSucc 21311405724, Int.negSucc 15139412260, Int.ofNat 42890988772, Int.ofNat 33926487692,
    Int.negSucc 27637223185, Int.negSucc 31551546191, Int.negSucc 4331776569, Int.ofNat 16691621062, Int.ofNat 12041638483, Int.ofNat 3889312930, Int.negSucc 4000199359, Int.negSucc 6263953916,
    Int.negSucc 1806298650, Int.negSucc 410093417, Int.ofNat 644574731, Int.ofNat 778216184, Int.ofNat 335674536, Int.ofNat 227373120, Int.ofNat 56629600, Int.ofNat 28748264,
    Int.ofNat 4973912, Int.ofNat 2020292, Int.ofNat 255815, Int.ofNat 85434, Int.ofNat 8031, Int.ofNat 2232, Int.ofNat 154, Int.ofNat 35,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2164037536052404708, Int.negSucc 4371582738663312629, Int.ofNat 4450732899391904504, Int.negSucc 4426517248861222179, Int.ofNat 4126791110435330654, Int.negSucc 3447231265987285351, Int.ofNat 2455598784210193650, Int.negSucc 1400640855587000446,
    Int.ofNat 573653019059476225, Int.negSucc 121040400935496445, Int.negSucc 20232422087381441, Int.ofNat 17614589058029688, Int.ofNat 2529869322943281, Int.negSucc 4636541149486807, Int.ofNat 293484098796959, Int.ofNat 838933421524198,
    Int.negSucc 149598596498049, Int.negSucc 9809235262543, Int.negSucc 73904744626986, Int.negSucc 28740304755864, Int.ofNat 78692051897892, Int.negSucc 6407588659083, Int.negSucc 33218326019936, Int.ofNat 13509213133635,
    Int.ofNat 5031200941927, Int.negSucc 7865320551767, Int.ofNat 4151314910102, Int.ofNat 2451876542454, Int.negSucc 4604729458678, Int.ofNat 464434720877, Int.ofNat 2483771029425, Int.negSucc 1398867077227,
    Int.negSucc 461031065202, Int.ofNat 1170543393421, Int.negSucc 556050387502, Int.negSucc 575015225873, Int.ofNat 634760900101, Int.ofNat 123653534579, Int.negSucc 337513318073, Int.ofNat 31293280753,
    Int.ofNat 135734194583, Int.negSucc 45881369670, Int.negSucc 21784321295, Int.ofNat 9621001031, Int.negSucc 47905978948, Int.ofNat 19263606789, Int.ofNat 45425778387, Int.ofNat 6720248792,
    Int.negSucc 20963624201, Int.negSucc 27561068788, Int.negSucc 2495227845, Int.ofNat 15103213614, Int.ofNat 15452293834, Int.ofNat 657124238, Int.negSucc 6118375732, Int.negSucc 3896718595,
    Int.negSucc 2680114113, Int.ofNat 202796274, Int.ofNat 817606671, Int.ofNat 549928465, Int.ofNat 438803596, Int.ofNat 130691548, Int.ofNat 73399184, Int.ofNat 14439491,
    Int.ofNat 6346021, Int.ofNat 895547, Int.ofNat 319741, Int.ofNat 33160, Int.ofNat 9777, Int.ofNat 743, Int.ofNat 181, Int.ofNat 9,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1704210881508217848, Int.ofNat 3350227288396086957, Int.negSucc 3161051454219885101, Int.ofNat 2809600397417062049, Int.negSucc 2282083049267172869, Int.ofNat 1623006067113019513, Int.negSucc 949554927226555354, Int.ofNat 408473238127311054,
    Int.negSucc 91624442443222426, Int.negSucc 18386421238501735, Int.ofNat 17614589058029688, Int.ofNat 2306570952702558, Int.negSucc 6068637606896495, Int.ofNat 971791623844719, Int.ofNat 1334455725734850, Int.negSucc 447820737624520,
    Int.negSucc 160147396837085, Int.negSucc 26960232599389, Int.ofNat 69562043595409, Int.ofNat 71343206765464, Int.negSucc 64414719141280, Int.negSucc 21873003168981, Int.ofNat 33876328030869, Int.negSucc 3713869581281,
    Int.negSucc 8763641353775, Int.ofNat 7008739775789, Int.negSucc 1957728671810, Int.negSucc 3852363453021, Int.ofNat 3941630362557, Int.ofNat 825955862229, Int.negSucc 2600755395265, Int.ofNat 774427255846,
    Int.ofNat 852156500720, Int.negSucc 1113150538868, Int.ofNat 188310872883, Int.ofNat 736956403036, Int.negSucc 467759635542, Int.negSucc 294458631496, Int.ofNat 334665578304, Int.ofNat 97063493650,
    Int.negSucc 166449234915, Int.negSucc 2922858412, Int.ofNat 56417773031, Int.negSucc 35251910770, Int.negSucc 19119904416, Int.ofNat 5600978258, Int.ofNat 40164171816, Int.ofNat 19801082886,
    Int.negSucc 34779164347, Int.negSucc 27782485710, Int.ofNat 4201079911, Int.ofNat 20210742960, Int.ofNat 9263544372, Int.negSucc 180624723, Int.negSucc 4843503588, Int.negSucc 5638815440,
    Int.negSucc 1074242423, Int.ofNat 203541808, Int.ofNat 704425109, Int.ofNat 714012273, Int.ofNat 265801717, Int.ofNat 167470757, Int.ofNat 37879269, Int.ofNat 18104905,
    Int.ofNat 2857671, Int.ofNat 1093172, Int.ofNat 125150, Int.ofNat 39171, Int.ofNat 3264, Int.ofNat 842, Int.ofNat 50, Int.ofNat 10,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 854661626720682891, Int.negSucc 1650509341901256082, Int.ofNat 1477284999007267513, Int.negSucc 1203633097367943997, Int.ofNat 863656702099213679, Int.negSucc 515669397497926815, Int.ofNat 228955264403061477, Int.negSucc 52464379498905846,
    Int.negSucc 13279012568516360, Int.ofNat 12473970899367251, Int.ofNat 2529869322943281, Int.negSucc 6068637606896495, Int.ofNat 1306321604823595, Int.ofNat 1627614747355099, Int.negSucc 821925613786015, Int.negSucc 257108868361887,
    Int.ofNat 139743000706727, Int.ofNat 138826285017306, Int.negSucc 13830420570686, Int.negSucc 106305798971843, Int.ofNat 27423136433947, Int.ofNat 45078197954899, Int.negSucc 24138759226086, Int.negSucc 6883815702498,
    Int.ofNat 9945730230585, Int.negSucc 4870718971702, Int.negSucc 443767225163, Int.ofNat 4855319112011, Int.negSucc 2766818299115, Int.negSucc 2017159876916, Int.ofNat 2464877207085, Int.negSucc 173640275426,
    Int.negSucc 1109885932135, Int.ofNat 949261517475, Int.ofNat 42513623113, Int.negSucc 781208814235, Int.ofNat 319606306216, Int.ofNat 362212381939, Int.negSucc 224177966057, Int.negSucc 110046794770,
    Int.ofNat 108237947766, Int.ofNat 13912217827, Int.negSucc 30251454056, Int.negSucc 9702590873, Int.negSucc 37692756691, Int.ofNat 33755269869, Int.ofNat 48821455581, Int.negSucc 10819680947,
    Int.negSucc 31868192004, Int.negSucc 18810401709, Int.ofNat 8063282461, Int.ofNat 16195117713, Int.ofNat 11138735285, Int.negSucc 2270753640, Int.negSucc 7230229396, Int.negSucc 3142866362,
    Int.negSucc 1532508225, Int.ofNat 546047903, Int.ofNat 914420035, Int.ofNat 468151223, Int.ofNat 338604318, Int.ofNat 89590779, Int.ofNat 46898791, Int.ofNat 8324609,
    Int.ofNat 3422129, Int.ofNat 433120, Int.ofNat 144074, Int.ofNat 13149, Int.ofNat 3577, Int.ofNat 231, Int.ofNat 51, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 298141094251033711, Int.ofNat 565768235186907720, Int.negSucc 479793987020012591, Int.ofNat 355087209784846714, Int.negSucc 218191949657121324, Int.ofNat 99722616642254229, Int.negSucc 23144891228513415, Int.negSucc 6785522395393810,
    Int.ofNat 5783083154187220, Int.ofNat 2692087950111121, Int.negSucc 4636541149486807, Int.ofNat 971791623844719, Int.ofNat 1627614747355099, Int.negSucc 992744270256460, Int.negSucc 281021659165424, Int.ofNat 321514153969673,
    Int.ofNat 136803968197309, Int.negSucc 135365000559917, Int.negSucc 93859345730690, Int.ofNat 97398084873654, Int.ofNat 26415679014765, Int.negSucc 51336943546143, Int.ofNat 5533411490470, Int.ofNat 14069342309155,
    Int.negSucc 7757092988377, Int.ofNat 2021780997030, Int.ofNat 2531211982211, Int.negSucc 4884830597000, Int.ofNat 996282224445, Int.ofNat 2990795382036, Int.negSucc 1863347554668, Int.negSucc 609352023852,
    Int.ofNat 1273244673059, Int.negSucc 694096155141, Int.negSucc 422443361838, Int.ofNat 831959608671, Int.negSucc 86619236816, Int.negSucc 470821098179, Int.ofNat 185531101449, Int.ofNat 199345313288,
    Int.negSucc 129261531135, Int.negSucc 43456341872, Int.ofNat 49670684831, Int.negSucc 37328553365, Int.negSucc 7267760577, Int.ofNat 28671434864, Int.ofNat 28535923776, Int.negSucc 800529263,
    Int.negSucc 36776844538, Int.negSucc 18003349106, Int.ofNat 12602404573, Int.ofNat 20934378918, Int.ofNat 5002189444, Int.negSucc 4339635595, Int.negSucc 5037306415, Int.negSucc 4395676275,
    Int.negSucc 283760795, Int.ofNat 718684599, Int.ofNat 688308555, Int.ofNat 596897212, Int.ofNat 190089628, Int.ofNat 110086064, Int.ofNat 22150332, Int.ofNat 9823636,
    Int.ofNat 1378017, Int.ofNat 487993, Int.ofNat 48792, Int.ofNat 14007, Int.ofNat 984, Int.ofNat 228, Int.ofNat 10, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73305812682097902, Int.negSucc 136162722634543270, Int.ofNat 107858333893870971, Int.negSucc 70024268795415172, Int.ofNat 33721774385788103, Int.negSucc 8547045583546252, Int.negSucc 1812370178509276, Int.ofNat 1259001497538191,
    Int.ofNat 2122104242929153, Int.negSucc 2576597539273011, Int.ofNat 293484098796959, Int.ofNat 1334455725734850, Int.negSucc 821925613786015, Int.negSucc 281021659165424, Int.ofNat 398457208709680, Int.ofNat 105006675352482,
    Int.negSucc 231471312348565, Int.negSucc 37563307986458, Int.ofNat 154276252242448, Int.negSucc 24012360988110, Int.negSucc 69254632038921, Int.ofNat 32151079963669, Int.ofNat 14510409688408, Int.negSucc 14395839973151,
    Int.ofNat 3419967853183, Int.ofNat 479199613003, Int.negSucc 3897073022178, Int.ofNat 4116278858272, Int.ofNat 889722334008, Int.negSucc 3299062881347, Int.ofNat 904813331200, Int.ofNat 1141704852330,
    Int.negSucc 1144313235472, Int.ofNat 281263200697, Int.ofNat 626005532806, Int.negSucc 656474139227, Int.negSucc 150842282368, Int.ofNat 457832771059, Int.ofNat 5089490497, Int.negSucc 214977672298,
    Int.ofNat 29327409839, Int.ofNat 70646822890, Int.negSucc 28354757613, Int.negSucc 26916539485, Int.negSucc 18192760168, Int.ofNat 44098556460, Int.ofNat 40492422241, Int.negSucc 28884914737,
    Int.negSucc 36527289045, Int.negSucc 5709784598, Int.ofNat 18187091748, Int.ofNat 14257807975, Int.ofNat 4820231657, Int.negSucc 4733271492, Int.negSucc 7243720671, Int.negSucc 2019301034,
    Int.negSucc 345245879, Int.ofNat 767747930, Int.ofNat 887122862, Int.ofNat 358374171, Int.ofNat 233128569, Int.ofNat 53800437, Int.ofNat 25876024, Int.ofNat 4038258,
    Int.ofNat 1525827, Int.ofNat 167275, Int.ofNat 50713, Int.ofNat 3873, Int.ofNat 943, Int.ofNat 47, Int.ofNat 9, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12848572929683542, Int.ofNat 23222154602360068, Int.negSucc 16824810146115905, Int.ofNat 9116598747126661, Int.negSucc 3021668415580104, Int.ofNat 227011862221565, Int.negSucc 264114705983044, Int.ofNat 1083426447483049,
    Int.negSucc 929215160232385, Int.negSucc 152432274094514, Int.ofNat 838933421524198, Int.negSucc 447820737624520, Int.negSucc 257108868361887, Int.ofNat 321514153969673, Int.ofNat 105006675352482, Int.negSucc 266419132351355,
    Int.ofNat 12055232775736, Int.ofNat 182309464397387, Int.negSucc 83319720287530, Int.negSucc 67308882491565, Int.ofNat 65730087681011, Int.ofNat 4506417605409, Int.negSucc 24087355742052, Int.ofNat 7318638583366,
    Int.ofNat 920013436880, Int.negSucc 2075761893172, Int.ofNat 4489639268125, Int.negSucc 2402788560459, Int.negSucc 2711388645364, Int.ofNat 2998080691025, Int.ofNat 209010721047, Int.negSucc 1534764021704,
    Int.ofNat 896801450469, Int.ofNat 56948170795, Int.negSucc 808570501807, Int.ofNat 521220482601, Int.ofNat 346722339406, Int.negSucc 411819886824, Int.negSucc 62346430314, Int.ofNat 208046104846,
    Int.negSucc 29292957819, Int.negSucc 63152691734, Int.ofNat 17149564039, Int.negSucc 34019996058, Int.ofNat 15327951769, Int.ofNat 46929047169, Int.ofNat 6323562977, Int.negSucc 23742570922,
    Int.negSucc 30017431581, Int.negSucc 2370668879, Int.ofNat 18193330493, Int.ofNat 17265044775, Int.negSucc 110793489, Int.negSucc 7526339984, Int.negSucc 4333684444, Int.negSucc 2639700874,
    Int.ofNat 413001446, Int.ofNat 1021371659, Int.ofNat 589494199, Int.ofNat 441712126, Int.ofNat 119022423, Int.ofNat 62519906, Int.ofNat 10913711, Int.ofNat 4412481,
    Int.ofNat 531239, Int.ofNat 170276, Int.ofNat 14131, Int.ofNat 3607, Int.ofNat 196, Int.ofNat 39, Int.ofNat 1, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 1746576318240830, Int.negSucc 3077686935775557, Int.ofNat 2066664979620417, Int.negSucc 1008560142736169, Int.ofNat 385823567393995, Int.negSucc 274384454755072, Int.ofNat 328666284644432, Int.negSucc 166213761567538,
    Int.negSucc 195130860028779, Int.ofNat 370316763654628, Int.negSucc 149598596498049, Int.negSucc 160147396837085, Int.ofNat 139743000706727, Int.ofNat 136803968197309, Int.negSucc 231471312348565, Int.ofNat 12055232775736,
    Int.ofNat 189211747103381, Int.negSucc 121717678336400, Int.negSucc 53739036831679, Int.ofNat 93658540039685, Int.negSucc 15393156966190, Int.negSucc 32004236767090, Int.ofNat 16427833082469, Int.ofNat 1913313839195,
    Int.negSucc 2451532444653, Int.ofNat 2620975111750, Int.negSucc 4085742253305, Int.ofNat 115707795222, Int.ofNat 3783045147304, Int.negSucc 1788511484927, Int.negSucc 1361609025164, Int.ofNat 1474506818180,
    Int.negSucc 398198145238, Int.negSucc 493905868519, Int.ofNat 830831552720, Int.negSucc 161348635850, Int.negSucc 539609102962, Int.ofNat 291994080632, Int.ofNat 249773434578, Int.negSucc 202264798262,
    Int.negSucc 72372138878, Int.ofNat 87637989424, Int.negSucc 17950223443, Int.negSucc 27551985626, Int.ofNat 9403504568, Int.ofNat 41097093529, Int.ofNat 17447329384, Int.negSucc 40483104490,
    Int.negSucc 29848569657, Int.ofNat 9048611954, Int.ofNat 24077805845, Int.ofNat 8874242097, Int.negSucc 2331129331, Int.negSucc 5928429310, Int.negSucc 5886320918, Int.negSucc 724750336,
    Int.ofNat 635398549, Int.ofNat 814193392, Int.ofNat 737210914, Int.ofNat 238762703, Int.ofNat 138330514, Int.ofNat 27216328, Int.ofNat 11817776, Int.ofNat 1566241,
    Int.ofNat 531560, Int.ofNat 47943, Int.ofNat 12834, Int.ofNat 754, Int.ofNat 156, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 226588454690299, Int.ofNat 398352092580168, Int.negSucc 271795801800803, Int.ofNat 152111215252408, Int.negSucc 84965663655716, Int.ofNat 44108557422965, Int.ofNat 24340475850379, Int.negSucc 113824168912863,
    Int.ofNat 143845890211948, Int.negSucc 71486027817662, Int.negSucc 9809235262543, Int.negSucc 26960232599389, Int.ofNat 138826285017306, Int.negSucc 135365000559917, Int.negSucc 37563307986458, Int.ofNat 182309464397387,
    Int.negSucc 121717678336400, Int.negSucc 46350096953257, Int.ofNat 108125807157878, Int.negSucc 35017615236417, Int.negSucc 34800133764409, Int.ofNat 28750981452007, Int.ofNat 579953789791, Int.negSucc 5814833087675,
    Int.ofNat 1391787618583, Int.negSucc 3121656170709, Int.ofNat 2947936304108, Int.ofNat 2260196565828, Int.negSucc 3799513948307, Int.ofNat 159650802766, Int.ofNat 1949287149371, Int.negSucc 1037519696580,
    Int.negSucc 87404892879, Int.ofNat 652841357684, Int.negSucc 652072980551, Int.negSucc 105266674282, Int.ofNat 548207991176, Int.negSucc 70465275995, Int.negSucc 270455431954, Int.ofNat 75883818300,
    Int.ofNat 86668157254, Int.negSucc 41914871076, Int.negSucc 26732331217, Int.negSucc 23841864704, Int.ofNat 40291253280, Int.ofNat 49789073771, Int.negSucc 22052158072, Int.negSucc 39843302511,
    Int.negSucc 13506859432, Int.ofNat 15237943529, Int.ofNat 18137532139, Int.ofNat 8979888642, Int.negSucc 4665461614, Int.negSucc 8599605368, Int.negSucc 2791853637, Int.negSucc 742473392,
    Int.ofNat 852699654, Int.ofNat 1049950568, Int.ofNat 430754698, Int.ofNat 279303882, Int.ofNat 62610057, Int.ofNat 29336236, Int.ofNat 4294334, Int.ofNat 1546140,
    Int.ofNat 151665, Int.ofNat 42590, Int.ofNat 2691, Int.ofNat 580, Int.ofNat 20, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1355232800688, Int.ofNat 5791893080961, Int.negSucc 26382477665544, Int.ofNat 50143973419319, Int.negSucc 73187728381136, Int.ofNat 97256419565656, Int.negSucc 118809773307084, Int.ofNat 124013673310555,
    Int.negSucc 105162310201476, Int.ofNat 80079304425032, Int.negSucc 73904744626986, Int.ofNat 69562043595409, Int.negSucc 13830420570686, Int.negSucc 93859345730690, Int.ofNat 154276252242448, Int.negSucc 83319720287530,
    Int.negSucc 53739036831679, Int.ofNat 108125807157878, Int.negSucc 43036137432440, Int.negSucc 34222564996046, Int.ofNat 38810150218970, Int.negSucc 3363213508927, Int.negSucc 10282114516376, Int.ofNat 2513364930041,
    Int.negSucc 543865461802, Int.ofNat 3679156217907, Int.negSucc 566838540953, Int.negSucc 4132686808150, Int.ofNat 2507713791159, Int.ofNat 1581475365436, Int.negSucc 2040005641461, Int.ofNat 357611182106,
    Int.ofNat 499806164840, Int.negSucc 784795489441, Int.ofNat 451777536737, Int.ofNat 421644978988, Int.negSucc 523175109327, Int.negSucc 84148573238, Int.ofNat 315245397816, Int.negSucc 46595541427,
    Int.negSucc 122436581863, Int.ofNat 40618274691, Int.negSucc 10634958959, Int.negSucc 1054289429, Int.ofNat 37851821706, Int.ofNat 17545138129, Int.negSucc 15677679241, Int.negSucc 37392251790,
    Int.negSucc 10340628350, Int.ofNat 20027278418, Int.ofNat 21950067183, Int.ofNat 1273244179, Int.negSucc 8078271604, Int.negSucc 5327460713, Int.negSucc 3412779370, Int.ofNat 401747953,
    Int.ofNat 1179527252, Int.ofNat 688350159, Int.ofNat 511331713, Int.ofNat 132687128, Int.ofNat 67506348, Int.ofNat 10964405, Int.ofNat 4197911, Int.ofNat 448378,
    Int.ofNat 132179, Int.ofNat 8980, Int.ofNat 2013, Int.ofNat 76, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62131442407322, Int.negSucc 125320886224413, Int.ofNat 127372921244418, Int.negSucc 128720289041144, Int.ofNat 127040344002796, Int.negSucc 120130804310447, Int.ofNat 104612237085079, Int.negSucc 78730692355586,
    Int.ofNat 44993560219521, Int.negSucc 8970896668682, Int.negSucc 28740304755864, Int.ofNat 71343206765464, Int.negSucc 106305798971843, Int.ofNat 97398084873654, Int.negSucc 24012360988110, Int.negSucc 67308882491565,
    Int.ofNat 93658540039685, Int.negSucc 35017615236417, Int.negSucc 34222564996046, Int.ofNat 42520973064920, Int.negSucc 7026717426002, Int.negSucc 13328102606861, Int.ofNat 5388063421675, Int.ofNat 1806405302860,
    Int.ofNat 2266131084483, Int.negSucc 3138196787698, Int.negSucc 2460262713931, Int.ofNat 4309898120570, Int.negSucc 126123979573, Int.negSucc 2663071603687, Int.ofNat 1214968639373, Int.ofNat 437209739336,
    Int.negSucc 730008645625, Int.ofNat 626643924173, Int.negSucc 13369203147, Int.negSucc 606670892258, Int.ofNat 295311215062, Int.ofNat 337414970722, Int.negSucc 252667153728, Int.negSucc 126123249244,
    Int.ofNat 125914374508, Int.ofNat 7168768247, Int.negSucc 44592001555, Int.negSucc 3545072797, Int.ofNat 47900110009, Int.ofNat 28377273391, Int.negSucc 43549397606, Int.negSucc 37799325574,
    Int.ofNat 8025464395, Int.ofNat 27099831684, Int.ofNat 11386079813, Int.negSucc 1618348577, Int.negSucc 6950321000, Int.negSucc 7015098572, Int.negSucc 882117415, Int.ofNat 760463320,
    Int.ofNat 944821792, Int.ofNat 838941451, Int.ofNat 258307551, Int.ofNat 143899533, Int.ofNat 26093240, Int.ofNat 10655058, Int.ofNat 1241294, Int.ofNat 384503,
    Int.ofNat 28084, Int.ofNat 6544, Int.ofNat 262, Int.ofNat 42, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33404276236900, Int.ofNat 64882585246658, Int.negSucc 58676804424493, Int.ofNat 48037650889050, Int.negSucc 32387675910324, Int.ofNat 12029613278328, Int.ofNat 12290581216641, Int.negSucc 37808449610244,
    Int.ofNat 60517204554920, Int.negSucc 75581077189670, Int.ofNat 78692051897892, Int.negSucc 64414719141280, Int.ofNat 27423136433947, Int.ofNat 26415679014765, Int.negSucc 69254632038921, Int.ofNat 65730087681011,
    Int.negSucc 15393156966190, Int.negSucc 34800133764409, Int.ofNat 38810150218970, Int.negSucc 7026717426002, Int.negSucc 14246471669221, Int.ofNat 7869207258019, Int.ofNat 2788596860201, Int.negSucc 65622652856,
    Int.negSucc 4458342116828, Int.ofNat 87096931111, Int.ofNat 4876000045858, Int.negSucc 2490144735823, Int.negSucc 2223944236015, Int.ofNat 2460122253711, Int.negSucc 76494124213, Int.negSucc 834471669989,
    Int.ofNat 612282712087, Int.negSucc 372184901347, Int.negSucc 237427801857, Int.ofNat 589214348874, Int.negSucc 24907570531, Int.negSucc 365542870725, Int.ofNat 83476287832, Int.ofNat 137841613354,
    Int.negSucc 59122873555, Int.negSucc 38396875191, Int.negSucc 15481696575, Int.ofNat 39814318005, Int.ofNat 51636471197, Int.negSucc 21066876197, Int.negSucc 43011491858, Int.negSucc 16542839491,
    Int.ofNat 15348621397, Int.ofNat 21330374193, Int.ofNat 11037158683, Int.negSucc 5557963966, Int.negSucc 10050161025, Int.negSucc 3152066975, Int.negSucc 676933519, Int.ofNat 1032872407,
    Int.ofNat 1206153760, Int.ofNat 459512079, Int.ofNat 283645567, Int.ofNat 57906248, Int.ofNat 25312264, Int.ofNat 3223635, Int.ofNat 1050483, Int.ofNat 82489,
    Int.ofNat 19973, Int.ofNat 848, Int.ofNat 141, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18051084014166, Int.ofNat 37314074761719, Int.negSucc 41076422331654, Int.ofNat 46540567719982, Int.negSucc 52999844050814, Int.ofNat 58582224197417, Int.negSucc 61514639210163, Int.ofNat 59059660039497,
    Int.negSucc 49438008729045, Int.ofNat 31417652982365, Int.negSucc 6407588659083, Int.negSucc 21873003168981, Int.ofNat 45078197954899, Int.negSucc 51336943546143, Int.ofNat 32151079963669, Int.ofNat 4506417605409,
    Int.negSucc 32004236767090, Int.ofNat 28750981452007, Int.negSucc 3363213508927, Int.negSucc 13328102606861, Int.ofNat 7869207258019, Int.ofNat 2895772183065, Int.negSucc 1825418315484, Int.negSucc 4495280764122,
    Int.ofNat 2393397404456, Int.ofNat 4329276942450, Int.negSucc 4442756303882, Int.negSucc 949319866002, Int.ofNat 3409781012952, Int.negSucc 1182071526582, Int.negSucc 981427309760, Int.ofNat 881581891788,
    Int.negSucc 441079415224, Int.ofNat 111667855116, Int.ofNat 552159767571, Int.negSucc 485230760072, Int.negSucc 235109462492, Int.ofNat 396000840108, Int.ofNat 12272048419, Int.negSucc 199251024315,
    Int.ofNat 37795130235, Int.ofNat 28457147261, Int.negSucc 7348576223, Int.ofNat 27672679654, Int.ofNat 20226839917, Int.negSucc 13688487966, Int.negSucc 41582425126, Int.negSucc 12965234827,
    Int.ofNat 23805970097, Int.ofNat 25340050985, Int.ofNat 630744549, Int.negSucc 9887885718, Int.negSucc 6024976004, Int.negSucc 3478031589, Int.ofNat 667860133, Int.ofNat 1445222331,
    Int.ofNat 740050246, Int.ofNat 515254366, Int.ofNat 119822781, Int.ofNat 56328922, Int.ofNat 7865702, Int.ofNat 2700376, Int.ofNat 228021, Int.ofNat 57357,
    Int.ofNat 2571, Int.ofNat 442, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20011731113227, Int.negSucc 39576755123087, Int.ofNat 38201371637271, Int.negSucc 35426301145068, Int.ofNat 30831020596207, Int.negSucc 23732526390938, Int.ofNat 13961606663922, Int.negSucc 1578558166888,
    Int.negSucc 12043063970049, Int.ofNat 24823236306906, Int.negSucc 33218326019936, Int.ofNat 33876328030869, Int.negSucc 24138759226086, Int.ofNat 5533411490470, Int.ofNat 14510409688408, Int.negSucc 24087355742052,
    Int.ofNat 16427833082469, Int.ofNat 579953789791, Int.negSucc 10282114516376, Int.ofNat 5388063421675, Int.ofNat 2788596860201, Int.negSucc 1825418315484, Int.negSucc 4266499134841, Int.ofNat 3786339526220,
    Int.ofNat 3263145876423, Int.negSucc 5655272183893, Int.ofNat 612518008261, Int.ofNat 3617384288380, Int.negSucc 2398507981450, Int.negSucc 719718255838, Int.ofNat 1368063268646, Int.negSucc 468429547884,
    Int.ofNat 107026625521, Int.ofNat 259876396794, Int.negSucc 606100475944, Int.ofNat 116852810836, Int.ofNat 489144196240, Int.negSucc 225137148316, Int.negSucc 245478689875, Int.ofNat 151584811255,
    Int.ofNat 60423916522, Int.negSucc 61519261426, Int.negSucc 15873930378, Int.ofNat 53281381702, Int.ofNat 31895913924, Int.negSucc 49911199883, Int.negSucc 42681311077, Int.ofNat 12673251991,
    Int.ofNat 32107183940, Int.ofNat 11398134672, Int.negSucc 3758574731, Int.negSucc 8298554783, Int.negSucc 7461566088, Int.negSucc 500188505, Int.ofNat 1237665227, Int.ofNat 1060435904,
    Int.ofNat 857415773, Int.ofNat 231007224, Int.ofNat 117482907, Int.ofNat 18057118, Int.ofNat 6542273, Int.ofNat 594269, Int.ofNat 155267, Int.ofNat 7339,
    Int.ofNat 1297, Int.ofNat 19, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1078739810696, Int.negSucc 2771918200310, Int.ofNat 4578571426561, Int.negSucc 7508673247817, Int.ofNat 11315917096898, Int.negSucc 15643197104638, Int.ofNat 19716577611351, Int.negSucc 22669304810129,
    Int.ofNat 23166926073890, Int.negSucc 20344098695135, Int.ofNat 13509213133635, Int.negSucc 3713869581281, Int.negSucc 6883815702498, Int.ofNat 14069342309155, Int.negSucc 14395839973151, Int.ofNat 7318638583366,
    Int.ofNat 1913313839195, Int.negSucc 5814833087675, Int.ofNat 2513364930041, Int.ofNat 1806405302860, Int.negSucc 65622652856, Int.negSucc 4495280764122, Int.ofNat 3786339526220, Int.ofNat 2706988377087,
    Int.negSucc 6261413329814, Int.ofNat 1996724418468, Int.ofNat 3403337634195, Int.negSucc 3402748450212, Int.ofNat 2057585351, Int.ofNat 1675327352801, Int.negSucc 797148923927, Int.negSucc 13347338816,
    Int.ofNat 59630921742, Int.negSucc 363750212527, Int.ofNat 459615094303, Int.ofNat 203208748158, Int.negSucc 444103326419, Int.negSucc 40801957041, Int.ofNat 230374235539, Int.negSucc 26690579680,
    Int.negSucc 79412109739, Int.negSucc 12483160831, Int.ofNat 52785093987, Int.ofNat 52113065112, Int.negSucc 31369450875, Int.negSucc 50148464633, Int.negSucc 11650730751, Int.ofNat 22042145819,
    Int.ofNat 23221541326, Int.ofNat 9237057295, Int.negSucc 8035798810, Int.negSucc 11485254538, Int.negSucc 2725667194, Int.ofNat 132970089, Int.ofNat 1303670078, Int.ofNat 1293122549,
    Int.ofNat 414203265, Int.ofNat 229666242, Int.ofNat 39048603, Int.ofNat 14961228, Int.ofNat 1462658, Int.ofNat 396865, Int.ofNat 19755, Int.ofNat 3590,
    Int.ofNat 55, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 8056915865075, Int.ofNat 16108356395763, Int.negSucc 16271311409061, Int.ofNat 16226682327515, Int.negSucc 15942491580510, Int.ofNat 14910511975546, Int.negSucc 12971806207127, Int.ofNat 9758301067168,
    Int.negSucc 5358096389443, Int.ofNat 142414348475, Int.ofNat 5031200941927, Int.negSucc 8763641353775, Int.ofNat 9945730230585, Int.negSucc 7757092988377, Int.ofNat 3419967853183, Int.ofNat 920013436880,
    Int.negSucc 2451532444653, Int.ofNat 1391787618583, Int.negSucc 543865461802, Int.ofNat 2266131084483, Int.negSucc 4458342116828, Int.ofNat 2393397404456, Int.ofNat 3263145876423, Int.negSucc 6261413329814,
    Int.ofNat 2582476249413, Int.ofNat 3236298702995, Int.negSucc 4163938760186, Int.ofNat 719997580106, Int.ofNat 1772768571024, Int.negSucc 1353571694231, Int.ofNat 73412671739, Int.ofNat 167245821483,
    Int.negSucc 144825439958, Int.ofNat 538653244337, Int.negSucc 222569414304, Int.negSucc 477019294210, Int.ofNat 333248467918, Int.ofNat 194132687496, Int.negSucc 236937593051, Int.negSucc 31109700063,
    Int.ofNat 68593182360, Int.ofNat 12640145542, Int.ofNat 19500193352, Int.ofNat 8268485612, Int.negSucc 21558976624, Int.negSucc 39832742931, Int.negSucc 6586005850, Int.ofNat 29738406412,
    Int.ofNat 25971412356, Int.negSucc 3273678045, Int.negSucc 13290838175, Int.negSucc 5903789544, Int.negSucc 2322735964, Int.ofNat 1248391820, Int.ofNat 1731804238, Int.ofNat 688477055,
    Int.ofNat 420639076, Int.ofNat 79629027, Int.ofNat 32341263, Int.ofNat 3404970, Int.ofNat 959267, Int.ofNat 50224, Int.ofNat 9374, Int.ofNat 147,
    Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3408067245358, Int.negSucc 6551430494148, Int.ofNat 5998482607584, Int.negSucc 4878114619414, Int.ofNat 3418894985083, Int.negSucc 1383907312400, Int.negSucc 892266022159, Int.ofNat 3434843136217,
    Int.negSucc 5680734082187, Int.ofNat 7360694188518, Int.negSucc 7865320551767, Int.ofNat 7008739775789, Int.negSucc 4870718971702, Int.ofNat 2021780997030, Int.ofNat 479199613003, Int.negSucc 2075761893172,
    Int.ofNat 2620975111750, Int.negSucc 3121656170709, Int.ofNat 3679156217907, Int.negSucc 3138196787698, Int.ofNat 87096931111, Int.ofNat 4329276942450, Int.negSucc 5655272183893, Int.ofNat 1996724418468,
    Int.ofNat 3236298702995, Int.negSucc 4479833990747, Int.ofNat 1080598136143, Int.ofNat 1874324733087, Int.negSucc 1775287506938, Int.ofNat 268963849944, Int.ofNat 419505088644, Int.negSucc 182305876905,
    Int.ofNat 338186488883, Int.negSucc 420291284779, Int.negSucc 257330227024, Int.ofNat 584341010253, Int.ofNat 3331328051, Int.negSucc 410652374968, Int.ofNat 88115885502, Int.ofNat 161328359034,
    Int.negSucc 53162202376, Int.negSucc 41220520251, Int.ofNat 50287002598, Int.ofNat 29196319078, Int.negSucc 57606484627, Int.negSucc 42162880221, Int.ofNat 24647260210, Int.ofNat 38667210435,
    Int.ofNat 6715499097, Int.negSucc 9993432760, Int.negSucc 9298252330, Int.negSucc 6323794675, Int.ofNat 575339588, Int.ofNat 1968988294, Int.ofNat 1054819072, Int.ofNat 720977751,
    Int.ofNat 153268396, Int.ofNat 66172426, Int.ofNat 7507614, Int.ofNat 2195670, Int.ofNat 120759, Int.ofNat 23137, Int.ofNat 371, Int.ofNat 22,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2074987081559, Int.negSucc 4332940682561, Int.ofNat 4645137025118, Int.negSucc 5269881193326, Int.ofNat 5896304088324, Int.negSucc 6645293060667, Int.ofNat 7106320662115, Int.negSucc 7343370575787,
    Int.ofNat 6910188148997, Int.negSucc 5925881400357, Int.ofNat 4151314910102, Int.negSucc 1957728671810, Int.negSucc 443767225163, Int.ofNat 2531211982211, Int.negSucc 3897073022178, Int.ofNat 4489639268125,
    Int.negSucc 4085742253305, Int.ofNat 2947936304108, Int.negSucc 566838540953, Int.negSucc 2460262713931, Int.ofNat 4876000045858, Int.negSucc 4442756303882, Int.ofNat 612518008261, Int.ofNat 3403337634195,
    Int.negSucc 4163938760186, Int.ofNat 1080598136143, Int.ofNat 1945829243500, Int.negSucc 1924340978303, Int.ofNat 339410639647, Int.ofNat 538490888167, Int.negSucc 302645433968, Int.ofNat 101666305546,
    Int.negSucc 330751539859, Int.ofNat 87504217134, Int.ofNat 516130802632, Int.negSucc 290832469156, Int.negSucc 357719160707, Int.ofNat 251419550638, Int.ofNat 139365521424, Int.negSucc 121672576908,
    Int.negSucc 57999867193, Int.ofNat 75718929063, Int.ofNat 61414978667, Int.negSucc 54460286030, Int.negSucc 62103976226, Int.ofNat 5863781978, Int.ofNat 37343391245, Int.ofNat 20200235607,
    Int.ofNat 627327358, Int.negSucc 11443959386, Int.negSucc 11456019132, Int.negSucc 1063793505, Int.ofNat 1664178924, Int.ofNat 1474561387, Int.ofNat 1154021579, Int.ofNat 278681293,
    Int.ofNat 128315270, Int.ofNat 15698860, Int.ofNat 4765076, Int.ofNat 274947, Int.ofNat 54045, Int.ofNat 885, Int.ofNat 54, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3170354918467, Int.ofNat 6322803917849, Int.negSucc 6181744032368, Int.ofNat 5965333261704, Int.negSucc 5521282152633, Int.ofNat 4908178871317, Int.negSucc 3917268587679, Int.ofNat 2706350944636,
    Int.negSucc 1073894262038, Int.negSucc 609384057176, Int.ofNat 2451876542454, Int.negSucc 3852363453021, Int.ofNat 4855319112011, Int.negSucc 4884830597000, Int.ofNat 4116278858272, Int.negSucc 2402788560459,
    Int.ofNat 115707795222, Int.ofNat 2260196565828, Int.negSucc 4132686808150, Int.ofNat 4309898120570, Int.negSucc 2490144735823, Int.negSucc 949319866002, Int.ofNat 3617384288380, Int.negSucc 3402748450212,
    Int.ofNat 719997580106, Int.ofNat 1874324733087, Int.negSucc 1924340978303, Int.ofNat 327403114561, Int.ofNat 511627797641, Int.negSucc 306672629849, Int.ofNat 40923783706, Int.negSucc 205878739911,
    Int.ofNat 326679792048, Int.ofNat 246949348699, Int.negSucc 546646516540, Int.negSucc 64804676798, Int.ofNat 394957786792, Int.negSucc 61349625362, Int.negSucc 167157675450, Int.ofNat 29751433289,
    Int.ofNat 75142276505, Int.ofNat 34505967367, Int.negSucc 30300130554, Int.negSucc 45489560625, Int.negSucc 21960444439, Int.ofNat 15295598762, Int.ofNat 32750473131, Int.ofNat 18356196370,
    Int.negSucc 10425106523, Int.negSucc 16405004368, Int.negSucc 3900566072, Int.ofNat 364933746, Int.ofNat 1844517035, Int.ofNat 1718722427, Int.ofNat 479024952, Int.ofNat 236098405,
    Int.ofNat 31169409, Int.ofNat 9816197, Int.ofNat 593446, Int.ofNat 119623, Int.ofNat 1999, Int.ofNat 124, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 91170734354, Int.negSucc 40863959238, Int.negSucc 180716832845, Int.ofNat 674275724288, Int.negSucc 1239488046790, Int.ofNat 2016380190084, Int.negSucc 2801905007948, Int.ofNat 3623930394542,
    Int.negSucc 4280417482121, Int.ofNat 4651431013120, Int.negSucc 4604729458678, Int.ofNat 3941630362557, Int.negSucc 2766818299115, Int.ofNat 996282224445, Int.ofNat 889722334008, Int.negSucc 2711388645364,
    Int.ofNat 3783045147304, Int.negSucc 3799513948307, Int.ofNat 2507713791159, Int.negSucc 126123979573, Int.negSucc 2223944236015, Int.ofNat 3409781012952, Int.negSucc 2398507981450, Int.ofNat 2057585351,
    Int.ofNat 1772768571024, Int.negSucc 1775287506938, Int.ofNat 339410639647, Int.ofNat 511627797641, Int.negSucc 272019542463, Int.ofNat 100249220021, Int.negSucc 211930933024, Int.ofNat 350550570876,
    Int.ofNat 51322159904, Int.negSucc 627035489893, Int.ofNat 268561429442, Int.ofNat 435547993415, Int.negSucc 355127872130, Int.negSucc 158772813701, Int.ofNat 204095220992, Int.ofNat 46073543676,
    Int.negSucc 54790556690, Int.ofNat 6281246365, Int.ofNat 9989282100, Int.negSucc 49223738935, Int.negSucc 24803992056, Int.ofNat 38690332521, Int.ofNat 39139828971, Int.negSucc 4602756960,
    Int.negSucc 18925848057, Int.negSucc 7848804443, Int.negSucc 2400252550, Int.ofNat 1977721081, Int.ofNat 2367107662, Int.ofNat 778933345, Int.ofNat 412709568, Int.ofNat 58824935,
    Int.ofNat 19214919, Int.ofNat 1215509, Int.ofNat 251153, Int.ofNat 4284, Int.ofNat 270, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1889427612514, Int.negSucc 3842828525694, Int.ofNat 3830211537008, Int.negSucc 3916531401780, Int.ofNat 3873449107943, Int.negSucc 3841356111166, Int.ofNat 3584632366454, Int.negSucc 3207698952055,
    Int.ofNat 2522357902986, Int.negSucc 1618354650910, Int.ofNat 464434720877, Int.ofNat 825955862229, Int.negSucc 2017159876916, Int.ofNat 2990795382036, Int.negSucc 3299062881347, Int.ofNat 2998080691025,
    Int.negSucc 1788511484927, Int.ofNat 159650802766, Int.ofNat 1581475365436, Int.negSucc 2663071603687, Int.ofNat 2460122253711, Int.negSucc 1182071526582, Int.negSucc 719718255838, Int.ofNat 1675327352801,
    Int.negSucc 1353571694231, Int.ofNat 268963849944, Int.ofNat 538490888167, Int.negSucc 306672629849, Int.ofNat 100249220021, Int.negSucc 248656041425, Int.ofNat 274538377838, Int.ofNat 31898247250,
    Int.negSucc 528708011124, Int.ofNat 431273577397, Int.ofNat 328422234418, Int.negSucc 563756118057, Int.negSucc 67291729853, Int.ofNat 361846228892, Int.negSucc 16218254224, Int.negSucc 156115278892,
    Int.ofNat 47287668387, Int.ofNat 78745857273, Int.negSucc 67303454088, Int.negSucc 68145646123, Int.ofNat 33984873759, Int.ofNat 55082865180, Int.ofNat 6398157794, Int.negSucc 16236121859,
    Int.negSucc 12318634222, Int.negSucc 6961806936, Int.ofNat 1602288221, Int.ofNat 2982307981, Int.ofNat 1199015947, Int.ofNat 686210226, Int.ofNat 105635406, Int.ofNat 35773857,
    Int.ofNat 2364696, Int.ofNat 500663, Int.ofNat 8717, Int.ofNat 560, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 713050614319, Int.ofNat 1448469088169, Int.negSucc 1249408536091, Int.ofNat 1092238909992, Int.negSucc 694467189835, Int.ofNat 341243089453, Int.ofNat 260771261085, Int.negSucc 776920954111,
    Int.ofNat 1480955609531, Int.negSucc 1979654795896, Int.ofNat 2483771029425, Int.negSucc 2600755395265, Int.ofNat 2464877207085, Int.negSucc 1863347554668, Int.ofNat 904813331200, Int.ofNat 209010721047,
    Int.negSucc 1361609025164, Int.ofNat 1949287149371, Int.negSucc 2040005641461, Int.ofNat 1214968639373, Int.negSucc 76494124213, Int.negSucc 981427309760, Int.ofNat 1368063268646, Int.negSucc 797148923927,
    Int.ofNat 73412671739, Int.ofNat 419505088644, Int.negSucc 302645433968, Int.ofNat 40923783706, Int.negSucc 211930933024, Int.ofNat 274538377838, Int.ofNat 59271546029, Int.negSucc 400873470411,
    Int.ofNat 413256052850, Int.ofNat 126200180433, Int.negSucc 580140369621, Int.ofNat 107670708732, Int.ofNat 390496240690, Int.negSucc 118742251721, Int.negSucc 191191192844, Int.ofNat 93295896388,
    Int.ofNat 115483767030, Int.negSucc 74771010995, Int.negSucc 91435803578, Int.ofNat 19086993799, Int.ofNat 56414799484, Int.ofNat 20912226677, Int.negSucc 5822141118, Int.negSucc 16151415864,
    Int.negSucc 13322616124, Int.ofNat 390108839, Int.ofNat 3367334101, Int.ofNat 1748409395, Int.ofNat 1086591607, Int.ofNat 180668521, Int.ofNat 63401147, Int.ofNat 4373106,
    Int.ofNat 948444, Int.ofNat 16853, Int.ofNat 1102, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 708323947297, Int.ofNat 1457952250712, Int.negSucc 1513241135648, Int.ofNat 1632882060775, Int.negSucc 1759019546100, Int.ofNat 1890074594360, Int.negSucc 2006187851368, Int.ofNat 2021662541285,
    Int.negSucc 1987894003707, Int.ofNat 1724363415404, Int.negSucc 1398867077227, Int.ofNat 774427255846, Int.negSucc 173640275426, Int.negSucc 609352023852, Int.ofNat 1141704852330, Int.negSucc 1534764021704,
    Int.ofNat 1474506818180, Int.negSucc 1037519696580, Int.ofNat 357611182106, Int.ofNat 437209739336, Int.negSucc 834471669989, Int.ofNat 881581891788, Int.negSucc 468429547884, Int.negSucc 13347338816,
    Int.ofNat 167245821483, Int.negSucc 182305876905, Int.ofNat 101666305546, Int.negSucc 205878739911, Int.ofNat 350550570876, Int.ofNat 31898247250, Int.negSucc 400873470411, Int.ofNat 374463899013,
    Int.negSucc 34576463457, Int.negSucc 471814079395, Int.ofNat 312072700564, Int.ofNat 268218119353, Int.negSucc 255969196898, Int.negSucc 109792230729, Int.ofNat 151180283756, Int.ofNat 79788536395,
    Int.negSucc 78762512150, Int.negSucc 72658706586, Int.negSucc 262022091, Int.ofNat 35005937408, Int.ofNat 35229350721, Int.ofNat 13591571445, Int.negSucc 17773782993, Int.negSucc 21023659097,
    Int.negSucc 1980181282, Int.ofNat 3256529936, Int.ofNat 2417268555, Int.ofNat 1640694749, Int.ofNat 294550058, Int.ofNat 107045815, Int.ofNat 7693509, Int.ofNat 1708746,
    Int.ofNat 30989, Int.ofNat 2062, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 753056401187, Int.negSucc 1545921384480, Int.ofNat 1462003519894, Int.negSucc 1447471331345, Int.ofNat 1298774945442, Int.negSucc 1191200403208, Int.ofNat 940642320200, Int.negSucc 695905343038,
    Int.ofNat 328921496740, Int.ofNat 49215728642, Int.negSucc 461031065202, Int.ofNat 852156500720, Int.negSucc 1109885932135, Int.ofNat 1273244673059, Int.negSucc 1144313235472, Int.ofNat 896801450469,
    Int.negSucc 398198145238, Int.negSucc 87404892879, Int.ofNat 499806164840, Int.negSucc 730008645625, Int.ofNat 612282712087, Int.negSucc 441079415224, Int.ofNat 107026625521, Int.ofNat 59630921742,
    Int.negSucc 144825439958, Int.ofNat 338186488883, Int.negSucc 330751539859, Int.ofNat 326679792048, Int.ofNat 51322159904, Int.negSucc 528708011124, Int.ofNat 413256052850, Int.negSucc 34576463457,
    Int.negSucc 406575738732, Int.ofNat 451840304212, Int.ofNat 94594870413, Int.negSucc 395452114735, Int.ofNat 64987328119, Int.ofNat 222382988827, Int.negSucc 36533198610, Int.negSucc 89479146512,
    Int.negSucc 2662846279, Int.negSucc 15416981926, Int.negSucc 11969042534, Int.ofNat 44673797455, Int.ofNat 41327405282, Int.negSucc 15601043215, Int.negSucc 29149796484, Int.negSucc 5734359416,
    Int.ofNat 2358339293, Int.ofNat 3172168940, Int.ofNat 2365516284, Int.ofNat 458129525, Int.ofNat 172300896, Int.ofNat 12884502, Int.ofNat 2929867, Int.ofNat 54231,
    Int.ofNat 3673, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8328916191, Int.ofNat 46455211331, Int.ofNat 61959714507, Int.negSucc 108222733380, Int.ofNat 291147878997, Int.negSucc 401974207189, Int.ofNat 635385802872, Int.negSucc 774775508816,
    Int.ofNat 992590283016, Int.negSucc 1084356804838, Int.ofNat 1170543393421, Int.negSucc 1113150538868, Int.ofNat 949261517475, Int.negSucc 694096155141, Int.ofNat 281263200697, Int.ofNat 56948170795,
    Int.negSucc 493905868519, Int.ofNat 652841357684, Int.negSucc 784795489441, Int.ofNat 626643924173, Int.negSucc 372184901347, Int.ofNat 111667855116, Int.ofNat 259876396794, Int.negSucc 363750212527,
    Int.ofNat 538653244337, Int.negSucc 420291284779, Int.ofNat 87504217134, Int.ofNat 246949348699, Int.negSucc 627035489893, Int.ofNat 431273577397, Int.ofNat 126200180433, Int.negSucc 471814079395,
    Int.ofNat 451840304212, Int.ofNat 14169541595, Int.negSucc 485378987856, Int.ofNat 241148366398, Int.ofNat 293217561824, Int.negSucc 197593767360, Int.negSucc 111440461792, Int.ofNat 107579594717,
    Int.negSucc 19512780482, Int.negSucc 79922079272, Int.ofNat 45521428866, Int.ofNat 74668410202, Int.negSucc 8606897039, Int.negSucc 36525549811, Int.negSucc 10910002959, Int.ofNat 428688666,
    Int.ofNat 3957504289, Int.ofNat 3261216951, Int.ofNat 680283329, Int.ofNat 264559604, Int.ofNat 20553121, Int.ofNat 4784061, Int.ofNat 90386, Int.ofNat 6233,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 535703510044, Int.ofNat 1048457662935, Int.negSucc 1090182567844, Int.ofNat 1073598478043, Int.negSucc 1124674713480, Int.ofNat 1080769894363, Int.negSucc 1109764838751, Int.ofNat 988058634787,
    Int.negSucc 948101349348, Int.ofNat 701710466793, Int.negSucc 556050387502, Int.ofNat 188310872883, Int.ofNat 42513623113, Int.negSucc 422443361838, Int.ofNat 626005532806, Int.negSucc 808570501807,
    Int.ofNat 830831552720, Int.negSucc 652072980551, Int.ofNat 451777536737, Int.negSucc 13369203147, Int.negSucc 237427801857, Int.ofNat 552159767571, Int.negSucc 606100475944, Int.ofNat 459615094303,
    Int.negSucc 222569414304, Int.negSucc 257330227024, Int.ofNat 516130802632, Int.negSucc 546646516540, Int.ofNat 268561429442, Int.ofNat 328422234418, Int.negSucc 580140369621, Int.ofNat 312072700564,
    Int.ofNat 94594870413, Int.negSucc 485378987856, Int.ofNat 314897847428, Int.ofNat 338653203534, Int.negSucc 337192961160, Int.negSucc 138528221424, Int.ofNat 228485773720, Int.negSucc 11694185403,
    Int.negSucc 157351727321, Int.ofNat 36927625597, Int.ofNat 109494913481, Int.ofNat 3133454318, Int.negSucc 42068064727, Int.negSucc 17289987556, Int.negSucc 2639147141, Int.ofNat 4704528651,
    Int.ofNat 4305702489, Int.ofNat 965060947, Int.ofNat 387722435, Int.ofNat 31245272, Int.ofNat 7443341, Int.ofNat 143554, Int.ofNat 10083, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 266424578096, Int.negSucc 591913412359, Int.ofNat 489353571343, Int.negSucc 499133717253, Int.ofNat 352104917718, Int.negSucc 300587059027, Int.ofNat 110021998606, Int.ofNat 10447153997,
    Int.negSucc 224389430954, Int.ofNat 396724606577, Int.negSucc 575015225873, Int.ofNat 736956403036, Int.negSucc 781208814235, Int.ofNat 831959608671, Int.negSucc 656474139227, Int.ofNat 521220482601,
    Int.negSucc 161348635850, Int.negSucc 105266674282, Int.ofNat 421644978988, Int.negSucc 606670892258, Int.ofNat 589214348874, Int.negSucc 485230760072, Int.ofNat 116852810836, Int.ofNat 203208748158,
    Int.negSucc 477019294210, Int.ofNat 584341010253, Int.negSucc 290832469156, Int.negSucc 64804676798, Int.ofNat 435547993415, Int.negSucc 563756118057, Int.ofNat 107670708732, Int.ofNat 268218119353,
    Int.negSucc 395452114735, Int.ofNat 241148366398, Int.ofNat 338653203534, Int.negSucc 392311276230, Int.negSucc 157453783971, Int.ofNat 322219124151, Int.ofNat 2042623068, Int.negSucc 228791560037,
    Int.ofNat 21815758868, Int.ofNat 141365378955, Int.ofNat 18164242593, Int.negSucc 45172084195, Int.negSucc 24388647579, Int.negSucc 6734812079, Int.ofNat 5346813368, Int.ofNat 5452622442,
    Int.ofNat 1308714665, Int.ofNat 542618546, Int.ofNat 45288670, Int.ofNat 11040208, Int.ofNat 217382, Int.ofNat 15556, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 251732464044, Int.negSucc 473887806806, Int.ofNat 533462096501, Int.negSucc 527635814242, Int.ofNat 612608545999, Int.negSucc 613810539420, Int.ofNat 704601403896, Int.negSucc 683998513021,
    Int.ofNat 741862505688, Int.negSucc 661834291223, Int.ofNat 634760900101, Int.negSucc 467759635542, Int.ofNat 319606306216, Int.negSucc 86619236816, Int.negSucc 150842282368, Int.ofNat 346722339406,
    Int.negSucc 539609102962, Int.ofNat 548207991176, Int.negSucc 523175109327, Int.ofNat 295311215062, Int.negSucc 24907570531, Int.negSucc 235109462492, Int.ofNat 489144196240, Int.negSucc 444103326419,
    Int.ofNat 333248467918, Int.ofNat 3331328051, Int.negSucc 357719160707, Int.ofNat 394957786792, Int.negSucc 355127872130, Int.negSucc 67291729853, Int.ofNat 390496240690, Int.negSucc 255969196898,
    Int.ofNat 64987328119, Int.ofNat 293217561824, Int.negSucc 337192961160, Int.negSucc 157453783971, Int.ofNat 357489372544, Int.ofNat 12346758207, Int.negSucc 279024066979, Int.ofNat 6050936468,
    Int.ofNat 166535594296, Int.ofNat 33810477557, Int.negSucc 45952972476, Int.negSucc 31502619077, Int.negSucc 11492961908, Int.ofNat 5837593180, Int.ofNat 6633900863, Int.ofNat 1697433872,
    Int.ofNat 725491316, Int.ofNat 62613808, Int.ofNat 15617598, Int.ofNat 313996, Int.ofNat 22902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 246906248586, Int.ofNat 487984650462, Int.negSucc 478110562496, Int.ofNat 450623676718, Int.negSucc 423467608880, Int.ofNat 361761517831, Int.negSucc 311105843002, Int.ofNat 202075677502,
    Int.negSucc 124650432862, Int.negSucc 31681815773, Int.ofNat 123653534579, Int.negSucc 294458631496, Int.ofNat 362212381939, Int.negSucc 470821098179, Int.ofNat 457832771059, Int.negSucc 411819886824,
    Int.ofNat 291994080632, Int.negSucc 70465275995, Int.negSucc 84148573238, Int.ofNat 337414970722, Int.negSucc 365542870725, Int.ofNat 396000840108, Int.negSucc 225137148316, Int.negSucc 40801957041,
    Int.ofNat 194132687496, Int.negSucc 410652374968, Int.ofNat 251419550638, Int.negSucc 61349625362, Int.negSucc 158772813701, Int.ofNat 361846228892, Int.negSucc 118742251721, Int.negSucc 109792230729,
    Int.ofNat 222382988827, Int.negSucc 197593767360, Int.negSucc 138528221424, Int.ofNat 322219124151, Int.ofNat 12346758207, Int.negSucc 297091249439, Int.negSucc 3921839631, Int.ofNat 182494281140,
    Int.ofNat 46799345849, Int.negSucc 45209947967, Int.negSucc 37818411665, Int.negSucc 16321842789, Int.ofNat 6162435176, Int.ofNat 7766678138, Int.ofNat 2106688692, Int.ofNat 927032150,
    Int.ofNat 82599617, Int.ofNat 21078672, Int.ofNat 432806, Int.ofNat 32187, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 69625519460, Int.ofNat 107083776208, Int.negSucc 157715917757, Int.ofNat 146293947021, Int.negSucc 209366423706, Int.ofNat 217666528079, Int.negSucc 280127944803, Int.ofNat 301551512004,
    Int.negSucc 339265900710, Int.ofNat 358970908259, Int.negSucc 337513318073, Int.ofNat 334665578304, Int.negSucc 224177966057, Int.ofNat 185531101449, Int.ofNat 5089490497, Int.negSucc 62346430314,
    Int.ofNat 249773434578, Int.negSucc 270455431954, Int.ofNat 315245397816, Int.negSucc 252667153728, Int.ofNat 83476287832, Int.ofNat 12272048419, Int.negSucc 245478689875, Int.ofNat 230374235539,
    Int.negSucc 236937593051, Int.ofNat 88115885502, Int.ofNat 139365521424, Int.negSucc 167157675450, Int.ofNat 204095220992, Int.negSucc 16218254224, Int.negSucc 191191192844, Int.ofNat 151180283756,
    Int.negSucc 36533198610, Int.negSucc 111440461792, Int.ofNat 228485773720, Int.ofNat 2042623068, Int.negSucc 279024066979, Int.negSucc 3921839631, Int.ofNat 187940791743, Int.ofNat 54171035514,
    Int.negSucc 44090817628, Int.negSucc 42551888980, Int.negSucc 20503927438, Int.ofNat 6341365414, Int.ofNat 8763294326, Int.ofNat 2502868293, Int.ofNat 1132446482, Int.ofNat 104002047,
    Int.ofNat 27152177, Int.ofNat 569481, Int.ofNat 43199, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 134745554981, Int.negSucc 213680745294, Int.ofNat 266882682955, Int.negSucc 203616065299, Int.ofNat 254571911165, Int.negSucc 176026042503, Int.ofNat 220165721858, Int.negSucc 118958940281,
    Int.ofNat 148091699345, Int.negSucc 24282022415, Int.ofNat 31293280753, Int.ofNat 97063493650, Int.negSucc 110046794770, Int.ofNat 199345313288, Int.negSucc 214977672298, Int.ofNat 208046104846,
    Int.negSucc 202264798262, Int.ofNat 75883818300, Int.negSucc 46595541427, Int.negSucc 126123249244, Int.ofNat 137841613354, Int.negSucc 199251024315, Int.ofNat 151584811255, Int.negSucc 26690579680,
    Int.negSucc 31109700063, Int.ofNat 161328359034, Int.negSucc 121672576908, Int.ofNat 29751433289, Int.ofNat 46073543676, Int.negSucc 156115278892, Int.ofNat 93295896388, Int.ofNat 79788536395,
    Int.negSucc 89479146512, Int.ofNat 107579594717, Int.negSucc 11694185403, Int.negSucc 228791560037, Int.ofNat 6050936468, Int.ofNat 182494281140, Int.ofNat 54171035514, Int.negSucc 43587799785,
    Int.negSucc 45087432420, Int.negSucc 23348927791, Int.ofNat 6418342310, Int.ofNat 9542213654, Int.ofNat 2847369481, Int.ofNat 1322851069, Int.ofNat 125016576, Int.ofNat 33389946,
    Int.ofNat 715502, Int.ofNat 55383, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 15621733568, Int.ofNat 5355122913, Int.ofNat 38545342133, Int.negSucc 13746086245, Int.ofNat 59636298556, Int.negSucc 50701748514, Int.ofNat 90808219642, Int.negSucc 100003756278,
    Int.ofNat 122284073884, Int.negSucc 147155572309, Int.ofNat 135734194583, Int.negSucc 166449234915, Int.ofNat 108237947766, Int.negSucc 129261531135, Int.ofNat 29327409839, Int.negSucc 29292957819,
    Int.negSucc 72372138878, Int.ofNat 86668157254, Int.negSucc 122436581863, Int.ofNat 125914374508, Int.negSucc 59122873555, Int.ofNat 37795130235, Int.ofNat 60423916522, Int.negSucc 79412109739,
    Int.ofNat 68593182360, Int.negSucc 53162202376, Int.negSucc 57999867193, Int.ofNat 75142276505, Int.negSucc 54790556690, Int.ofNat 47287668387, Int.ofNat 115483767030, Int.negSucc 78762512150,
    Int.negSucc 2662846279, Int.negSucc 19512780482, Int.negSucc 157351727321, Int.ofNat 21815758868, Int.ofNat 166535594296, Int.ofNat 46799345849, Int.negSucc 44090817628, Int.negSucc 45087432420,
    Int.negSucc 24357917434, Int.ofNat 6441408934, Int.ofNat 10037846761, Int.ofNat 3102576104, Int.ofNat 1477950217, Int.ofNat 143495775, Int.ofNat 39207703, Int.ofNat 858603,
    Int.ofNat 67845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57278790642, Int.ofNat 78394254613, Int.negSucc 115141500220, Int.ofNat 77596686996, Int.negSucc 114984711525, Int.ofNat 73349326188, Int.negSucc 108514329901, Int.ofNat 60903083957,
    Int.negSucc 87667380806, Int.ofNat 35496291802, Int.negSucc 45881369670, Int.negSucc 2922858412, Int.ofNat 13912217827, Int.negSucc 43456341872, Int.ofNat 70646822890, Int.negSucc 63152691734,
    Int.ofNat 87637989424, Int.negSucc 41914871076, Int.ofNat 40618274691, Int.ofNat 7168768247, Int.negSucc 38396875191, Int.ofNat 28457147261, Int.negSucc 61519261426, Int.negSucc 12483160831,
    Int.ofNat 12640145542, Int.negSucc 41220520251, Int.ofNat 75718929063, Int.ofNat 34505967367, Int.ofNat 6281246365, Int.ofNat 78745857273, Int.negSucc 74771010995, Int.negSucc 72658706586,
    Int.negSucc 15416981926, Int.negSucc 79922079272, Int.ofNat 36927625597, Int.ofNat 141365378955, Int.ofNat 33810477557, Int.negSucc 45209947967, Int.negSucc 42551888980, Int.negSucc 23348927791,
    Int.ofNat 6441408934, Int.ofNat 10207915325, Int.ofNat 3238501519, Int.ofNat 1579519194, Int.ofNat 157296455, Int.ofNat 43968835, Int.ofNat 984252, Int.ofNat 79428,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12086374846, Int.negSucc 18585553464, Int.ofNat 22195205976, Int.negSucc 11603307415, Int.ofNat 16100850268, Int.ofNat 2355380806, Int.ofNat 5758897732, Int.ofNat 22099802703,
    Int.negSucc 7925735909, Int.ofNat 43202922864, Int.negSucc 21784321295, Int.ofNat 56417773031, Int.negSucc 30251454056, Int.ofNat 49670684831, Int.negSucc 28354757613, Int.ofNat 17149564039,
    Int.negSucc 17950223443, Int.negSucc 26732331217, Int.negSucc 10634958959, Int.negSucc 44592001555, Int.negSucc 15481696575, Int.negSucc 7348576223, Int.negSucc 15873930378, Int.ofNat 52785093987,
    Int.ofNat 19500193352, Int.ofNat 50287002598, Int.ofNat 61414978667, Int.negSucc 30300130554, Int.ofNat 9989282100, Int.negSucc 67303454088, Int.negSucc 91435803578, Int.negSucc 262022091,
    Int.negSucc 11969042534, Int.ofNat 45521428866, Int.ofNat 109494913481, Int.ofNat 18164242593, Int.negSucc 45952972476, Int.negSucc 37818411665, Int.negSucc 20503927438, Int.ofNat 6418342310,
    Int.ofNat 10037846761, Int.ofNat 3238501519, Int.ofNat 1614888633, Int.ofNat 164682903, Int.ofNat 47096473, Int.ofNat 1077990, Int.ofNat 88884, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15623132735, Int.negSucc 4662581475, Int.ofNat 31485666808, Int.negSucc 7724292921, Int.ofNat 31581514812, Int.negSucc 13523075113, Int.ofNat 29696623376, Int.negSucc 21204717898,
    Int.ofNat 23124000038, Int.negSucc 29177106664, Int.ofNat 9621001031, Int.negSucc 35251910770, Int.negSucc 9702590873, Int.negSucc 37328553365, Int.negSucc 26916539485, Int.negSucc 34019996058,
    Int.negSucc 27551985626, Int.negSucc 23841864704, Int.negSucc 1054289429, Int.negSucc 3545072797, Int.ofNat 39814318005, Int.ofNat 27672679654, Int.ofNat 53281381702, Int.ofNat 52113065112,
    Int.ofNat 8268485612, Int.ofNat 29196319078, Int.negSucc 54460286030, Int.negSucc 45489560625, Int.negSucc 49223738935, Int.negSucc 68145646123, Int.ofNat 19086993799, Int.ofNat 35005937408,
    Int.ofNat 44673797455, Int.ofNat 74668410202, Int.ofNat 3133454318, Int.negSucc 45172084195, Int.negSucc 31502619077, Int.negSucc 16321842789, Int.ofNat 6341365414, Int.ofNat 9542213654,
    Int.ofNat 3102576104, Int.ofNat 1579519194, Int.ofNat 164682903, Int.ofNat 48187317, Int.ofNat 1128129, Int.ofNat 95085, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21319982996, Int.negSucc 8291295933, Int.negSucc 43631590107, Int.negSucc 10229486020, Int.negSucc 46236058291, Int.negSucc 13854685542, Int.negSucc 49292875559, Int.negSucc 18274883516,
    Int.negSucc 50777325531, Int.negSucc 21311405724, Int.negSucc 47905978948, Int.negSucc 19119904416, Int.negSucc 37692756691, Int.negSucc 7267760577, Int.negSucc 18192760168, Int.ofNat 15327951769,
    Int.ofNat 9403504568, Int.ofNat 40291253280, Int.ofNat 37851821706, Int.ofNat 47900110009, Int.ofNat 51636471197, Int.ofNat 20226839917, Int.ofNat 31895913924, Int.negSucc 31369450875,
    Int.negSucc 21558976624, Int.negSucc 57606484627, Int.negSucc 62103976226, Int.negSucc 21960444439, Int.negSucc 24803992056, Int.ofNat 33984873759, Int.ofNat 56414799484, Int.ofNat 35229350721,
    Int.ofNat 41327405282, Int.negSucc 8606897039, Int.negSucc 42068064727, Int.negSucc 24388647579, Int.negSucc 11492961908, Int.ofNat 6162435176, Int.ofNat 8763294326, Int.ofNat 2847369481,
    Int.ofNat 1477950217, Int.ofNat 157296455, Int.ofNat 47096473, Int.ofNat 1128129, Int.ofNat 97246, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6009132365, Int.negSucc 48294042538, Int.negSucc 11154515100, Int.negSucc 45923159621, Int.negSucc 8295679935, Int.negSucc 40423067068, Int.negSucc 2718161760, Int.negSucc 30535546292,
    Int.ofNat 6423127890, Int.negSucc 15139412260, Int.ofNat 19263606789, Int.ofNat 5600978258, Int.ofNat 33755269869, Int.ofNat 28671434864, Int.ofNat 44098556460, Int.ofNat 46929047169,
    Int.ofNat 41097093529, Int.ofNat 49789073771, Int.ofNat 17545138129, Int.ofNat 28377273391, Int.negSucc 21066876197, Int.negSucc 13688487966, Int.negSucc 49911199883, Int.negSucc 50148464633,
    Int.negSucc 39832742931, Int.negSucc 42162880221, Int.ofNat 5863781978, Int.ofNat 15295598762, Int.ofNat 38690332521, Int.ofNat 55082865180, Int.ofNat 20912226677, Int.ofNat 13591571445,
    Int.negSucc 15601043215, Int.negSucc 36525549811, Int.negSucc 17289987556, Int.negSucc 6734812079, Int.ofNat 5837593180, Int.ofNat 7766678138, Int.ofNat 2502868293, Int.ofNat 1322851069,
    Int.ofNat 143495775, Int.ofNat 43968835, Int.ofNat 1077990, Int.ofNat 95085, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3845061126, Int.ofNat 30577437446, Int.ofNat 9713275527, Int.ofNat 32653041462, Int.ofNat 15639982930, Int.ofNat 36342978027, Int.ofNat 24863530260, Int.ofNat 40490549956,
    Int.ofNat 35825928396, Int.ofNat 42890988772, Int.ofNat 45425778387, Int.ofNat 40164171816, Int.ofNat 48821455581, Int.ofNat 28535923776, Int.ofNat 40492422241, Int.ofNat 6323562977,
    Int.ofNat 17447329384, Int.negSucc 22052158072, Int.negSucc 15677679241, Int.negSucc 43549397606, Int.negSucc 43011491858, Int.negSucc 41582425126, Int.negSucc 42681311077, Int.negSucc 11650730751,
    Int.negSucc 6586005850, Int.ofNat 24647260210, Int.ofNat 37343391245, Int.ofNat 32750473131, Int.ofNat 39139828971, Int.ofNat 6398157794, Int.negSucc 5822141118, Int.negSucc 17773782993,
    Int.negSucc 29149796484, Int.negSucc 10910002959, Int.negSucc 2639147141, Int.ofNat 5346813368, Int.ofNat 6633900863, Int.ofNat 2106688692, Int.ofNat 1132446482, Int.ofNat 125016576,
    Int.ofNat 39207703, Int.ofNat 984252, Int.ofNat 88884, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18647536655, Int.ofNat 44771008113, Int.ofNat 36584377252, Int.ofNat 44953020559, Int.ofNat 34138590570, Int.ofNat 44433568364, Int.ofNat 29079889689, Int.ofNat 41503070032,
    Int.ofNat 20225651082, Int.ofNat 33926487692, Int.ofNat 6720248792, Int.ofNat 19801082886, Int.negSucc 10819680947, Int.negSucc 800529263, Int.negSucc 28884914737, Int.negSucc 23742570922,
    Int.negSucc 40483104490, Int.negSucc 39843302511, Int.negSucc 37392251790, Int.negSucc 37799325574, Int.negSucc 16542839491, Int.negSucc 12965234827, Int.ofNat 12673251991, Int.ofNat 22042145819,
    Int.ofNat 29738406412, Int.ofNat 38667210435, Int.ofNat 20200235607, Int.ofNat 18356196370, Int.negSucc 4602756960, Int.negSucc 16236121859, Int.negSucc 16151415864, Int.negSucc 21023659097,
    Int.negSucc 5734359416, Int.ofNat 428688666, Int.ofNat 4704528651, Int.ofNat 5452622442, Int.ofNat 1697433872, Int.ofNat 927032150, Int.ofNat 104002047, Int.ofNat 33389946,
    Int.ofNat 858603, Int.ofNat 79428, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 7720106254, Int.negSucc 2825277287, Int.ofNat 13990567992, Int.negSucc 5664283223, Int.ofNat 9536419643, Int.negSucc 11208810253, Int.ofNat 1907959991, Int.negSucc 18959337833,
    Int.negSucc 8686492847, Int.negSucc 27637223185, Int.negSucc 20963624201, Int.negSucc 34779164347, Int.negSucc 31868192004, Int.negSucc 36776844538, Int.negSucc 36527289045, Int.negSucc 30017431581,
    Int.negSucc 29848569657, Int.negSucc 13506859432, Int.negSucc 10340628350, Int.ofNat 8025464395, Int.ofNat 15348621397, Int.ofNat 23805970097, Int.ofNat 32107183940, Int.ofNat 23221541326,
    Int.ofNat 25971412356, Int.ofNat 6715499097, Int.ofNat 627327358, Int.negSucc 10425106523, Int.negSucc 18925848057, Int.negSucc 12318634222, Int.negSucc 13322616124, Int.negSucc 1980181282,
    Int.ofNat 2358339293, Int.ofNat 3957504289, Int.ofNat 4305702489, Int.ofNat 1308714665, Int.ofNat 725491316, Int.ofNat 82599617, Int.ofNat 27152177, Int.ofNat 715502,
    Int.ofNat 67845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15591779438, Int.negSucc 24811928690, Int.negSucc 31551765208, Int.negSucc 26313353037, Int.negSucc 32395733786, Int.negSucc 28799644288, Int.negSucc 32924330954, Int.negSucc 31144606582,
    Int.negSucc 31841661024, Int.negSucc 31551546191, Int.negSucc 27561068788, Int.negSucc 27782485710, Int.negSucc 18810401709, Int.negSucc 18003349106, Int.negSucc 5709784598, Int.negSucc 2370668879,
    Int.ofNat 9048611954, Int.ofNat 15237943529, Int.ofNat 20027278418, Int.ofNat 27099831684, Int.ofNat 21330374193, Int.ofNat 25340050985, Int.ofNat 11398134672, Int.ofNat 9237057295,
    Int.negSucc 3273678045, Int.negSucc 9993432760, Int.negSucc 11443959386, Int.negSucc 16405004368, Int.negSucc 7848804443, Int.negSucc 6961806936, Int.ofNat 390108839, Int.ofNat 3256529936,
    Int.ofNat 3172168940, Int.ofNat 3261216951, Int.ofNat 965060947, Int.ofNat 542618546, Int.ofNat 62613808, Int.ofNat 21078672, Int.ofNat 569481, Int.ofNat 55383,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11678501761, Int.negSucc 20867387477, Int.negSucc 22794328522, Int.negSucc 19449103342, Int.negSucc 20920648176, Int.negSucc 16389062494, Int.negSucc 17242565409, Int.negSucc 11380648321,
    Int.negSucc 11178997951, Int.negSucc 4331776569, Int.negSucc 2495227845, Int.ofNat 4201079911, Int.ofNat 8063282461, Int.ofNat 12602404573, Int.ofNat 18187091748, Int.ofNat 18193330493,
    Int.ofNat 24077805845, Int.ofNat 18137532139, Int.ofNat 21950067183, Int.ofNat 11386079813, Int.ofNat 11037158683, Int.ofNat 630744549, Int.negSucc 3758574731, Int.negSucc 8035798810,
    Int.negSucc 13290838175, Int.negSucc 9298252330, Int.negSucc 11456019132, Int.negSucc 3900566072, Int.negSucc 2400252550, Int.ofNat 1602288221, Int.ofNat 3367334101, Int.ofNat 2417268555,
    Int.ofNat 2365516284, Int.ofNat 680283329, Int.ofNat 387722435, Int.ofNat 45288670, Int.ofNat 15617598, Int.ofNat 432806, Int.ofNat 43199, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1615336174, Int.ofNat 3321821348, Int.ofNat 3905338171, Int.ofNat 4914652726, Int.ofNat 5854776813, Int.ofNat 7981183373, Int.ofNat 8812453817, Int.ofNat 12166589550,
    Int.ofNat 12213787428, Int.ofNat 16691621062, Int.ofNat 15103213614, Int.ofNat 20210742960, Int.ofNat 16195117713, Int.ofNat 20934378918, Int.ofNat 14257807975, Int.ofNat 17265044775,
    Int.ofNat 8874242097, Int.ofNat 8979888642, Int.ofNat 1273244179, Int.negSucc 1618348577, Int.negSucc 5557963966, Int.negSucc 9887885718, Int.negSucc 8298554783, Int.negSucc 11485254538,
    Int.negSucc 5903789544, Int.negSucc 6323794675, Int.negSucc 1063793505, Int.ofNat 364933746, Int.ofNat 1977721081, Int.ofNat 2982307981, Int.ofNat 1748409395, Int.ofNat 1640694749,
    Int.ofNat 458129525, Int.ofNat 264559604, Int.ofNat 31245272, Int.ofNat 11040208, Int.ofNat 313996, Int.ofNat 32187, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8830436682, Int.ofNat 13540569501, Int.ofNat 17822871624, Int.ofNat 13691353579, Int.ofNat 18177617574, Int.ofNat 13779242938, Int.ofNat 18333387093, Int.ofNat 13400496562,
    Int.ofNat 17668077933, Int.ofNat 12041638483, Int.ofNat 15452293834, Int.ofNat 9263544372, Int.ofNat 11138735285, Int.ofNat 5002189444, Int.ofNat 4820231657, Int.negSucc 110793489,
    Int.negSucc 2331129331, Int.negSucc 4665461614, Int.negSucc 8078271604, Int.negSucc 6950321000, Int.negSucc 10050161025, Int.negSucc 6024976004, Int.negSucc 7461566088, Int.negSucc 2725667194,
    Int.negSucc 2322735964, Int.ofNat 575339588, Int.ofNat 1664178924, Int.ofNat 1844517035, Int.ofNat 2367107662, Int.ofNat 1199015947, Int.ofNat 1086591607, Int.ofNat 294550058,
    Int.ofNat 172300896, Int.ofNat 20553121, Int.ofNat 7443341, Int.ofNat 217382, Int.ofNat 22902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4045333364, Int.ofNat 11745730814, Int.ofNat 7825724197, Int.ofNat 11063582528, Int.ofNat 6997338488, Int.ofNat 9601186373, Int.ofNat 5529985225, Int.ofNat 7224292933,
    Int.ofNat 3381209909, Int.ofNat 3889312930, Int.ofNat 657124238, Int.negSucc 180624723, Int.negSucc 2270753640, Int.negSucc 4339635595, Int.negSucc 4733271492, Int.negSucc 7526339984,
    Int.negSucc 5928429310, Int.negSucc 8599605368, Int.negSucc 5327460713, Int.negSucc 7015098572, Int.negSucc 3152066975, Int.negSucc 3478031589, Int.negSucc 500188505, Int.ofNat 132970089,
    Int.ofNat 1248391820, Int.ofNat 1968988294, Int.ofNat 1474561387, Int.ofNat 1718722427, Int.ofNat 778933345, Int.ofNat 686210226, Int.ofNat 180668521, Int.ofNat 107045815,
    Int.ofNat 12884502, Int.ofNat 4784061, Int.ofNat 143554, Int.ofNat 15556, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35224440, Int.negSucc 501384643, Int.negSucc 254057936, Int.negSucc 943460615, Int.negSucc 1199131485, Int.negSucc 1774701641, Int.negSucc 2662504954, Int.negSucc 2868802257,
    Int.negSucc 4426164590, Int.negSucc 4000199359, Int.negSucc 6118375732, Int.negSucc 4843503588, Int.negSucc 7230229396, Int.negSucc 5037306415, Int.negSucc 7243720671, Int.negSucc 4333684444,
    Int.negSucc 5886320918, Int.negSucc 2791853637, Int.negSucc 3412779370, Int.negSucc 882117415, Int.negSucc 676933519, Int.ofNat 667860133, Int.ofNat 1237665227, Int.ofNat 1303670078,
    Int.ofNat 1731804238, Int.ofNat 1054819072, Int.ofNat 1154021579, Int.ofNat 479024952, Int.ofNat 412709568, Int.ofNat 105635406, Int.ofNat 63401147, Int.ofNat 7693509,
    Int.ofNat 2929867, Int.ofNat 90386, Int.ofNat 10083, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2031120522, Int.negSucc 5777637391, Int.negSucc 4110327040, Int.negSucc 5947741349, Int.negSucc 4224415358, Int.negSucc 6203247091, Int.negSucc 4316920319, Int.negSucc 6381081403,
    Int.negSucc 4255720529, Int.negSucc 6263953916, Int.negSucc 3896718595, Int.negSucc 5638815440, Int.negSucc 3142866362, Int.negSucc 4395676275, Int.negSucc 2019301034, Int.negSucc 2639700874,
    Int.negSucc 724750336, Int.negSucc 742473392, Int.ofNat 401747953, Int.ofNat 760463320, Int.ofNat 1032872407, Int.ofNat 1445222331, Int.ofNat 1060435904, Int.ofNat 1293122549,
    Int.ofNat 688477055, Int.ofNat 720977751, Int.ofNat 278681293, Int.ofNat 236098405, Int.ofNat 58824935, Int.ofNat 35773857, Int.ofNat 4373106, Int.ofNat 1708746,
    Int.ofNat 54231, Int.ofNat 6233, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r1_e0_M : List (List Int) := bx_LHA_4_r1_e0_p0 ++ bx_LHA_4_r1_e0_p1 ++ bx_LHA_4_r1_e0_p2 ++ bx_LHA_4_r1_e0_p3 ++ bx_LHA_4_r1_e0_p4 ++ bx_LHA_4_r1_e0_p5 ++ bx_LHA_4_r1_e0_p6
private def bx_LHA_4_r1_e0 : List (List Int) × Nat := (bx_LHA_4_r1_e0_M, 3208543928785495)
private def bx_LHA_4_r1 : List (List (List Int) × Nat) := [bx_LHA_4_r1_e0]

private def bx_LHA_4_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 8145204617041305194, Int.ofNat 17498654636158577342, Int.negSucc 18451139285337428398, Int.ofNat 14612412532146921917, Int.negSucc 5600797621125551761, Int.negSucc 3706027418520691121, Int.ofNat 7997246887059249598, Int.negSucc 6335261231846946808,
    Int.ofNat 1993680241523178390, Int.ofNat 1316873398903305720, Int.negSucc 2264991871622952647, Int.ofNat 1676076472462628922, Int.negSucc 808293180760816810, Int.ofNat 270974671620410740, Int.negSucc 64064430028950775, Int.ofNat 11842276530562880,
    Int.negSucc 2517973393718491, Int.ofNat 530815976815574, Int.ofNat 148013329569532, Int.negSucc 197299980739275, Int.ofNat 14323436630841, Int.ofNat 77787289901122, Int.negSucc 30908452580028, Int.negSucc 23975866686002,
    Int.ofNat 21066954394606, Int.ofNat 3088766233351, Int.negSucc 11000137544001, Int.ofNat 2888277472363, Int.ofNat 4754901005875, Int.negSucc 3302695197044, Int.negSucc 1491823848220, Int.ofNat 2419549173267,
    Int.negSucc 123595631184, Int.negSucc 1439417816329, Int.ofNat 711635810796, Int.ofNat 640825802758, Int.negSucc 680755558389, Int.negSucc 162169257974, Int.ofNat 420258163635, Int.negSucc 15566296153,
    Int.negSucc 185735240909, Int.ofNat 41096575224, Int.ofNat 68028279878, Int.negSucc 38059959075, Int.negSucc 29819633533, Int.ofNat 22084156752, Int.ofNat 24585148320, Int.ofNat 1369922275,
    Int.negSucc 23880702038, Int.negSucc 11421919162, Int.ofNat 11068750791, Int.ofNat 9669078515, Int.ofNat 1769839884, Int.negSucc 2927352420, Int.negSucc 3802737965, Int.negSucc 1534529643,
    Int.ofNat 908465691, Int.ofNat 718974066, Int.ofNat 449573253, Int.ofNat 198224686, Int.negSucc 97076079, Int.negSucc 19752657, Int.negSucc 53940680, Int.negSucc 10826289,
    Int.negSucc 8726856, Int.negSucc 1460839, Int.negSucc 739792, Int.negSucc 102317, Int.negSucc 37594, Int.negSucc 4281, Int.negSucc 1208, Int.negSucc 112,
    Int.negSucc 25, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 17498654636158577342, Int.negSucc 36531161543596814173, Int.ofNat 36477243292650341794, Int.negSucc 27206258802927208475, Int.ofNat 8913437643663801945, Int.ofNat 8817230950686462668, Int.negSucc 16252590586395230285, Int.ofNat 12256937661831844411,
    Int.negSucc 3507501704787792279, Int.negSucc 2876546670080632737, Int.ofNat 4551971849452903734, Int.negSucc 3287009812199286649, Int.ofNat 1557718115972355383, Int.negSucc 512850560221198101, Int.ofNat 118623135577584017, Int.negSucc 21550848597110360,
    Int.ofNat 4664352218382200, Int.negSucc 980106953869580, Int.negSucc 317043648859771, Int.ofNat 391374175093115, Int.negSucc 21824159926494, Int.negSucc 156725590650212, Int.ofNat 59594955325368, Int.ofNat 48979912887595,
    Int.negSucc 41464649248761, Int.negSucc 6862969771444, Int.ofNat 21979611077322, Int.negSucc 5370525529217, Int.negSucc 9724900778700, Int.ofNat 6556427874575, Int.ofNat 3122438579168, Int.negSucc 4936712679583,
    Int.ofNat 263128520726, Int.ofNat 2886267869077, Int.negSucc 1502572864095, Int.negSucc 1212147385531, Int.ofNat 1367777803658, Int.ofNat 246705116344, Int.negSucc 756727713472, Int.ofNat 93721408517,
    Int.ofNat 283034279638, Int.negSucc 91346942786, Int.negSucc 70238725584, Int.ofNat 22331408244, Int.negSucc 23235364464, Int.ofNat 14737521504, Int.ofNat 56775683526, Int.negSucc 10986195682,
    Int.negSucc 38659829906, Int.negSucc 16204981359, Int.ofNat 10931744078, Int.ofNat 23447876789, Int.ofNat 6071287947, Int.negSucc 8981051099, Int.negSucc 7290554516, Int.negSucc 1558103128,
    Int.ofNat 468199862, Int.ofNat 1954385330, Int.ofNat 1002856636, Int.ofNat 86070493, Int.ofNat 58755116, Int.negSucc 186412821, Int.negSucc 40095323, Int.negSucc 47404427,
    Int.negSucc 8703992, Int.negSucc 5385031, Int.negSucc 818769, Int.negSucc 348744, Int.negSucc 43727, Int.negSucc 13981, Int.negSucc 1439, Int.negSucc 359,
    Int.negSucc 30, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 18451139285337428398, Int.ofNat 36477243292650341794, Int.negSucc 32239827200340053946, Int.ofNat 20036889847964997218, Int.negSucc 2195722803847685737, Int.negSucc 12445260483053188688, Int.ofNat 16567778225976062820, Int.negSucc 10849795480607116758,
    Int.ofNat 2095674941557297136, Int.ofNat 3529243859388910998, Int.negSucc 4571030057457770686, Int.ofNat 3079948060063389813, Int.negSucc 1385406423856792909, Int.ofNat 431249729364300606, Int.negSucc 93036023513323854, Int.ofNat 16087300837178974,
    Int.negSucc 3750275434734434, Int.ofNat 768608667322797, Int.ofNat 372220055192548, Int.negSucc 379062093639956, Int.ofNat 1241884974516, Int.ofNat 159451680528524, Int.negSucc 52466654999246, Int.negSucc 52345629223054,
    Int.ofNat 39807122011753, Int.ofNat 8715302879746, Int.negSucc 21942873386379, Int.ofNat 4602313764874, Int.ofNat 9935764633315, Int.negSucc 6162378692094, Int.negSucc 3366752381579, Int.ofNat 4746862538197,
    Int.negSucc 2723120222, Int.negSucc 2932341735229, Int.ofNat 1302729996456, Int.ofNat 1363661624595, Int.negSucc 1320987436170, Int.negSucc 381757583978, Int.ofNat 836490440223, Int.negSucc 4472028380,
    Int.negSucc 376097190601, Int.ofNat 73576735686, Int.ofNat 138763187163, Int.negSucc 75026816730, Int.negSucc 59811855401, Int.ofNat 45946336792, Int.ofNat 48611085396, Int.ofNat 709301712,
    Int.negSucc 47870128778, Int.negSucc 21831765387, Int.ofNat 22930558745, Int.ofNat 19242853969, Int.ofNat 2916046540, Int.negSucc 6106815075, Int.negSucc 7468013931, Int.negSucc 2927991025,
    Int.ofNat 1879654390, Int.ofNat 1447328076, Int.ofNat 866934182, Int.ofNat 380447652, Int.negSucc 198693547, Int.negSucc 41125814, Int.negSucc 105639290, Int.negSucc 21154303,
    Int.negSucc 16797160, Int.negSucc 2800368, Int.negSucc 1403276, Int.negSucc 193067, Int.negSucc 70265, Int.negSucc 7950, Int.negSucc 2222, Int.negSucc 205,
    Int.negSucc 45, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 14612412532146921917, Int.negSucc 27206258802927208475, Int.ofNat 20036889847964997218, Int.negSucc 7176855871932296335, Int.negSucc 7327637521845291007, Int.ofNat 16322631362615962091, Int.negSucc 15720768918913206309, Int.ofNat 8122051009140768501,
    Int.ofNat 87258130211214660, Int.negSucc 4358036669861758919, Int.ofNat 4462112689587799496, Int.negSucc 2707805515180927053, Int.ofNat 1116268394189173849, Int.negSucc 314024344783741323, Int.ofNat 59314217216566641, Int.negSucc 9646082186631771,
    Int.ofNat 2749515697150178, Int.negSucc 495107484466406, Int.negSucc 444562622300077, Int.ofNat 352323841385954, Int.ofNat 32027217490353, Int.negSucc 161840689695333, Int.ofNat 40340654438861, Int.ofNat 57003719584204,
    Int.negSucc 36376238240195, Int.negSucc 11802969403295, Int.ofNat 21663227299255, Int.negSucc 3009144935166, Int.negSucc 10493807382769, Int.ofNat 5639012908030, Int.ofNat 3849721327854, Int.negSucc 4719678533689,
    Int.negSucc 216821746362, Int.ofNat 2965386239785, Int.negSucc 1249866784105, Int.negSucc 1362074095967, Int.ofNat 1270810069848, Int.ofNat 363325542095, Int.negSucc 736870578967, Int.ofNat 31537427449,
    Int.ofNat 286936717841, Int.negSucc 66231802407, Int.negSucc 77315085223, Int.ofNat 13095359753, Int.negSucc 17736584758, Int.ofNat 19556318872, Int.ofNat 54808855914, Int.negSucc 15091779264,
    Int.negSucc 39599041035, Int.negSucc 13315157378, Int.ofNat 12574728853, Int.ofNat 22662993958, Int.ofNat 5096300676, Int.negSucc 9372902437, Int.negSucc 7172820292, Int.negSucc 1218187916,
    Int.ofNat 624461258, Int.ofNat 1918851287, Int.ofNat 966067656, Int.ofNat 49947519, Int.ofNat 44702667, Int.negSucc 183361862, Int.negSucc 39451080, Int.negSucc 44584042,
    Int.negSucc 8130431, Int.negSucc 4911373, Int.negSucc 739760, Int.negSucc 308952, Int.negSucc 38282, Int.negSucc 12009, Int.negSucc 1218, Int.negSucc 297,
    Int.negSucc 24, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5600797621125551761, Int.ofNat 8913437643663801945, Int.negSucc 2195722803847685737, Int.negSucc 7327637521845291007, Int.ofNat 15428892622063508083, Int.negSucc 17481139321293937869, Int.ofNat 12467488049238466025, Int.negSucc 4074926745268079200,
    Int.negSucc 2584357938068650646, Int.ofNat 4987528712514439277, Int.negSucc 4075960711053521126, Int.ofNat 2167445070409219181, Int.negSucc 786961131257496477, Int.ofNat 187337226986006635, Int.negSucc 27812110099657522, Int.ofNat 4774360533295681,
    Int.negSucc 2034467678078428, Int.ofNat 204947787419811, Int.ofNat 513458609501275, Int.negSucc 303811066304625, Int.negSucc 75882794687676, Int.ofNat 160639314378310, Int.negSucc 22624235552037, Int.negSucc 62352180442061,
    Int.ofNat 31206285888315, Int.ofNat 15680038744480, Int.negSucc 20928201332364, Int.ofNat 1029309911316, Int.ofNat 10862352973657, Int.negSucc 4678565377202, Int.negSucc 4402621525751, Int.ofNat 4353326111660,
    Int.ofNat 717751702290, Int.negSucc 3026254920478, Int.ofNat 920895260949, Int.ofNat 1579719640648, Int.negSucc 1177204132999, Int.negSucc 544542501450, Int.ofNat 810296641698, Int.ofNat 74282379066,
    Int.negSucc 383429882840, Int.ofNat 46924164730, Int.ofNat 144429413031, Int.negSucc 70870177162, Int.negSucc 59371335461, Int.ofNat 50782699504, Int.ofNat 46351426822, Int.negSucc 5316734263,
    Int.negSucc 47759089910, Int.negSucc 18637452945, Int.ofNat 25089247826, Int.ofNat 18802946430, Int.ofNat 1067821748, Int.negSucc 6801293621, Int.negSucc 7014974236, Int.negSucc 2502684759,
    Int.ofNat 2047710062, Int.ofNat 1465307360, Int.ofNat 770266746, Int.ofNat 333598585, Int.negSucc 210359016, Int.negSucc 45264523, Int.negSucc 98924234, Int.negSucc 19662843,
    Int.negSucc 14937504, Int.negSucc 2459260, Int.negSucc 1194075, Int.negSucc 161657, Int.negSucc 57165, Int.negSucc 6339, Int.negSucc 1720, Int.negSucc 155,
    Int.negSucc 33, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3706027418520691121, Int.ofNat 8817230950686462668, Int.negSucc 12445260483053188688, Int.ofNat 16322631362615962091, Int.negSucc 17481139321293937869, Int.ofNat 13953507704355928445, Int.negSucc 6783293868229300529, Int.negSucc 479003840749012453,
    Int.ofNat 4618485859102473899, Int.negSucc 5020971235632812466, Int.ofNat 3334079232745711458, Int.negSucc 1511805667982372635, Int.ofNat 456232446381436333, Int.negSucc 80440030581329337, Int.ofNat 7153398230077797, Int.negSucc 2772044207544012,
    Int.ofNat 1607162510681210, Int.ofNat 104404583199406, Int.negSucc 557620145349952, Int.ofNat 228251966819858, Int.ofNat 124917293626941, Int.negSucc 151696202240925, Int.negSucc 203253710297, Int.ofNat 66365549399918,
    Int.negSucc 23370868375771, Int.negSucc 20144487358603, Int.ofNat 19409269017229, Int.ofNat 1700566813873, Int.negSucc 11309218138271, Int.ofNat 3533499183974, Int.ofNat 5053973526369, Int.negSucc 4058985213941,
    Int.negSucc 1139269375380, Int.ofNat 2990009701441, Int.negSucc 707987423972, Int.negSucc 1601856883846, Int.ofNat 1034780942948, Int.ofNat 578190490711, Int.negSucc 671731117860, Int.negSucc 90896062246,
    Int.ofNat 284200896407, Int.negSucc 14733334517, Int.negSucc 88533593975, Int.negSucc 5862849408, Int.negSucc 6677232334, Int.ofNat 28953897742, Int.ofNat 49930644282, Int.negSucc 23101184943,
    Int.negSucc 40709100925, Int.negSucc 7368354298, Int.ofNat 15569960803, Int.ofNat 20778960540, Int.ofNat 3126743749, Int.negSucc 9982924776, Int.negSucc 6854404821, Int.negSucc 559083603,
    Int.ofNat 907889267, Int.ofNat 1829206142, Int.ofNat 888018775, Int.negSucc 16535582, Int.ofNat 19445127, Int.negSucc 176054663, Int.negSucc 37799359, Int.negSucc 39251551,
    Int.negSucc 7055207, Int.negSucc 4065623, Int.negSucc 600512, Int.negSucc 241077, Int.negSucc 29146, Int.negSucc 8795, Int.negSucc 865, Int.negSucc 202,
    Int.negSucc 16, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7997246887059249598, Int.negSucc 16252590586395230285, Int.ofNat 16567778225976062820, Int.negSucc 15720768918913206309, Int.ofNat 12467488049238466025, Int.negSucc 6783293868229300529, Int.ofNat 440395094984348609, Int.ofNat 4069201631397473963,
    Int.negSucc 5423087559871025654, Int.ofNat 4273969475649571255, Int.negSucc 2321377927228301210, Int.ofNat 859332894789094125, Int.negSucc 190558782340395102, Int.ofNat 14614516158561044, Int.negSucc 73543537591334, Int.ofNat 2925615293496819,
    Int.negSucc 1135577430971109, Int.negSucc 431752993765824, Int.ofNat 547860660506956, Int.negSucc 124195950784390, Int.negSucc 170869836952872, Int.ofNat 130848707869444, Int.ofNat 26935253457245, Int.negSucc 67388618412817,
    Int.ofNat 13183361563623, Int.ofNat 24236066223080, Int.negSucc 16727229376118, Int.negSucc 4659298821183, Int.ofNat 11189662325461, Int.negSucc 1857325435022, Int.negSucc 5668035592070, Int.ofNat 3354415966216,
    Int.ofNat 1819157157818, Int.negSucc 2960909170265, Int.ofNat 245620763112, Int.ofNat 1828686550208, Int.negSucc 874419775421, Int.negSucc 775152239397, Int.ofNat 722258937362, Int.ofNat 196837765511,
    Int.negSucc 373909541874, Int.ofNat 1468739074, Int.ofNat 145485423163, Int.negSucc 61351995576, Int.negSucc 55414886921, Int.ofNat 57072463572, Int.ofNat 40693265661, Int.negSucc 14959260349,
    Int.negSucc 46120253384, Int.negSucc 12894691544, Int.ofNat 27903979309, Int.ofNat 17583023189, Int.negSucc 1890051839, Int.negSucc 7742911410, Int.negSucc 6142396349, Int.negSucc 1797021660,
    Int.ofNat 2260950218, Int.ofNat 1463564334, Int.ofNat 611151080, Int.ofNat 259990649, Int.negSucc 223652272, Int.negSucc 49956694, Int.negSucc 87891725, Int.negSucc 17222831,
    Int.negSucc 12188603, Int.negSucc 1962745, Int.negSucc 904337, Int.negSucc 119018, Int.negSucc 40085, Int.negSucc 4289, Int.negSucc 1106, Int.negSucc 95,
    Int.negSucc 19, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6335261231846946808, Int.ofNat 12256937661831844411, Int.negSucc 10849795480607116758, Int.ofNat 8122051009140768501, Int.negSucc 4074926745268079200, Int.negSucc 479003840749012453, Int.ofNat 4069201631397473963, Int.negSucc 5504846116339333251,
    Int.ofNat 4772061742291546868, Int.negSucc 2953164813870996170, Int.ofNat 1285297284229425180, Int.negSucc 349540679861696576, Int.ofNat 33873257066169793, Int.ofNat 7476233481503171, Int.ofNat 2143869287907415, Int.negSucc 3196857764895922,
    Int.ofNat 348149402957719, Int.ofNat 698559203721076, Int.negSucc 455101131022807, Int.ofNat 1284441306228, Int.ofNat 201430691223091, Int.negSucc 95180462123749, Int.negSucc 54267979060005, Int.ofNat 62778099340712,
    Int.negSucc 464697216796, Int.negSucc 27323029184142, Int.ofNat 12741107853168, Int.ofNat 7904320525336, Int.negSucc 10708795269808, Int.ofNat 45699614829, Int.ofNat 6096321806617, Int.negSucc 2609851133318,
    Int.negSucc 2323392838470, Int.ofNat 2703912175130, Int.ofNat 137235350228, Int.negSucc 1793863833309, Int.ofNat 600807811347, Int.ofNat 837111363054, Int.negSucc 518259011822, Int.negSucc 259537366744,
    Int.ofNat 254895542442, Int.ofNat 61275684756, Int.negSucc 97507984639, Int.negSucc 33895450815, Int.ofNat 9471557549, Int.ofNat 41768318087, Int.ofNat 40535202031, Int.negSucc 34183761843,
    Int.negSucc 40451029824, Int.ofNat 1695837460, Int.ofNat 19227286571, Int.ofNat 17273780405, Int.ofNat 204520526, Int.negSucc 10464322267, Int.negSucc 6193750404, Int.ofNat 357645112,
    Int.ofNat 1257237766, Int.ofNat 1655543075, Int.ofNat 763511152, Int.negSucc 101430839, Int.negSucc 11549607, Int.negSucc 162701166, Int.negSucc 34631566, Int.negSucc 32041730,
    Int.negSucc 5624574, Int.negSucc 3023999, Int.negSucc 432900, Int.negSucc 163681, Int.negSucc 19022, Int.negSucc 5405, Int.negSucc 505, Int.negSucc 111,
    Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_4_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1993680241523178390, Int.negSucc 3507501704787792279, Int.ofNat 2095674941557297136, Int.ofNat 87258130211214660, Int.negSucc 2584357938068650646, Int.ofNat 4618485859102473899, Int.negSucc 5423087559871025654, Int.ofNat 4772061742291546868,
    Int.negSucc 3190366420211230708, Int.ofNat 1562041563823476609, Int.negSucc 498841033421791494, Int.ofNat 62972150230658878, Int.ofNat 17701083776471416, Int.negSucc 2470538798964851, Int.negSucc 5410089160790881, Int.ofNat 2087612680520294,
    Int.ofNat 568667492798827, Int.negSucc 762503213640159, Int.ofNat 276698252901182, Int.ofNat 117684194253572, Int.negSucc 204632553153364, Int.ofNat 45615817775079, Int.ofNat 77194795741392, Int.negSucc 51013706547492,
    Int.negSucc 13096134256125, Int.ofNat 27933691642671, Int.negSucc 7242942915874, Int.negSucc 10738903334548, Int.ofNat 9225007097835, Int.ofNat 2199082135149, Int.negSucc 6287664099971, Int.ofNat 1453190078616,
    Int.ofNat 2981542881542, Int.negSucc 2438957736298, Int.negSucc 680391944507, Int.ofNat 1921401042432, Int.negSucc 362841265017, Int.negSucc 986867584321, Int.ofNat 520244697662, Int.ofNat 335609095763,
    Int.negSucc 317767257861, Int.negSucc 58697716768, Int.ofNat 129623567235, Int.negSucc 43936721266, Int.negSucc 43377469141, Int.ofNat 61904586047, Int.ofNat 29135340454, Int.negSucc 27021039562,
    Int.negSucc 40887811819, Int.negSucc 4369217773, Int.ofNat 30084891322, Int.ofNat 14972055301, Int.negSucc 5624027199, Int.negSucc 8587966062, Int.negSucc 4739548726, Int.negSucc 848714074,
    Int.ofNat 2423187463, Int.ofNat 1402931241, Int.ofNat 399102504, Int.ofNat 168034288, Int.negSucc 230800477, Int.negSucc 52605443, Int.negSucc 73139853, Int.negSucc 13999832,
    Int.negSucc 9014789, Int.negSucc 1403642, Int.negSucc 600970, Int.negSucc 75777, Int.negSucc 23792, Int.negSucc 2411, Int.negSucc 577, Int.negSucc 46,
    Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1316873398903305720, Int.negSucc 2876546670080632737, Int.ofNat 3529243859388910998, Int.negSucc 4358036669861758919, Int.ofNat 4987528712514439277, Int.negSucc 5020971235632812466, Int.ofNat 4273969475649571255, Int.negSucc 2953164813870996170,
    Int.ofNat 1562041563823476609, Int.negSucc 560697803391494647, Int.ofNat 86041753355170996, Int.ofNat 26126314464312813, Int.negSucc 9755202286912693, Int.negSucc 6746026787581320, Int.ofNat 4748527276184641, Int.negSucc 8187549648077,
    Int.negSucc 1076908544122507, Int.ofNat 561161914357479, Int.negSucc 63906727514482, Int.negSucc 201381161243054, Int.ofNat 172603340631694, Int.ofNat 12182337455205, Int.negSucc 89405987904576, Int.ofNat 31372558472010,
    Int.ofNat 25851102179924, Int.negSucc 25450007955261, Int.ofNat 841847860178, Int.ofNat 12783713121990, Int.negSucc 7012227992752, Int.negSucc 4233657956978, Int.ofNat 5897417258208, Int.negSucc 217797718733,
    Int.negSucc 3296429792199, Int.ofNat 1816170399118, Int.ofNat 1163202121694, Int.negSucc 1721280820855, Int.negSucc 45474105708, Int.ofNat 1028048868498, Int.negSucc 239842868646, Int.negSucc 431437255057,
    Int.ofNat 176034179935, Int.ofNat 148571455507, Int.negSucc 94696366449, Int.negSucc 66081690141, Int.ofNat 28715431606, Int.ofNat 54659484237, Int.ofNat 25069875838, Int.negSucc 46102596272,
    Int.negSucc 36675726193, Int.ofNat 13283217565, Int.ofNat 22321890263, Int.ofNat 11672381421, Int.negSucc 3420098145, Int.negSucc 10330816083, Int.negSucc 5047194554, Int.ofNat 1399497649,
    Int.ofNat 1578901383, Int.ofNat 1371460976, Int.ofNat 593180538, Int.negSucc 186841412, Int.negSucc 40968238, Int.negSucc 142024363, Int.negSucc 29650197, Int.negSucc 23898865,
    Int.negSucc 4050051, Int.negSucc 1988452, Int.negSucc 271947, Int.negSucc 94765, Int.negSucc 10391, Int.negSucc 2714, Int.negSucc 235, Int.negSucc 46,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2264991871622952647, Int.ofNat 4551971849452903734, Int.negSucc 4571030057457770686, Int.ofNat 4462112689587799496, Int.negSucc 4075960711053521126, Int.ofNat 3334079232745711458, Int.negSucc 2321377927228301210, Int.ofNat 1285297284229425180,
    Int.negSucc 498841033421791494, Int.ofNat 86041753355170996, Int.ofNat 29300672648435219, Int.negSucc 15407177112864140, Int.negSucc 6953172162449183, Int.ofNat 7570504744717918, Int.negSucc 1078621079262368, Int.negSucc 1407648811663995,
    Int.ofNat 888926566301953, Int.negSucc 226208134259440, Int.negSucc 104573284899084, Int.ofNat 229715279164919, Int.negSucc 108528978739147, Int.negSucc 66673894454751, Int.ofNat 85045340702812, Int.negSucc 5913106079644,
    Int.negSucc 34404596666352, Int.ofNat 18930360087562, Int.ofNat 5991806687789, Int.negSucc 13356928618858, Int.ofNat 3755137822451, Int.ofNat 6205523764757, Int.negSucc 5082906028498, Int.negSucc 1215991323115,
    Int.ofNat 3553596414688, Int.negSucc 1222694487054, Int.negSucc 1616776090971, Int.ofNat 1610598583957, Int.ofNat 324491157321, Int.negSucc 1034146472603, Int.ofNat 174576931557, Int.ofNat 431580722359,
    Int.negSucc 187265297984, Int.negSucc 118126373292, Int.ofNat 83626464595, Int.negSucc 18106344929, Int.negSucc 18680410746, Int.ofNat 61175474894, Int.ofNat 9421020354, Int.negSucc 38844665483,
    Int.negSucc 29752971724, Int.ofNat 6467079126, Int.ofNat 29794940816, Int.ofNat 10429351464, Int.negSucc 9432272921, Int.negSucc 8864265452, Int.negSucc 2784496437, Int.ofNat 235556169,
    Int.ofNat 2418681569, Int.ofNat 1247291108, Int.ofNat 157296961, Int.ofNat 71299728, Int.negSucc 224077920, Int.negSucc 50935568, Int.negSucc 55992603, Int.negSucc 10342669,
    Int.negSucc 5933637, Int.negSucc 880520, Int.negSucc 342740, Int.negSucc 40643, Int.negSucc 11609, Int.negSucc 1086, Int.negSucc 234, Int.negSucc 16,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1676076472462628922, Int.negSucc 3287009812199286649, Int.ofNat 3079948060063389813, Int.negSucc 2707805515180927053, Int.ofNat 2167445070409219181, Int.negSucc 1511805667982372635, Int.ofNat 859332894789094125, Int.negSucc 349540679861696576,
    Int.ofNat 62972150230658878, Int.ofNat 26126314464312813, Int.negSucc 15407177112864140, Int.negSucc 6831726272854826, Int.ofNat 9392865927739022, Int.negSucc 2227141338976077, Int.negSucc 1664439549802439, Int.ofNat 1303510880728137,
    Int.negSucc 338508120744660, Int.negSucc 23249762819601, Int.ofNat 189384057721272, Int.negSucc 203463105369403, Int.ofNat 24408753821858, Int.ofNat 104360584808520, Int.negSucc 61787447734073, Int.negSucc 20562196905887,
    Int.ofNat 36202546416260, Int.negSucc 9291446613604, Int.negSucc 11576340103829, Int.ofNat 11955317245939, Int.negSucc 25637855746, Int.negSucc 7281259284892, Int.ofNat 3423578895584, Int.ofNat 2568170811326,
    Int.negSucc 3298524530930, Int.ofNat 249390851949, Int.ofNat 1996523613168, Int.negSucc 1166633035628, Int.negSucc 780125510308, Int.ofNat 987531510184, Int.ofNat 145874814238, Int.negSucc 524217313913,
    Int.ofNat 38607406022, Int.ofNat 214642617112, Int.negSucc 70882073981, Int.negSucc 89873986733, Int.ofNat 46734027021, Int.ofNat 60904246704, Int.ofNat 3326367060, Int.negSucc 54437488204,
    Int.negSucc 27235779399, Int.ofNat 25435852777, Int.ofNat 23114344730, Int.ofNat 3980770884, Int.negSucc 7130409090, Int.negSucc 9076518633, Int.negSucc 3362042402, Int.ofNat 2345530014,
    Int.ofNat 1759568336, Int.ofNat 974726834, Int.ofNat 390423404, Int.negSucc 251481223, Int.negSucc 61340787, Int.negSucc 114469393, Int.negSucc 23102955, Int.negSucc 15952997,
    Int.negSucc 2571590, Int.negSucc 1128314, Int.negSucc 144693, Int.negSucc 45342, Int.negSucc 4574, Int.negSucc 1065, Int.negSucc 82, Int.negSucc 14,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 808293180760816810, Int.ofNat 1557718115972355383, Int.negSucc 1385406423856792909, Int.ofNat 1116268394189173849, Int.negSucc 786961131257496477, Int.ofNat 456232446381436333, Int.negSucc 190558782340395102, Int.ofNat 33873257066169793,
    Int.ofNat 17701083776471416, Int.negSucc 9755202286912693, Int.negSucc 6953172162449183, Int.ofNat 9392865927739022, Int.negSucc 2732302639726997, Int.negSucc 1785676813201779, Int.ofNat 1695462807648085, Int.negSucc 435299097021624,
    Int.negSucc 23221376137117, Int.ofNat 115369157689105, Int.negSucc 214703660901740, Int.ofNat 134203261117890, Int.ofNat 60774050858710, Int.negSucc 111824285745954, Int.ofNat 22583949845608, Int.ofNat 40951673731384,
    Int.negSucc 29238836115723, Int.negSucc 2092349981277, Int.ofNat 14980822166827, Int.negSucc 8651086962232, Int.negSucc 3802088671803, Int.ofNat 7513847360090, Int.negSucc 1471448326551, Int.negSucc 3601253829297,
    Int.ofNat 2756515803652, Int.ofNat 542321560978, Int.negSucc 2074901466364, Int.ofNat 737937430864, Int.ofNat 982708101875, Int.negSucc 758849078818, Int.negSucc 263034570155, Int.ofNat 401325812349,
    Int.ofNat 15921183047, Int.negSucc 147501599635, Int.ofNat 3872115969, Int.ofNat 11981494862, Int.ofNat 19014147613, Int.ofNat 50564713570, Int.negSucc 18160698862, Int.negSucc 45997508271,
    Int.negSucc 11448664416, Int.ofNat 17770168217, Int.ofNat 25074822799, Int.ofNat 3905973189, Int.negSucc 12194391858, Int.negSucc 8082151611, Int.negSucc 457782824, Int.ofNat 1259878317,
    Int.ofNat 2149416659, Int.ofNat 983070156, Int.negSucc 75259739, Int.negSucc 12927493, Int.negSucc 198959085, Int.negSucc 44040222, Int.negSucc 38513888, Int.negSucc 6757827,
    Int.negSucc 3385644, Int.negSucc 469814, Int.negSucc 162245, Int.negSucc 17638, Int.negSucc 4446, Int.negSucc 370, Int.negSucc 68, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 270974671620410740, Int.negSucc 512850560221198101, Int.ofNat 431249729364300606, Int.negSucc 314024344783741323, Int.ofNat 187337226986006635, Int.negSucc 80440030581329337, Int.ofNat 14614516158561044, Int.ofNat 7476233481503171,
    Int.negSucc 2470538798964851, Int.negSucc 6746026787581320, Int.ofNat 7570504744717918, Int.negSucc 2227141338976077, Int.negSucc 1785676813201779, Int.ofNat 1860026766293230, Int.negSucc 506972935933734, Int.negSucc 71436466300025,
    Int.ofNat 74493070288385, Int.negSucc 158413728535806, Int.ofNat 201940126673796, Int.negSucc 29477182152276, Int.negSucc 123207774296447, Int.ofNat 82537669943890, Int.ofNat 21544893799020, Int.negSucc 47600172190060,
    Int.ofNat 14680534559929, Int.ofNat 11933989362019, Int.negSucc 14603449479655, Int.ofNat 3607356873214, Int.ofNat 6902191139534, Int.negSucc 6316856383408, Int.negSucc 1022461580170, Int.ofNat 4204802087534,
    Int.negSucc 1744683759577, Int.negSucc 1507488155329, Int.ofNat 2065564508422, Int.negSucc 118309755089, Int.negSucc 1279054346870, Int.ofNat 583506859795, Int.ofNat 512245832502, Int.negSucc 438384774466,
    Int.negSucc 126040817572, Int.ofNat 211116060894, Int.negSucc 25315475553, Int.negSucc 85648303483, Int.ofNat 57256723032, Int.ofNat 50990954310, Int.negSucc 21863777767, Int.negSucc 52723777282,
    Int.negSucc 11293860277, Int.ofNat 34380380259, Int.ofNat 19786937923, Int.negSucc 4788456093, Int.negSucc 9896899429, Int.negSucc 6419173191, Int.negSucc 1286035751, Int.ofNat 2914373538,
    Int.ofNat 1700252302, Int.ofNat 506373908, Int.ofNat 184354924, Int.negSucc 276640412, Int.negSucc 67563333, Int.negSucc 82906404, Int.negSucc 15887008, Int.negSucc 9261903,
    Int.negSucc 1392587, Int.negSucc 533225, Int.negSucc 62479, Int.negSucc 17080, Int.negSucc 1527, Int.negSucc 304, Int.negSucc 19, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64064430028950775, Int.ofNat 118623135577584017, Int.negSucc 93036023513323854, Int.ofNat 59314217216566641, Int.negSucc 27812110099657522, Int.ofNat 7153398230077797, Int.negSucc 73543537591334, Int.ofNat 2143869287907415,
    Int.negSucc 5410089160790881, Int.ofNat 4748527276184641, Int.negSucc 1078621079262368, Int.negSucc 1664439549802439, Int.ofNat 1695462807648085, Int.negSucc 506972935933734, Int.negSucc 98038765474222, Int.ofNat 68638108370880,
    Int.negSucc 93890401703689, Int.ofNat 212828671395595, Int.negSucc 121582821846968, Int.negSucc 88266355335434, Int.ofNat 133583704721218, Int.negSucc 22215491210664, Int.negSucc 54315684142635, Int.ofNat 37071818509290,
    Int.ofNat 3008834724987, Int.negSucc 17320021681861, Int.ofNat 10817505922425, Int.ofNat 1703480743303, Int.negSucc 8409759112378, Int.ofNat 3961416830567, Int.ofNat 3087937010857, Int.negSucc 3904121194855,
    Int.ofNat 435897892489, Int.ofNat 2043328454432, Int.negSucc 1543745019213, Int.negSucc 504349572530, Int.ofNat 1236141879472, Int.negSucc 129473340120, Int.negSucc 612629076613, Int.ofNat 188563595658,
    Int.ofNat 227008954539, Int.negSucc 115564296068, Int.negSucc 87983520623, Int.ofNat 36945182806, Int.ofNat 59384837416, Int.ofNat 27707680006, Int.negSucc 47471383878, Int.negSucc 43073914072,
    Int.ofNat 12142044917, Int.ofNat 26016094270, Int.ofNat 14890925348, Int.negSucc 3660495155, Int.negSucc 12602071132, Int.negSucc 5970052973, Int.ofNat 1789182129, Int.ofNat 1965728220,
    Int.ofNat 1590416745, Int.ofNat 637339175, Int.negSucc 250762949, Int.negSucc 68434906, Int.negSucc 156983383, Int.negSucc 33027234, Int.negSucc 23072299, Int.negSucc 3766915,
    Int.negSucc 1612632, Int.negSucc 203792, Int.negSucc 60580, Int.negSucc 5812, Int.negSucc 1239, Int.negSucc 86, Int.negSucc 12, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11842276530562880, Int.negSucc 21550848597110360, Int.ofNat 16087300837178974, Int.negSucc 9646082186631771, Int.ofNat 4774360533295681, Int.negSucc 2772044207544012, Int.ofNat 2925615293496819, Int.negSucc 3196857764895922,
    Int.ofNat 2087612680520294, Int.negSucc 8187549648077, Int.negSucc 1407648811663995, Int.ofNat 1303510880728137, Int.negSucc 435299097021624, Int.negSucc 71436466300025, Int.ofNat 68638108370880, Int.negSucc 67564660114194,
    Int.ofNat 200659812935011, Int.negSucc 181219251006742, Int.negSucc 32244894117004, Int.ofNat 158540258476914, Int.negSucc 76972169409108, Int.negSucc 42728589298678, Int.ofNat 59273181802627, Int.negSucc 12706986792377,
    Int.negSucc 17048038884908, Int.ofNat 16306845232585, Int.negSucc 4360025096873, Int.negSucc 6362336107795, Int.ofNat 8031159183166, Int.negSucc 766244461846, Int.negSucc 4693045992034, Int.ofNat 3007107001819,
    Int.ofNat 857325461986, Int.negSucc 2347336663324, Int.ofNat 1016520614967, Int.ofNat 993645004385, Int.negSucc 1133269145377, Int.negSucc 116028096561, Int.ofNat 629417335157, Int.negSucc 136976250462,
    Int.negSucc 232485579676, Int.ofNat 103557654741, Int.ofNat 25521017404, Int.negSucc 37667907842, Int.ofNat 54317517596, Int.ofNat 17746796574, Int.negSucc 43406002052, Int.negSucc 34966585725,
    Int.ofNat 8857392155, Int.ofNat 35165774667, Int.ofNat 11477492884, Int.negSucc 12335553167, Int.negSucc 10518703457, Int.negSucc 2617710066, Int.ofNat 771389002, Int.ofNat 2863778713,
    Int.ofNat 1368155040, Int.ofNat 54154334, Int.ofNat 13995663, Int.negSucc 254387633, Int.negSucc 59301543, Int.negSucc 52172713, Int.negSucc 9279839, Int.negSucc 4493088,
    Int.negSucc 613154, Int.negSucc 198937, Int.negSucc 20483, Int.negSucc 4680, Int.negSucc 348, Int.negSucc 55, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 2517973393718491, Int.ofNat 4664352218382200, Int.negSucc 3750275434734434, Int.ofNat 2749515697150178, Int.negSucc 2034467678078428, Int.ofNat 1607162510681210, Int.negSucc 1135577430971109, Int.ofNat 348149402957719,
    Int.ofNat 568667492798827, Int.negSucc 1076908544122507, Int.ofNat 888926566301953, Int.negSucc 338508120744660, Int.negSucc 23221376137117, Int.ofNat 74493070288385, Int.negSucc 93890401703689, Int.ofNat 200659812935011,
    Int.negSucc 200441580665453, Int.ofNat 7324518114404, Int.ofNat 161550102722745, Int.negSucc 123577362144990, Int.negSucc 17367931110476, Int.ofNat 75102616797718, Int.negSucc 33846409706520, Int.negSucc 12702890634755,
    Int.ofNat 21142479740588, Int.negSucc 9707213409040, Int.negSucc 2260867927794, Int.ofNat 8587472009992, Int.negSucc 5411852873477, Int.negSucc 2620068604881, Int.ofNat 4974612742690, Int.negSucc 1218457588070,
    Int.negSucc 2073997575546, Int.ofNat 2115689887605, Int.negSucc 69782518753, Int.negSucc 1425688041249, Int.ofNat 773778087411, Int.ofNat 585129287123, Int.negSucc 620898084733, Int.negSucc 142937525432,
    Int.ofNat 317209168991, Int.negSucc 21171638599, Int.negSucc 138421221546, Int.ofNat 46990473571, Int.ofNat 78276213922, Int.negSucc 4866826543, Int.negSucc 64660530280, Int.negSucc 26394107410,
    Int.ofNat 34058407540, Int.ofNat 26818165922, Int.ofNat 640526997, Int.negSucc 10129964668, Int.negSucc 9798847161, Int.negSucc 2774743787, Int.ofNat 3311817901, Int.ofNat 2128482595,
    Int.ofNat 837838786, Int.ofNat 280981444, Int.negSucc 330558285, Int.negSucc 87069789, Int.negSucc 106429653, Int.negSucc 20726815, Int.negSucc 11536906, Int.negSucc 1703419,
    Int.negSucc 606190, Int.negSucc 67022, Int.negSucc 16430, Int.negSucc 1304, Int.negSucc 219, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 530815976815574, Int.negSucc 980106953869580, Int.ofNat 768608667322797, Int.negSucc 495107484466406, Int.ofNat 204947787419811, Int.ofNat 104404583199406, Int.negSucc 431752993765824, Int.ofNat 698559203721076,
    Int.negSucc 762503213640159, Int.ofNat 561161914357479, Int.negSucc 226208134259440, Int.negSucc 23249762819601, Int.ofNat 115369157689105, Int.negSucc 158413728535806, Int.ofNat 212828671395595, Int.negSucc 181219251006742,
    Int.ofNat 7324518114404, Int.ofNat 159478803946856, Int.negSucc 148602121014244, Int.ofNat 7872440512096, Int.ofNat 81971813745058, Int.negSucc 55283620609950, Int.negSucc 4585369057353, Int.ofNat 25546153692568,
    Int.negSucc 15050920734432, Int.ofNat 1328702724820, Int.ofNat 6898242853300, Int.negSucc 8229586445978, Int.ofNat 1626850260381, Int.ofNat 4964219326384, Int.negSucc 3945520116402, Int.negSucc 630885420496,
    Int.ofNat 2524399199824, Int.negSucc 1375596029727, Int.negSucc 650010175082, Int.ofNat 1379272710060, Int.negSucc 239572554989, Int.negSucc 719131306137, Int.ofNat 322862887765, Int.ofNat 247888263885,
    Int.negSucc 183779224943, Int.negSucc 74249326932, Int.ofNat 51487536326, Int.ofNat 42963696052, Int.ofNat 35460317554, Int.negSucc 33075156919, Int.negSucc 50893751919, Int.negSucc 1360138807,
    Int.ofNat 26594816600, Int.ofNat 24253813674, Int.negSucc 345908904, Int.negSucc 15610650942, Int.negSucc 8255558570, Int.ofNat 1340226556, Int.ofNat 2224196819, Int.ofNat 2144075698,
    Int.ofNat 840297569, Int.negSucc 273816773, Int.negSucc 87535711, Int.negSucc 193606987, Int.negSucc 41610083, Int.negSucc 27282812, Int.negSucc 4370575, Int.negSucc 1717033,
    Int.negSucc 204055, Int.negSucc 53765, Int.negSucc 4551, Int.negSucc 809, Int.negSucc 44, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 148013329569532, Int.negSucc 317043648859771, Int.ofNat 372220055192548, Int.negSucc 444562622300077, Int.ofNat 513458609501275, Int.negSucc 557620145349952, Int.ofNat 547860660506956, Int.negSucc 455101131022807,
    Int.ofNat 276698252901182, Int.negSucc 63906727514482, Int.negSucc 104573284899084, Int.ofNat 189384057721272, Int.negSucc 214703660901740, Int.ofNat 201940126673796, Int.negSucc 121582821846968, Int.negSucc 32244894117004,
    Int.ofNat 161550102722745, Int.negSucc 148602121014244, Int.ofNat 18366315034360, Int.ofNat 82725632113333, Int.negSucc 71050583064216, Int.ofNat 5032516433861, Int.ofNat 28612961345425, Int.negSucc 20438298396074,
    Int.ofNat 3988451971767, Int.ofNat 5218217830617, Int.negSucc 8510518539469, Int.ofNat 5268447044080, Int.ofNat 2598672059742, Int.negSucc 5886630549892, Int.ofNat 1804053386124, Int.ofNat 2329562682118,
    Int.negSucc 2469625086700, Int.ofNat 480388088411, Int.ofNat 1307651851140, Int.negSucc 1226332625775, Int.negSucc 217134920237, Int.ofNat 843545571632, Int.negSucc 188284066564, Int.negSucc 363781523279,
    Int.ofNat 180300692893, Int.ofNat 76377994122, Int.negSucc 90977855100, Int.ofNat 40654131266, Int.ofNat 48897566182, Int.negSucc 37489475010, Int.negSucc 52939762717, Int.ofNat 1633672692,
    Int.ofNat 43130015711, Int.ofNat 17471383604, Int.negSucc 12913390972, Int.negSucc 12766514556, Int.negSucc 4257214132, Int.ofNat 586687187, Int.ofNat 3564881520, Int.ofNat 1700731917,
    Int.ofNat 103835714, Int.ofNat 4259238, Int.negSucc 307048520, Int.negSucc 73836981, Int.negSucc 59304470, Int.negSucc 10348591, Int.negSucc 4526935, Int.negSucc 579120,
    Int.negSucc 164384, Int.negSucc 14844, Int.negSucc 2790, Int.negSucc 160, Int.negSucc 18, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 197299980739275, Int.ofNat 391374175093115, Int.negSucc 379062093639956, Int.ofNat 352323841385954, Int.negSucc 303811066304625, Int.ofNat 228251966819858, Int.negSucc 124195950784390, Int.ofNat 1284441306228,
    Int.ofNat 117684194253572, Int.negSucc 201381161243054, Int.ofNat 229715279164919, Int.negSucc 203463105369403, Int.ofNat 134203261117890, Int.negSucc 29477182152276, Int.negSucc 88266355335434, Int.ofNat 158540258476914,
    Int.negSucc 123577362144990, Int.ofNat 7872440512096, Int.ofNat 82725632113333, Int.negSucc 76838305054976, Int.ofNat 12048009633533, Int.ofNat 30142274598313, Int.negSucc 25425126645482, Int.ofNat 6274798530574,
    Int.ofNat 4191466435586, Int.negSucc 7670556043270, Int.ofNat 6933016924159, Int.negSucc 823459379836, Int.negSucc 5544271050030, Int.ofNat 4471007735863, Int.ofNat 984195822804, Int.negSucc 3112376146653,
    Int.ofNat 1484238490864, Int.ofNat 684736845458, Int.negSucc 1553568200239, Int.ofNat 595096656209, Int.ofNat 795366543714, Int.negSucc 705095755702, Int.negSucc 249028894034, Int.ofNat 418004306712,
    Int.ofNat 14292557887, Int.negSucc 193347226051, Int.ofNat 36177309388, Int.ofNat 101516197984, Int.ofNat 3492478622, Int.negSucc 73810088479, Int.negSucc 35584694122, Int.ofNat 35432542292,
    Int.ofNat 32533958191, Int.ofNat 3666439790, Int.negSucc 11231552242, Int.negSucc 12555529704, Int.negSucc 3633296428, Int.ofNat 3996787344, Int.ofNat 2595545062, Int.ofNat 1011369798,
    Int.ofNat 295002779, Int.negSucc 403569690, Int.negSucc 111772469, Int.negSucc 118024057, Int.negSucc 22563566, Int.negSucc 11118949, Int.negSucc 1534277, Int.negSucc 470590,
    Int.negSucc 45353, Int.negSucc 9016, Int.negSucc 546, Int.negSucc 64, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14323436630841, Int.negSucc 21824159926494, Int.ofNat 1241884974516, Int.ofNat 32027217490353, Int.negSucc 75882794687676, Int.ofNat 124917293626941, Int.negSucc 170869836952872, Int.ofNat 201430691223091,
    Int.negSucc 204632553153364, Int.ofNat 172603340631694, Int.negSucc 108528978739147, Int.ofNat 24408753821858, Int.ofNat 60774050858710, Int.negSucc 123207774296447, Int.ofNat 133583704721218, Int.negSucc 76972169409108,
    Int.negSucc 17367931110476, Int.ofNat 81971813745058, Int.negSucc 71050583064216, Int.ofNat 12048009633533, Int.ofNat 30580967606409, Int.negSucc 28871749723343, Int.ofNat 8000141105105, Int.ofNat 4027582844809,
    Int.negSucc 7051620399193, Int.ofNat 7301796201932, Int.negSucc 3506870977729, Int.negSucc 3511866715534, Int.ofNat 6191346173966, Int.negSucc 1609359150449, Int.negSucc 2998756406135, Int.ofNat 2636040446413,
    Int.negSucc 215089247634, Int.negSucc 1268652127679, Int.ofNat 1257558804207, Int.ofNat 48803378085, Int.negSucc 903347582079, Int.ofNat 307234400896, Int.ofNat 373265964642, Int.negSucc 235496713369,
    Int.negSucc 110091285169, Int.ofNat 86519708232, Int.ofNat 42412741487, Int.ofNat 26211996741, Int.negSucc 26811512063, Int.negSucc 53988725725, Int.negSucc 7817806528, Int.ofNat 29171000223,
    Int.ofNat 30555933471, Int.ofNat 501083640, Int.negSucc 19077739380, Int.negSucc 9935791802, Int.ofNat 1790747866, Int.ofNat 2819668099, Int.ofNat 2514456827, Int.ofNat 905999128,
    Int.negSucc 376233040, Int.negSucc 131332511, Int.negSucc 213507709, Int.negSucc 45108690, Int.negSucc 25451186, Int.negSucc 3798485, Int.negSucc 1263728, Int.negSucc 130079,
    Int.negSucc 27354, Int.negSucc 1747, Int.negSucc 213, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77787289901122, Int.negSucc 156725590650212, Int.ofNat 159451680528524, Int.negSucc 161840689695333, Int.ofNat 160639314378310, Int.negSucc 151696202240925, Int.ofNat 130848707869444, Int.negSucc 95180462123749,
    Int.ofNat 45615817775079, Int.ofNat 12182337455205, Int.negSucc 66673894454751, Int.ofNat 104360584808520, Int.negSucc 111824285745954, Int.ofNat 82537669943890, Int.negSucc 22215491210664, Int.negSucc 42728589298678,
    Int.ofNat 75102616797718, Int.negSucc 55283620609950, Int.ofNat 5032516433861, Int.ofNat 30142274598313, Int.negSucc 28871749723343, Int.ofNat 8636725549452, Int.ofNat 4483357507383, Int.negSucc 6813689734033,
    Int.ofNat 6919977566523, Int.negSucc 4834756506099, Int.negSucc 1385185320045, Int.ofNat 6360405176975, Int.negSucc 4185337074969, Int.negSucc 1866994043518, Int.ofNat 3814462220712, Int.negSucc 1316461850845,
    Int.negSucc 956194367943, Int.ofNat 1577250816271, Int.negSucc 778594373319, Int.negSucc 639706993097, Int.ofNat 938939334165, Int.negSucc 15034379095, Int.negSucc 534676848911, Int.ofNat 170128793988,
    Int.ofNat 175300768688, Int.negSucc 118955017926, Int.ofNat 7459351535, Int.ofNat 69318870751, Int.negSucc 32962395225, Int.negSucc 65368441575, Int.ofNat 571708464, Int.ofNat 51761793356,
    Int.ofNat 20588159615, Int.negSucc 16592202189, Int.negSucc 15406302419, Int.negSucc 4371809216, Int.ofNat 1272649687, Int.ofNat 4269885065, Int.ofNat 1886778777, Int.negSucc 39790153,
    Int.negSucc 75472806, Int.negSucc 346473083, Int.negSucc 82040117, Int.negSucc 54276082, Int.negSucc 8793498, Int.negSucc 3188635, Int.negSucc 350920, Int.negSucc 78091,
    Int.negSucc 5249, Int.negSucc 665, Int.negSucc 19, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30908452580028, Int.ofNat 59594955325368, Int.negSucc 52466654999246, Int.ofNat 40340654438861, Int.negSucc 22624235552037, Int.negSucc 203253710297, Int.ofNat 26935253457245, Int.negSucc 54267979060005,
    Int.ofNat 77194795741392, Int.negSucc 89405987904576, Int.ofNat 85045340702812, Int.negSucc 61787447734073, Int.ofNat 22583949845608, Int.ofNat 21544893799020, Int.negSucc 54315684142635, Int.ofNat 59273181802627,
    Int.negSucc 33846409706520, Int.negSucc 4585369057353, Int.ofNat 28612961345425, Int.negSucc 25425126645482, Int.ofNat 8000141105105, Int.ofNat 4483357507383, Int.negSucc 6747982574585, Int.ofNat 6252322898806,
    Int.negSucc 5320053824751, Int.ofNat 325459377214, Int.ofNat 5535374997061, Int.negSucc 5689762524919, Int.ofNat 20796758596, Int.ofNat 4183598960216, Int.negSucc 2613383871265, Int.negSucc 595694662030,
    Int.ofNat 1683909690161, Int.negSucc 1155633949282, Int.negSucc 111738666285, Int.ofNat 1079323602576, Int.negSucc 538955223911, Int.negSucc 529142351660, Int.ofNat 475592981347, Int.ofNat 146798926876,
    Int.negSucc 261860286424, Int.ofNat 552153105, Int.ofNat 136549685826, Int.ofNat 6471143672, Int.negSucc 91094092946, Int.negSucc 38339477336, Int.ofNat 45654692027, Int.ofNat 38114520950,
    Int.ofNat 651060419, Int.negSucc 14925114374, Int.negSucc 13945174331, Int.negSucc 3067987993, Int.ofNat 5280662864, Int.ofNat 3063002266, Int.ofNat 838472020, Int.ofNat 156775796,
    Int.negSucc 491239138, Int.negSucc 133752046, Int.negSucc 107712244, Int.negSucc 19037860, Int.negSucc 7570579, Int.negSucc 892024, Int.negSucc 210156, Int.negSucc 14855,
    Int.negSucc 1949, Int.negSucc 57, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23975866686002, Int.ofNat 48979912887595, Int.negSucc 52345629223054, Int.ofNat 57003719584204, Int.negSucc 62352180442061, Int.ofNat 66365549399918, Int.negSucc 67388618412817, Int.ofNat 62778099340712,
    Int.negSucc 51013706547492, Int.ofNat 31372558472010, Int.negSucc 5913106079644, Int.negSucc 20562196905887, Int.ofNat 40951673731384, Int.negSucc 47600172190060, Int.ofNat 37071818509290, Int.negSucc 12706986792377,
    Int.negSucc 12702890634755, Int.ofNat 25546153692568, Int.negSucc 20438298396074, Int.ofNat 6274798530574, Int.ofNat 4027582844809, Int.negSucc 6813689734033, Int.ofNat 6252322898806, Int.negSucc 5447844842887,
    Int.ofNat 1487019338397, Int.ofNat 4718020857096, Int.negSucc 6474988468005, Int.ofNat 1867045130818, Int.ofNat 3572304091923, Int.negSucc 3865337969620, Int.ofNat 309646897730, Int.ofNat 1733230354037,
    Int.negSucc 1341152627928, Int.ofNat 380151911973, Int.ofNat 667554630824, Int.negSucc 908243115033, Int.negSucc 44012082312, Int.ofNat 588210499706, Int.negSucc 143342424495, Int.negSucc 245870485267,
    Int.ofNat 94865043114, Int.ofNat 94825942793, Int.ofNat 10559775165, Int.negSucc 47150039318, Int.negSucc 55367705730, Int.ofNat 1486519967, Int.ofNat 37136664167, Int.ofNat 30696263667,
    Int.negSucc 3721673242, Int.negSucc 23145613710, Int.negSucc 10189166811, Int.ofNat 3921689182, Int.ofNat 3866530182, Int.ofNat 2425956790, Int.ofNat 702760586, Int.negSucc 571674617,
    Int.negSucc 189608744, Int.negSucc 198445159, Int.negSucc 38527839, Int.negSucc 16935123, Int.negSucc 2140025, Int.negSucc 534057, Int.negSucc 39667, Int.negSucc 5383,
    Int.negSucc 162, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 21066954394606, Int.negSucc 41464649248761, Int.ofNat 39807122011753, Int.negSucc 36376238240195, Int.ofNat 31206285888315, Int.negSucc 23370868375771, Int.ofNat 13183361563623, Int.negSucc 464697216796,
    Int.negSucc 13096134256125, Int.ofNat 25851102179924, Int.negSucc 34404596666352, Int.ofNat 36202546416260, Int.negSucc 29238836115723, Int.ofNat 14680534559929, Int.ofNat 3008834724987, Int.negSucc 17048038884908,
    Int.ofNat 21142479740588, Int.negSucc 15050920734432, Int.ofNat 3988451971767, Int.ofNat 4191466435586, Int.negSucc 7051620399193, Int.ofNat 6919977566523, Int.negSucc 5320053824751, Int.ofNat 1487019338397,
    Int.ofNat 4422234137732, Int.negSucc 6999587804675, Int.ofNat 3013358008431, Int.ofNat 2869042248353, Int.negSucc 4687946502478, Int.ofNat 1595974288960, Int.ofNat 1678851843539, Int.negSucc 1820481406874,
    Int.ofNat 711384559928, Int.ofNat 244374140151, Int.negSucc 983300008084, Int.ofNat 611722619657, Int.ofNat 417112363283, Int.negSucc 590888240044, Int.negSucc 29245509558, Int.ofNat 287280253928,
    Int.negSucc 65959840289, Int.negSucc 46741045987, Int.ofNat 58800933717, Int.negSucc 28792392620, Int.negSucc 65670436956, Int.ofNat 8940533944, Int.ofNat 60259563877, Int.ofNat 18120015409,
    Int.negSucc 25148172490, Int.negSucc 17960876662, Int.negSucc 1494215000, Int.ofNat 3270855748, Int.ofNat 4619088922, Int.ofNat 1690045649, Int.negSucc 438296912, Int.negSucc 216396832,
    Int.negSucc 337948468, Int.negSucc 72789576, Int.negSucc 35734126, Int.negSucc 4852780, Int.negSucc 1283504, Int.negSucc 100085, Int.negSucc 14036, Int.negSucc 433,
    Int.negSucc 16, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3088766233351, Int.negSucc 6862969771444, Int.ofNat 8715302879746, Int.negSucc 11802969403295, Int.ofNat 15680038744480, Int.negSucc 20144487358603, Int.ofNat 24236066223080, Int.negSucc 27323029184142,
    Int.ofNat 27933691642671, Int.negSucc 25450007955261, Int.ofNat 18930360087562, Int.negSucc 9291446613604, Int.negSucc 2092349981277, Int.ofNat 11933989362019, Int.negSucc 17320021681861, Int.ofNat 16306845232585,
    Int.negSucc 9707213409040, Int.ofNat 1328702724820, Int.ofNat 5218217830617, Int.negSucc 7670556043270, Int.ofNat 7301796201932, Int.negSucc 4834756506099, Int.ofNat 325459377214, Int.ofNat 4718020857096,
    Int.negSucc 6999587804675, Int.ofNat 3365499772967, Int.ofNat 2634516196329, Int.negSucc 4978558878879, Int.ofNat 2481102983872, Int.ofNat 1403736523635, Int.negSucc 2423517658937, Int.ofNat 984223424790,
    Int.ofNat 207489032341, Int.negSucc 852345955671, Int.ofNat 926859439887, Int.ofNat 52039653904, Int.negSucc 845752655447, Int.ofNat 298681068674, Int.ofNat 411290308540, Int.negSucc 268463919563,
    Int.negSucc 105547736835, Int.ofNat 167856639773, Int.ofNat 20816148517, Int.negSucc 116622432252, Int.negSucc 34786109422, Int.ofNat 68649187078, Int.ofNat 41925958844, Int.negSucc 12916197456,
    Int.negSucc 21762119278, Int.negSucc 11560001878, Int.ofNat 2064745, Int.ofNat 6798538086, Int.ofNat 3136925521, Int.ofNat 135819808, Int.negSucc 144547183, Int.negSucc 527886205,
    Int.negSucc 128062778, Int.negSucc 71197015, Int.negSucc 10416062, Int.negSucc 2921310, Int.negSucc 238947, Int.negSucc 34594, Int.negSucc 1092, Int.negSucc 43,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11000137544001, Int.ofNat 21979611077322, Int.negSucc 21942873386379, Int.ofNat 21663227299255, Int.negSucc 20928201332364, Int.ofNat 19409269017229, Int.negSucc 16727229376118, Int.ofNat 12741107853168,
    Int.negSucc 7242942915874, Int.ofNat 841847860178, Int.ofNat 5991806687789, Int.negSucc 11576340103829, Int.ofNat 14980822166827, Int.negSucc 14603449479655, Int.ofNat 10817505922425, Int.negSucc 4360025096873,
    Int.negSucc 2260867927794, Int.ofNat 6898242853300, Int.negSucc 8510518539469, Int.ofNat 6933016924159, Int.negSucc 3506870977729, Int.negSucc 1385185320045, Int.ofNat 5535374997061, Int.negSucc 6474988468005,
    Int.ofNat 3013358008431, Int.ofNat 2634516196329, Int.negSucc 5009775310651, Int.ofNat 2726992977560, Int.ofNat 1010531535481, Int.negSucc 2632146954841, Int.ofNat 1329257594501, Int.ofNat 301298182866,
    Int.negSucc 723435268558, Int.ofNat 789351721626, Int.negSucc 318310589278, Int.negSucc 654428877010, Int.ofNat 588391123540, Int.ofNat 258465114001, Int.negSucc 402367212346, Int.negSucc 44026185415,
    Int.ofNat 206740509296, Int.ofNat 30310103618, Int.negSucc 110531847250, Int.negSucc 61119286772, Int.ofNat 39597528572, Int.ofNat 51558349648, Int.ofNat 15930550543, Int.negSucc 15756621889,
    Int.negSucc 24441820627, Int.negSucc 6856701140, Int.ofNat 7685054982, Int.ofNat 4807552207, Int.ofNat 1415858980, Int.ofNat 142181166, Int.negSucc 745568215, Int.negSucc 208903920,
    Int.negSucc 134069365, Int.negSucc 21190139, Int.negSucc 6304943, Int.negSucc 540443, Int.negSucc 80705, Int.negSucc 2604, Int.negSucc 104, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2888277472363, Int.negSucc 5370525529217, Int.ofNat 4602313764874, Int.negSucc 3009144935166, Int.ofNat 1029309911316, Int.ofNat 1700566813873, Int.negSucc 4659298821183, Int.ofNat 7904320525336,
    Int.negSucc 10738903334548, Int.ofNat 12783713121990, Int.negSucc 13356928618858, Int.ofNat 11955317245939, Int.negSucc 8651086962232, Int.ofNat 3607356873214, Int.ofNat 1703480743303, Int.negSucc 6362336107795,
    Int.ofNat 8587472009992, Int.negSucc 8229586445978, Int.ofNat 5268447044080, Int.negSucc 823459379836, Int.negSucc 3511866715534, Int.ofNat 6360405176975, Int.negSucc 5689762524919, Int.ofNat 1867045130818,
    Int.ofNat 2869042248353, Int.negSucc 4978558878879, Int.ofNat 2726992977560, Int.ofNat 818773639618, Int.negSucc 2495241239071, Int.ofNat 1689490921377, Int.ofNat 118801460408, Int.negSucc 737389944227,
    Int.ofNat 604032532583, Int.negSucc 533156814421, Int.negSucc 177208076716, Int.ofNat 725589497712, Int.negSucc 186440328605, Int.negSucc 397527491678, Int.ofNat 204322577360, Int.ofNat 137607894864,
    Int.negSucc 57229148963, Int.negSucc 33340464377, Int.negSucc 35782997914, Int.negSucc 25846530592, Int.ofNat 31796130280, Int.ofNat 54974933106, Int.ofNat 3878366236, Int.negSucc 35249849593,
    Int.negSucc 16941328872, Int.ofNat 5486911710, Int.ofNat 6067476486, Int.ofNat 3602477380, Int.ofNat 804240000, Int.negSucc 924502966, Int.negSucc 313588151, Int.negSucc 238814021,
    Int.negSucc 40909951, Int.negSucc 12918506, Int.negSucc 1159301, Int.negSucc 178426, Int.negSucc 5883, Int.negSucc 239, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4754901005875, Int.negSucc 9724900778700, Int.ofNat 9935764633315, Int.negSucc 10493807382769, Int.ofNat 10862352973657, Int.negSucc 11309218138271, Int.ofNat 11189662325461, Int.negSucc 10708795269808,
    Int.ofNat 9225007097835, Int.negSucc 7012227992752, Int.ofNat 3755137822451, Int.negSucc 25637855746, Int.negSucc 3802088671803, Int.ofNat 6902191139534, Int.negSucc 8409759112378, Int.ofNat 8031159183166,
    Int.negSucc 5411852873477, Int.ofNat 1626850260381, Int.ofNat 2598672059742, Int.negSucc 5544271050030, Int.ofNat 6191346173966, Int.negSucc 4185337074969, Int.ofNat 20796758596, Int.ofNat 3572304091923,
    Int.negSucc 4687946502478, Int.ofNat 2481102983872, Int.ofNat 1010531535481, Int.negSucc 2495241239071, Int.ofNat 1850151771463, Int.negSucc 198383062221, Int.negSucc 854935184543, Int.ofNat 723918794115,
    Int.negSucc 551113565284, Int.ofNat 150154859471, Int.ofNat 681282070357, Int.negSucc 661550899896, Int.negSucc 253946618502, Int.ofNat 543616423760, Int.negSucc 22139437697, Int.negSucc 225100457485,
    Int.ofNat 91350366807, Int.ofNat 44433178699, Int.negSucc 105714318388, Int.negSucc 18685880696, Int.ofNat 89192517660, Int.ofNat 34807691221, Int.negSucc 37027474084, Int.negSucc 27716872271,
    Int.negSucc 1527392394, Int.ofNat 5821620179, Int.ofNat 6667460444, Int.ofNat 2021132891, Int.negSucc 934688507, Int.negSucc 427278458, Int.negSucc 402723743, Int.negSucc 75043713,
    Int.negSucc 25155456, Int.negSucc 2360884, Int.negSucc 374216, Int.negSucc 12608, Int.negSucc 521, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3302695197044, Int.ofNat 6556427874575, Int.negSucc 6162378692094, Int.ofNat 5639012908030, Int.negSucc 4678565377202, Int.ofNat 3533499183974, Int.negSucc 1857325435022, Int.ofNat 45699614829,
    Int.ofNat 2199082135149, Int.negSucc 4233657956978, Int.ofNat 6205523764757, Int.negSucc 7281259284892, Int.ofNat 7513847360090, Int.negSucc 6316856383408, Int.ofNat 3961416830567, Int.negSucc 766244461846,
    Int.negSucc 2620068604881, Int.ofNat 4964219326384, Int.negSucc 5886630549892, Int.ofNat 4471007735863, Int.negSucc 1609359150449, Int.negSucc 1866994043518, Int.ofNat 4183598960216, Int.negSucc 3865337969620,
    Int.ofNat 1595974288960, Int.ofNat 1403736523635, Int.negSucc 2632146954841, Int.ofNat 1689490921377, Int.negSucc 198383062221, Int.negSucc 922317174076, Int.ofNat 979616526323, Int.negSucc 462970417154,
    Int.ofNat 101989089770, Int.ofNat 512512209759, Int.negSucc 845671643254, Int.negSucc 22593453375, Int.ofNat 750912034238, Int.negSucc 222105841338, Int.negSucc 362100387768, Int.ofNat 219087754508,
    Int.ofNat 131444396366, Int.negSucc 167921224999, Int.negSucc 77862370844, Int.ofNat 101069548695, Int.ofNat 65837494228, Int.negSucc 23561950646, Int.negSucc 34180063715, Int.negSucc 14100864756,
    Int.ofNat 2622791724, Int.ofNat 10169684760, Int.ofNat 3939203604, Int.negSucc 571251455, Int.negSucc 514135341, Int.negSucc 643464978, Int.negSucc 130947913, Int.negSucc 46597439,
    Int.negSucc 4568536, Int.negSucc 745265, Int.negSucc 25650, Int.negSucc 1079, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1491823848220, Int.ofNat 3122438579168, Int.negSucc 3366752381579, Int.ofNat 3849721327854, Int.negSucc 4402621525751, Int.ofNat 5053973526369, Int.negSucc 5668035592070, Int.ofNat 6096321806617,
    Int.negSucc 6287664099971, Int.ofNat 5897417258208, Int.negSucc 5082906028498, Int.ofNat 3423578895584, Int.negSucc 1471448326551, Int.negSucc 1022461580170, Int.ofNat 3087937010857, Int.negSucc 4693045992034,
    Int.ofNat 4974612742690, Int.negSucc 3945520116402, Int.ofNat 1804053386124, Int.ofNat 984195822804, Int.negSucc 2998756406135, Int.ofNat 3814462220712, Int.negSucc 2613383871265, Int.ofNat 309646897730,
    Int.ofNat 1678851843539, Int.negSucc 2423517658937, Int.ofNat 1329257594501, Int.ofNat 118801460408, Int.negSucc 854935184543, Int.ofNat 979616526323, Int.negSucc 410899986185, Int.negSucc 97087517498,
    Int.ofNat 332917565356, Int.negSucc 682637905913, Int.ofNat 224868416507, Int.ofNat 661332718597, Int.negSucc 414664931028, Int.negSucc 328744663758, Int.ofNat 314560938081, Int.ofNat 141894381998,
    Int.negSucc 189231143336, Int.negSucc 103613071278, Int.ofNat 80017406305, Int.ofNat 78227981795, Int.ofNat 7049029457, Int.negSucc 29648068342, Int.negSucc 31062876458, Int.negSucc 5008727425,
    Int.ofNat 13136064605, Int.ofNat 6600721088, Int.ofNat 437717438, Int.negSucc 511157881, Int.negSucc 974961433, Int.negSucc 217609865, Int.negSucc 82183768, Int.negSucc 8407314,
    Int.negSucc 1410581, Int.negSucc 49591, Int.negSucc 2123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2419549173267, Int.negSucc 4936712679583, Int.ofNat 4746862538197, Int.negSucc 4719678533689, Int.ofNat 4353326111660, Int.negSucc 4058985213941, Int.ofNat 3354415966216, Int.negSucc 2609851133318,
    Int.ofNat 1453190078616, Int.negSucc 217797718733, Int.negSucc 1215991323115, Int.ofNat 2568170811326, Int.negSucc 3601253829297, Int.ofNat 4204802087534, Int.negSucc 3904121194855, Int.ofNat 3007107001819,
    Int.negSucc 1218457588070, Int.negSucc 630885420496, Int.ofNat 2329562682118, Int.negSucc 3112376146653, Int.ofNat 2636040446413, Int.negSucc 1316461850845, Int.negSucc 595694662030, Int.ofNat 1733230354037,
    Int.negSucc 1820481406874, Int.ofNat 984223424790, Int.ofNat 301298182866, Int.negSucc 737389944227, Int.ofNat 723918794115, Int.negSucc 462970417154, Int.negSucc 97087517498, Int.ofNat 256853019821,
    Int.negSucc 446964399368, Int.ofNat 414285710805, Int.ofNat 340184790138, Int.negSucc 570764894120, Int.negSucc 74152451058, Int.ofNat 369158376858, Int.ofNat 9456753618, Int.negSucc 168444615812,
    Int.negSucc 52686193592, Int.ofNat 29089908884, Int.ofNat 52024095636, Int.ofNat 50161378801, Int.negSucc 7714358137, Int.negSucc 48969887924, Int.negSucc 18110928335, Int.ofNat 14111225284,
    Int.ofNat 9878697045, Int.ofNat 2395186495, Int.negSucc 327923777, Int.negSucc 1402239027, Int.negSucc 344780716, Int.negSucc 138119130, Int.negSucc 14724273, Int.negSucc 2539337,
    Int.negSucc 91185, Int.negSucc 3972, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 123595631184, Int.ofNat 263128520726, Int.negSucc 2723120222, Int.negSucc 216821746362, Int.ofNat 717751702290, Int.negSucc 1139269375380, Int.ofNat 1819157157818, Int.negSucc 2323392838470,
    Int.ofNat 2981542881542, Int.negSucc 3296429792199, Int.ofNat 3553596414688, Int.negSucc 3298524530930, Int.ofNat 2756515803652, Int.negSucc 1744683759577, Int.ofNat 435897892489, Int.ofNat 857325461986,
    Int.negSucc 2073997575546, Int.ofNat 2524399199824, Int.negSucc 2469625086700, Int.ofNat 1484238490864, Int.negSucc 215089247634, Int.negSucc 956194367943, Int.ofNat 1683909690161, Int.negSucc 1341152627928,
    Int.ofNat 711384559928, Int.ofNat 207489032341, Int.negSucc 723435268558, Int.ofNat 604032532583, Int.negSucc 551113565284, Int.ofNat 101989089770, Int.ofNat 332917565356, Int.negSucc 446964399368,
    Int.ofNat 485430484747, Int.ofNat 56805272108, Int.negSucc 673265958572, Int.ofNat 294348304966, Int.ofNat 394713441203, Int.negSucc 258693708488, Int.negSucc 124009924360, Int.ofNat 92498706010,
    Int.negSucc 36141886695, Int.negSucc 24441876983, Int.ofNat 95570157910, Int.ofNat 35160724422, Int.negSucc 62793453916, Int.negSucc 36810150033, Int.ofNat 11448308529, Int.ofNat 13452514846,
    Int.ofNat 5569456220, Int.ofNat 143471180, Int.negSucc 1916686385, Int.negSucc 521404256, Int.negSucc 221351494, Int.negSucc 24557983, Int.negSucc 4350924, Int.negSucc 159574,
    Int.negSucc 7075, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1439417816329, Int.ofNat 2886267869077, Int.negSucc 2932341735229, Int.ofNat 2965386239785, Int.negSucc 3026254920478, Int.ofNat 2990009701441, Int.negSucc 2960909170265, Int.ofNat 2703912175130,
    Int.negSucc 2438957736298, Int.ofNat 1816170399118, Int.negSucc 1222694487054, Int.ofNat 249390851949, Int.ofNat 542321560978, Int.negSucc 1507488155329, Int.ofNat 2043328454432, Int.negSucc 2347336663324,
    Int.ofNat 2115689887605, Int.negSucc 1375596029727, Int.ofNat 480388088411, Int.ofNat 684736845458, Int.negSucc 1268652127679, Int.ofNat 1577250816271, Int.negSucc 1155633949282, Int.ofNat 380151911973,
    Int.ofNat 244374140151, Int.negSucc 852345955671, Int.ofNat 789351721626, Int.negSucc 533156814421, Int.ofNat 150154859471, Int.ofNat 512512209759, Int.negSucc 682637905913, Int.ofNat 414285710805,
    Int.ofNat 56805272108, Int.negSucc 709298719080, Int.ofNat 563754703416, Int.ofNat 405673414245, Int.negSucc 565745351907, Int.negSucc 79467236601, Int.ofNat 305197734249, Int.negSucc 96347764395,
    Int.negSucc 146238659987, Int.ofNat 131889553455, Int.ofNat 97435601470, Int.negSucc 67690611395, Int.negSucc 60056812288, Int.ofNat 3824254260, Int.ofNat 16854403755, Int.ofNat 10108602435,
    Int.ofNat 1006001267, Int.negSucc 2493722961, Int.negSucc 753444057, Int.negSucc 338499488, Int.negSucc 39029164, Int.negSucc 7099918, Int.negSucc 265956, Int.negSucc 12007,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 711635810796, Int.negSucc 1502572864095, Int.ofNat 1302729996456, Int.negSucc 1249866784105, Int.ofNat 920895260949, Int.negSucc 707987423972, Int.ofNat 245620763112, Int.ofNat 137235350228,
    Int.negSucc 680391944507, Int.ofNat 1163202121694, Int.negSucc 1616776090971, Int.ofNat 1996523613168, Int.negSucc 2074901466364, Int.ofNat 2065564508422, Int.negSucc 1543745019213, Int.ofNat 1016520614967,
    Int.negSucc 69782518753, Int.negSucc 650010175082, Int.ofNat 1307651851140, Int.negSucc 1553568200239, Int.ofNat 1257558804207, Int.negSucc 778594373319, Int.negSucc 111738666285, Int.ofNat 667554630824,
    Int.negSucc 983300008084, Int.ofNat 926859439887, Int.negSucc 318310589278, Int.negSucc 177208076716, Int.ofNat 681282070357, Int.negSucc 845671643254, Int.ofNat 224868416507, Int.ofNat 340184790138,
    Int.negSucc 673265958572, Int.ofNat 563754703416, Int.ofNat 408912876714, Int.negSucc 770608890053, Int.negSucc 49998822073, Int.ofNat 518093368354, Int.negSucc 138669330075, Int.negSucc 289485935266,
    Int.ofNat 152153900530, Int.ofNat 171686187116, Int.negSucc 61242828758, Int.negSucc 85705546601, Int.negSucc 9157304674, Int.ofNat 19591408398, Int.ofNat 15956645264, Int.ofNat 2324913100,
    Int.negSucc 3094642490, Int.negSucc 1041461385, Int.negSucc 494238892, Int.negSucc 59135796, Int.negSucc 11040228, Int.negSucc 422401, Int.negSucc 19423, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 640825802758, Int.negSucc 1212147385531, Int.ofNat 1363661624595, Int.negSucc 1362074095967, Int.ofNat 1579719640648, Int.negSucc 1601856883846, Int.ofNat 1828686550208, Int.negSucc 1793863833309,
    Int.ofNat 1921401042432, Int.negSucc 1721280820855, Int.ofNat 1610598583957, Int.negSucc 1166633035628, Int.ofNat 737937430864, Int.negSucc 118309755089, Int.negSucc 504349572530, Int.ofNat 993645004385,
    Int.negSucc 1425688041249, Int.ofNat 1379272710060, Int.negSucc 1226332625775, Int.ofNat 595096656209, Int.ofNat 48803378085, Int.negSucc 639706993097, Int.ofNat 1079323602576, Int.negSucc 908243115033,
    Int.ofNat 611722619657, Int.ofNat 52039653904, Int.negSucc 654428877010, Int.ofNat 725589497712, Int.negSucc 661550899896, Int.negSucc 22593453375, Int.ofNat 661332718597, Int.negSucc 570764894120,
    Int.ofNat 294348304966, Int.ofNat 405673414245, Int.negSucc 770608890053, Int.negSucc 40126521720, Int.ofNat 651362336588, Int.negSucc 160948243955, Int.negSucc 417373221621, Int.ofNat 157190436646,
    Int.ofNat 245757644037, Int.negSucc 45073587906, Int.negSucc 110929135348, Int.negSucc 26506708632, Int.ofNat 21309016575, Int.ofNat 22799238658, Int.ofNat 4092211578, Int.negSucc 3673180195,
    Int.negSucc 1378513992, Int.negSucc 689361282, Int.negSucc 85462656, Int.negSucc 16367045, Int.negSucc 639637, Int.negSucc 29967, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 680755558389, Int.ofNat 1367777803658, Int.negSucc 1320987436170, Int.ofNat 1270810069848, Int.negSucc 1177204132999, Int.ofNat 1034780942948, Int.negSucc 874419775421, Int.ofNat 600807811347,
    Int.negSucc 362841265017, Int.negSucc 45474105708, Int.ofNat 324491157321, Int.negSucc 780125510308, Int.ofNat 982708101875, Int.negSucc 1279054346870, Int.ofNat 1236141879472, Int.negSucc 1133269145377,
    Int.ofNat 773778087411, Int.negSucc 239572554989, Int.negSucc 217134920237, Int.ofNat 795366543714, Int.negSucc 903347582079, Int.ofNat 938939334165, Int.negSucc 538955223911, Int.negSucc 44012082312,
    Int.ofNat 417112363283, Int.negSucc 845752655447, Int.ofNat 588391123540, Int.negSucc 186440328605, Int.negSucc 253946618502, Int.ofNat 750912034238, Int.negSucc 414664931028, Int.negSucc 74152451058,
    Int.ofNat 394713441203, Int.negSucc 565745351907, Int.negSucc 49998822073, Int.ofNat 651362336588, Int.negSucc 167464385357, Int.negSucc 492872700223, Int.ofNat 154353138899, Int.ofNat 305631508274,
    Int.negSucc 24827120952, Int.negSucc 132802526994, Int.negSucc 45770429363, Int.ofNat 21930158453, Int.ofNat 30063335215, Int.ofNat 6200560068, Int.negSucc 4185412559, Int.negSucc 1749031474,
    Int.negSucc 918941199, Int.negSucc 117853288, Int.negSucc 23142927, Int.negSucc 923920, Int.negSucc 44118, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 162169257974, Int.ofNat 246705116344, Int.negSucc 381757583978, Int.ofNat 363325542095, Int.negSucc 544542501450, Int.ofNat 578190490711, Int.negSucc 775152239397, Int.ofNat 837111363054,
    Int.negSucc 986867584321, Int.ofNat 1028048868498, Int.negSucc 1034146472603, Int.ofNat 987531510184, Int.negSucc 758849078818, Int.ofNat 583506859795, Int.negSucc 129473340120, Int.negSucc 116028096561,
    Int.ofNat 585129287123, Int.negSucc 719131306137, Int.ofNat 843545571632, Int.negSucc 705095755702, Int.ofNat 307234400896, Int.negSucc 15034379095, Int.negSucc 529142351660, Int.ofNat 588210499706,
    Int.negSucc 590888240044, Int.ofNat 298681068674, Int.ofNat 258465114001, Int.negSucc 397527491678, Int.ofNat 543616423760, Int.negSucc 222105841338, Int.negSucc 328744663758, Int.ofNat 369158376858,
    Int.negSucc 258693708488, Int.negSucc 79467236601, Int.ofNat 518093368354, Int.negSucc 160948243955, Int.negSucc 492872700223, Int.ofNat 152171509376, Int.ofNat 339104449586, Int.negSucc 8206726293,
    Int.negSucc 148832987703, Int.negSucc 63462834315, Int.ofNat 21698880748, Int.ofNat 36982024503, Int.ofNat 8439345169, Int.negSucc 4599759561, Int.negSucc 2129207889, Int.negSucc 1171202132,
    Int.negSucc 155130353, Int.negSucc 31223776, Int.negSucc 1273511, Int.negSucc 62004, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 420258163635, Int.negSucc 756727713472, Int.ofNat 836490440223, Int.negSucc 736870578967, Int.ofNat 810296641698, Int.negSucc 671731117860, Int.ofNat 722258937362, Int.negSucc 518259011822,
    Int.ofNat 520244697662, Int.negSucc 239842868646, Int.ofNat 174576931557, Int.ofNat 145874814238, Int.negSucc 263034570155, Int.ofNat 512245832502, Int.negSucc 612629076613, Int.ofNat 629417335157,
    Int.negSucc 620898084733, Int.ofNat 322862887765, Int.negSucc 188284066564, Int.negSucc 249028894034, Int.ofNat 373265964642, Int.negSucc 534676848911, Int.ofNat 475592981347, Int.negSucc 143342424495,
    Int.negSucc 29245509558, Int.ofNat 411290308540, Int.negSucc 402367212346, Int.ofNat 204322577360, Int.negSucc 22139437697, Int.negSucc 362100387768, Int.ofNat 314560938081, Int.ofNat 9456753618,
    Int.negSucc 124009924360, Int.ofNat 305197734249, Int.negSucc 138669330075, Int.negSucc 417373221621, Int.ofNat 154353138899, Int.ofNat 339104449586, Int.negSucc 1804616884, Int.negSucc 157283496334,
    Int.negSucc 75939020872, Int.ofNat 21092085999, Int.ofNat 42716708167, Int.ofNat 10520790628, Int.negSucc 4903165020, Int.negSucc 2489139113, Int.negSucc 1427659844, Int.negSucc 194970435,
    Int.negSucc 40207883, Int.negSucc 1675673, Int.negSucc 83216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15566296153, Int.ofNat 93721408517, Int.negSucc 4472028380, Int.ofNat 31537427449, Int.ofNat 74282379066, Int.negSucc 90896062246, Int.ofNat 196837765511, Int.negSucc 259537366744,
    Int.ofNat 335609095763, Int.negSucc 431437255057, Int.ofNat 431580722359, Int.negSucc 524217313913, Int.ofNat 401325812349, Int.negSucc 438384774466, Int.ofNat 188563595658, Int.negSucc 136976250462,
    Int.negSucc 142937525432, Int.ofNat 247888263885, Int.negSucc 363781523279, Int.ofNat 418004306712, Int.negSucc 235496713369, Int.ofNat 170128793988, Int.ofNat 146798926876, Int.negSucc 245870485267,
    Int.ofNat 287280253928, Int.negSucc 268463919563, Int.negSucc 44026185415, Int.ofNat 137607894864, Int.negSucc 225100457485, Int.ofNat 219087754508, Int.ofNat 141894381998, Int.negSucc 168444615812,
    Int.ofNat 92498706010, Int.negSucc 96347764395, Int.negSucc 289485935266, Int.ofNat 157190436646, Int.ofNat 305631508274, Int.negSucc 8206726293, Int.negSucc 157283496334, Int.negSucc 80440248128,
    Int.ofNat 20623815513, Int.ofNat 46510768209, Int.ofNat 12134375413, Int.negSucc 5100654127, Int.negSucc 2796503244, Int.negSucc 1664888523, Int.negSucc 234025068, Int.negSucc 49432461,
    Int.negSucc 2105333, Int.negSucc 106687, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 185735240909, Int.ofNat 283034279638, Int.negSucc 376097190601, Int.ofNat 286936717841, Int.negSucc 383429882840, Int.ofNat 284200896407, Int.negSucc 373909541874, Int.ofNat 254895542442,
    Int.negSucc 317767257861, Int.ofNat 176034179935, Int.negSucc 187265297984, Int.ofNat 38607406022, Int.ofNat 15921183047, Int.negSucc 126040817572, Int.ofNat 227008954539, Int.negSucc 232485579676,
    Int.ofNat 317209168991, Int.negSucc 183779224943, Int.ofNat 180300692893, Int.ofNat 14292557887, Int.negSucc 110091285169, Int.ofNat 175300768688, Int.negSucc 261860286424, Int.ofNat 94865043114,
    Int.negSucc 65959840289, Int.negSucc 105547736835, Int.ofNat 206740509296, Int.negSucc 57229148963, Int.ofNat 91350366807, Int.ofNat 131444396366, Int.negSucc 189231143336, Int.negSucc 52686193592,
    Int.negSucc 36141886695, Int.negSucc 146238659987, Int.ofNat 152153900530, Int.ofNat 245757644037, Int.negSucc 24827120952, Int.negSucc 148832987703, Int.negSucc 75939020872, Int.ofNat 20623815513,
    Int.ofNat 47838220057, Int.ofNat 13016764928, Int.negSucc 5208184002, Int.negSucc 3021169084, Int.negSucc 1857827325, Int.negSucc 268324694, Int.negSucc 58034052, Int.negSucc 2526399,
    Int.negSucc 130691, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41096575224, Int.negSucc 91346942786, Int.ofNat 73576735686, Int.negSucc 66231802407, Int.ofNat 46924164730, Int.negSucc 14733334517, Int.ofNat 1468739074, Int.ofNat 61275684756,
    Int.negSucc 58697716768, Int.ofNat 148571455507, Int.negSucc 118126373292, Int.ofNat 214642617112, Int.negSucc 147501599635, Int.ofNat 211116060894, Int.negSucc 115564296068, Int.ofNat 103557654741,
    Int.negSucc 21171638599, Int.negSucc 74249326932, Int.ofNat 76377994122, Int.negSucc 193347226051, Int.ofNat 86519708232, Int.negSucc 118955017926, Int.ofNat 552153105, Int.ofNat 94825942793,
    Int.negSucc 46741045987, Int.ofNat 167856639773, Int.ofNat 30310103618, Int.negSucc 33340464377, Int.ofNat 44433178699, Int.negSucc 167921224999, Int.negSucc 103613071278, Int.ofNat 29089908884,
    Int.negSucc 24441876983, Int.ofNat 131889553455, Int.ofNat 171686187116, Int.negSucc 45073587906, Int.negSucc 132802526994, Int.negSucc 63462834315, Int.ofNat 21092085999, Int.ofNat 46510768209,
    Int.ofNat 13016764928, Int.negSucc 5241821117, Int.negSucc 3139847456, Int.negSucc 1984043265, Int.negSucc 293917435, Int.negSucc 65072280, Int.negSucc 2896116, Int.negSucc 153005,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68028279878, Int.negSucc 70238725584, Int.ofNat 138763187163, Int.negSucc 77315085223, Int.ofNat 144429413031, Int.negSucc 88533593975, Int.ofNat 145485423163, Int.negSucc 97507984639,
    Int.ofNat 129623567235, Int.negSucc 94696366449, Int.ofNat 83626464595, Int.negSucc 70882073981, Int.ofNat 3872115969, Int.negSucc 25315475553, Int.negSucc 87983520623, Int.ofNat 25521017404,
    Int.negSucc 138421221546, Int.ofNat 51487536326, Int.negSucc 90977855100, Int.ofNat 36177309388, Int.ofNat 42412741487, Int.ofNat 7459351535, Int.ofNat 136549685826, Int.ofNat 10559775165,
    Int.ofNat 58800933717, Int.ofNat 20816148517, Int.negSucc 110531847250, Int.negSucc 35782997914, Int.negSucc 105714318388, Int.negSucc 77862370844, Int.ofNat 80017406305, Int.ofNat 52024095636,
    Int.ofNat 95570157910, Int.ofNat 97435601470, Int.negSucc 61242828758, Int.negSucc 110929135348, Int.negSucc 45770429363, Int.ofNat 21698880748, Int.ofNat 42716708167, Int.ofNat 12134375413,
    Int.negSucc 5208184002, Int.negSucc 3139847456, Int.negSucc 2027972290, Int.negSucc 307607901, Int.negSucc 69695271, Int.negSucc 3171937, Int.negSucc 171220, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38059959075, Int.ofNat 22331408244, Int.negSucc 75026816730, Int.ofNat 13095359753, Int.negSucc 70870177162, Int.negSucc 5862849408, Int.negSucc 61351995576, Int.negSucc 33895450815,
    Int.negSucc 43936721266, Int.negSucc 66081690141, Int.negSucc 18106344929, Int.negSucc 89873986733, Int.ofNat 11981494862, Int.negSucc 85648303483, Int.ofNat 36945182806, Int.negSucc 37667907842,
    Int.ofNat 46990473571, Int.ofNat 42963696052, Int.ofNat 40654131266, Int.ofNat 101516197984, Int.ofNat 26211996741, Int.ofNat 69318870751, Int.ofNat 6471143672, Int.negSucc 47150039318,
    Int.negSucc 28792392620, Int.negSucc 116622432252, Int.negSucc 61119286772, Int.negSucc 25846530592, Int.negSucc 18685880696, Int.ofNat 101069548695, Int.ofNat 78227981795, Int.ofNat 50161378801,
    Int.ofNat 35160724422, Int.negSucc 67690611395, Int.negSucc 85705546601, Int.negSucc 26506708632, Int.ofNat 21930158453, Int.ofNat 36982024503, Int.ofNat 10520790628, Int.negSucc 5100654127,
    Int.negSucc 3021169084, Int.negSucc 1984043265, Int.negSucc 307607901, Int.negSucc 71307572, Int.negSucc 3319469, Int.negSucc 183165, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29819633533, Int.negSucc 23235364464, Int.negSucc 59811855401, Int.negSucc 17736584758, Int.negSucc 59371335461, Int.negSucc 6677232334, Int.negSucc 55414886921, Int.ofNat 9471557549,
    Int.negSucc 43377469141, Int.ofNat 28715431606, Int.negSucc 18680410746, Int.ofNat 46734027021, Int.ofNat 19014147613, Int.ofNat 57256723032, Int.ofNat 59384837416, Int.ofNat 54317517596,
    Int.ofNat 78276213922, Int.ofNat 35460317554, Int.ofNat 48897566182, Int.ofNat 3492478622, Int.negSucc 26811512063, Int.negSucc 32962395225, Int.negSucc 91094092946, Int.negSucc 55367705730,
    Int.negSucc 65670436956, Int.negSucc 34786109422, Int.ofNat 39597528572, Int.ofNat 31796130280, Int.ofNat 89192517660, Int.ofNat 65837494228, Int.ofNat 7049029457, Int.negSucc 7714358137,
    Int.negSucc 62793453916, Int.negSucc 60056812288, Int.negSucc 9157304674, Int.ofNat 21309016575, Int.ofNat 30063335215, Int.ofNat 8439345169, Int.negSucc 4903165020, Int.negSucc 2796503244,
    Int.negSucc 1857827325, Int.negSucc 293917435, Int.negSucc 69695271, Int.negSucc 3319469, Int.negSucc 187328, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22084156752, Int.ofNat 14737521504, Int.ofNat 45946336792, Int.ofNat 19556318872, Int.ofNat 50782699504, Int.ofNat 28953897742, Int.ofNat 57072463572, Int.ofNat 41768318087,
    Int.ofNat 61904586047, Int.ofNat 54659484237, Int.ofNat 61175474894, Int.ofNat 60904246704, Int.ofNat 50564713570, Int.ofNat 50990954310, Int.ofNat 27707680006, Int.ofNat 17746796574,
    Int.negSucc 4866826543, Int.negSucc 33075156919, Int.negSucc 37489475010, Int.negSucc 73810088479, Int.negSucc 53988725725, Int.negSucc 65368441575, Int.negSucc 38339477336, Int.ofNat 1486519967,
    Int.ofNat 8940533944, Int.ofNat 68649187078, Int.ofNat 51558349648, Int.ofNat 54974933106, Int.ofNat 34807691221, Int.negSucc 23561950646, Int.negSucc 29648068342, Int.negSucc 48969887924,
    Int.negSucc 36810150033, Int.ofNat 3824254260, Int.ofNat 19591408398, Int.ofNat 22799238658, Int.ofNat 6200560068, Int.negSucc 4599759561, Int.negSucc 2489139113, Int.negSucc 1664888523,
    Int.negSucc 268324694, Int.negSucc 65072280, Int.negSucc 3171937, Int.negSucc 183165, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24585148320, Int.ofNat 56775683526, Int.ofNat 48611085396, Int.ofNat 54808855914, Int.ofNat 46351426822, Int.ofNat 49930644282, Int.ofNat 40693265661, Int.ofNat 40535202031,
    Int.ofNat 29135340454, Int.ofNat 25069875838, Int.ofNat 9421020354, Int.ofNat 3326367060, Int.negSucc 18160698862, Int.negSucc 21863777767, Int.negSucc 47471383878, Int.negSucc 43406002052,
    Int.negSucc 64660530280, Int.negSucc 50893751919, Int.negSucc 52939762717, Int.negSucc 35584694122, Int.negSucc 7817806528, Int.ofNat 571708464, Int.ofNat 45654692027, Int.ofNat 37136664167,
    Int.ofNat 60259563877, Int.ofNat 41925958844, Int.ofNat 15930550543, Int.ofNat 3878366236, Int.negSucc 37027474084, Int.negSucc 34180063715, Int.negSucc 31062876458, Int.negSucc 18110928335,
    Int.ofNat 11448308529, Int.ofNat 16854403755, Int.ofNat 15956645264, Int.ofNat 4092211578, Int.negSucc 4185412559, Int.negSucc 2129207889, Int.negSucc 1427659844, Int.negSucc 234025068,
    Int.negSucc 58034052, Int.negSucc 2896116, Int.negSucc 171220, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1369922275, Int.negSucc 10986195682, Int.ofNat 709301712, Int.negSucc 15091779264, Int.negSucc 5316734263, Int.negSucc 23101184943, Int.negSucc 14959260349, Int.negSucc 34183761843,
    Int.negSucc 27021039562, Int.negSucc 46102596272, Int.negSucc 38844665483, Int.negSucc 54437488204, Int.negSucc 45997508271, Int.negSucc 52723777282, Int.negSucc 43073914072, Int.negSucc 34966585725,
    Int.negSucc 26394107410, Int.negSucc 1360138807, Int.ofNat 1633672692, Int.ofNat 35432542292, Int.ofNat 29171000223, Int.ofNat 51761793356, Int.ofNat 38114520950, Int.ofNat 30696263667,
    Int.ofNat 18120015409, Int.negSucc 12916197456, Int.negSucc 15756621889, Int.negSucc 35249849593, Int.negSucc 27716872271, Int.negSucc 14100864756, Int.negSucc 5008727425, Int.ofNat 14111225284,
    Int.ofNat 13452514846, Int.ofNat 10108602435, Int.ofNat 2324913100, Int.negSucc 3673180195, Int.negSucc 1749031474, Int.negSucc 1171202132, Int.negSucc 194970435, Int.negSucc 49432461,
    Int.negSucc 2526399, Int.negSucc 153005, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 23880702038, Int.negSucc 38659829906, Int.negSucc 47870128778, Int.negSucc 39599041035, Int.negSucc 47759089910, Int.negSucc 40709100925, Int.negSucc 46120253384, Int.negSucc 40451029824,
    Int.negSucc 40887811819, Int.negSucc 36675726193, Int.negSucc 29752971724, Int.negSucc 27235779399, Int.negSucc 11448664416, Int.negSucc 11293860277, Int.ofNat 12142044917, Int.ofNat 8857392155,
    Int.ofNat 34058407540, Int.ofNat 26594816600, Int.ofNat 43130015711, Int.ofNat 32533958191, Int.ofNat 30555933471, Int.ofNat 20588159615, Int.ofNat 651060419, Int.negSucc 3721673242,
    Int.negSucc 25148172490, Int.negSucc 21762119278, Int.negSucc 24441820627, Int.negSucc 16941328872, Int.negSucc 1527392394, Int.ofNat 2622791724, Int.ofNat 13136064605, Int.ofNat 9878697045,
    Int.ofNat 5569456220, Int.ofNat 1006001267, Int.negSucc 3094642490, Int.negSucc 1378513992, Int.negSucc 918941199, Int.negSucc 155130353, Int.negSucc 40207883, Int.negSucc 2105333,
    Int.negSucc 130691, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11421919162, Int.negSucc 16204981359, Int.negSucc 21831765387, Int.negSucc 13315157378, Int.negSucc 18637452945, Int.negSucc 7368354298, Int.negSucc 12894691544, Int.ofNat 1695837460,
    Int.negSucc 4369217773, Int.ofNat 13283217565, Int.ofNat 6467079126, Int.ofNat 25435852777, Int.ofNat 17770168217, Int.ofNat 34380380259, Int.ofNat 26016094270, Int.ofNat 35165774667,
    Int.ofNat 26818165922, Int.ofNat 24253813674, Int.ofNat 17471383604, Int.ofNat 3666439790, Int.ofNat 501083640, Int.negSucc 16592202189, Int.negSucc 14925114374, Int.negSucc 23145613710,
    Int.negSucc 17960876662, Int.negSucc 11560001878, Int.negSucc 6856701140, Int.ofNat 5486911710, Int.ofNat 5821620179, Int.ofNat 10169684760, Int.ofNat 6600721088, Int.ofNat 2395186495,
    Int.ofNat 143471180, Int.negSucc 2493722961, Int.negSucc 1041461385, Int.negSucc 689361282, Int.negSucc 117853288, Int.negSucc 31223776, Int.negSucc 1675673, Int.negSucc 106687,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11068750791, Int.ofNat 10931744078, Int.ofNat 22930558745, Int.ofNat 12574728853, Int.ofNat 25089247826, Int.ofNat 15569960803, Int.ofNat 27903979309, Int.ofNat 19227286571,
    Int.ofNat 30084891322, Int.ofNat 22321890263, Int.ofNat 29794940816, Int.ofNat 23114344730, Int.ofNat 25074822799, Int.ofNat 19786937923, Int.ofNat 14890925348, Int.ofNat 11477492884,
    Int.ofNat 640526997, Int.negSucc 345908904, Int.negSucc 12913390972, Int.negSucc 11231552242, Int.negSucc 19077739380, Int.negSucc 15406302419, Int.negSucc 13945174331, Int.negSucc 10189166811,
    Int.negSucc 1494215000, Int.ofNat 2064745, Int.ofNat 7685054982, Int.ofNat 6067476486, Int.ofNat 6667460444, Int.ofNat 3939203604, Int.ofNat 437717438, Int.negSucc 327923777,
    Int.negSucc 1916686385, Int.negSucc 753444057, Int.negSucc 494238892, Int.negSucc 85462656, Int.negSucc 23142927, Int.negSucc 1273511, Int.negSucc 83216, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9669078515, Int.ofNat 23447876789, Int.ofNat 19242853969, Int.ofNat 22662993958, Int.ofNat 18802946430, Int.ofNat 20778960540, Int.ofNat 17583023189, Int.ofNat 17273780405,
    Int.ofNat 14972055301, Int.ofNat 11672381421, Int.ofNat 10429351464, Int.ofNat 3980770884, Int.ofNat 3905973189, Int.negSucc 4788456093, Int.negSucc 3660495155, Int.negSucc 12335553167,
    Int.negSucc 10129964668, Int.negSucc 15610650942, Int.negSucc 12766514556, Int.negSucc 12555529704, Int.negSucc 9935791802, Int.negSucc 4371809216, Int.negSucc 3067987993, Int.ofNat 3921689182,
    Int.ofNat 3270855748, Int.ofNat 6798538086, Int.ofNat 4807552207, Int.ofNat 3602477380, Int.ofNat 2021132891, Int.negSucc 571251455, Int.negSucc 511157881, Int.negSucc 1402239027,
    Int.negSucc 521404256, Int.negSucc 338499488, Int.negSucc 59135796, Int.negSucc 16367045, Int.negSucc 923920, Int.negSucc 62004, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1769839884, Int.ofNat 6071287947, Int.ofNat 2916046540, Int.ofNat 5096300676, Int.ofNat 1067821748, Int.ofNat 3126743749, Int.negSucc 1890051839, Int.ofNat 204520526,
    Int.negSucc 5624027199, Int.negSucc 3420098145, Int.negSucc 9432272921, Int.negSucc 7130409090, Int.negSucc 12194391858, Int.negSucc 9896899429, Int.negSucc 12602071132, Int.negSucc 10518703457,
    Int.negSucc 9798847161, Int.negSucc 8255558570, Int.negSucc 4257214132, Int.negSucc 3633296428, Int.ofNat 1790747866, Int.ofNat 1272649687, Int.ofNat 5280662864, Int.ofNat 3866530182,
    Int.ofNat 4619088922, Int.ofNat 3136925521, Int.ofNat 1415858980, Int.ofNat 804240000, Int.negSucc 934688507, Int.negSucc 514135341, Int.negSucc 974961433, Int.negSucc 344780716,
    Int.negSucc 221351494, Int.negSucc 39029164, Int.negSucc 11040228, Int.negSucc 639637, Int.negSucc 44118, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2927352420, Int.negSucc 8981051099, Int.negSucc 6106815075, Int.negSucc 9372902437, Int.negSucc 6801293621, Int.negSucc 9982924776, Int.negSucc 7742911410, Int.negSucc 10464322267,
    Int.negSucc 8587966062, Int.negSucc 10330816083, Int.negSucc 8864265452, Int.negSucc 9076518633, Int.negSucc 8082151611, Int.negSucc 6419173191, Int.negSucc 5970052973, Int.negSucc 2617710066,
    Int.negSucc 2774743787, Int.ofNat 1340226556, Int.ofNat 586687187, Int.ofNat 3996787344, Int.ofNat 2819668099, Int.ofNat 4269885065, Int.ofNat 3063002266, Int.ofNat 2425956790,
    Int.ofNat 1690045649, Int.ofNat 135819808, Int.ofNat 142181166, Int.negSucc 924502966, Int.negSucc 427278458, Int.negSucc 643464978, Int.negSucc 217609865, Int.negSucc 138119130,
    Int.negSucc 24557983, Int.negSucc 7099918, Int.negSucc 422401, Int.negSucc 29967, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3802737965, Int.negSucc 7290554516, Int.negSucc 7468013931, Int.negSucc 7172820292, Int.negSucc 7014974236, Int.negSucc 6854404821, Int.negSucc 6142396349, Int.negSucc 6193750404,
    Int.negSucc 4739548726, Int.negSucc 5047194554, Int.negSucc 2784496437, Int.negSucc 3362042402, Int.negSucc 457782824, Int.negSucc 1286035751, Int.ofNat 1789182129, Int.ofNat 771389002,
    Int.ofNat 3311817901, Int.ofNat 2224196819, Int.ofNat 3564881520, Int.ofNat 2595545062, Int.ofNat 2514456827, Int.ofNat 1886778777, Int.ofNat 838472020, Int.ofNat 702760586,
    Int.negSucc 438296912, Int.negSucc 144547183, Int.negSucc 745568215, Int.negSucc 313588151, Int.negSucc 402723743, Int.negSucc 130947913, Int.negSucc 82183768, Int.negSucc 14724273,
    Int.negSucc 4350924, Int.negSucc 265956, Int.negSucc 19423, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1534529643, Int.negSucc 1558103128, Int.negSucc 2927991025, Int.negSucc 1218187916, Int.negSucc 2502684759, Int.negSucc 559083603, Int.negSucc 1797021660, Int.ofNat 357645112,
    Int.negSucc 848714074, Int.ofNat 1399497649, Int.ofNat 235556169, Int.ofNat 2345530014, Int.ofNat 1259878317, Int.ofNat 2914373538, Int.ofNat 1965728220, Int.ofNat 2863778713,
    Int.ofNat 2128482595, Int.ofNat 2144075698, Int.ofNat 1700731917, Int.ofNat 1011369798, Int.ofNat 905999128, Int.negSucc 39790153, Int.ofNat 156775796, Int.negSucc 571674617,
    Int.negSucc 216396832, Int.negSucc 527886205, Int.negSucc 208903920, Int.negSucc 238814021, Int.negSucc 75043713, Int.negSucc 46597439, Int.negSucc 8407314, Int.negSucc 2539337,
    Int.negSucc 159574, Int.negSucc 12007, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r2_e0_M : List (List Int) := bx_LHA_4_r2_e0_p0 ++ bx_LHA_4_r2_e0_p1 ++ bx_LHA_4_r2_e0_p2 ++ bx_LHA_4_r2_e0_p3 ++ bx_LHA_4_r2_e0_p4 ++ bx_LHA_4_r2_e0_p5 ++ bx_LHA_4_r2_e0_p6
private def bx_LHA_4_r2_e0 : List (List Int) × Nat := (bx_LHA_4_r2_e0_M, 1283197186535322)
private def bx_LHA_4_r2 : List (List (List Int) × Nat) := [bx_LHA_4_r2_e0]

private def bx_LHA_4_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 5070213748281440801, Int.ofNat 10500348425037053888, Int.negSucc 10391867462349081619, Int.ofNat 7881007325612438744, Int.negSucc 3054374853034233193, Int.negSucc 1607665513174909492, Int.ofNat 3621612571983821085, Int.negSucc 2722695574207831793,
    Int.ofNat 623641174019024338, Int.ofNat 881931868881645191, Int.negSucc 1224636869071980488, Int.ofNat 860930950142865836, Int.negSucc 406174042783060029, Int.ofNat 135480779839539521, Int.negSucc 32314471349261134, Int.ofNat 5791198678966822,
    Int.negSucc 926944989463693, Int.ofNat 111169402100951, Int.ofNat 47220213357399, Int.negSucc 42975931545605, Int.negSucc 1690413157220, Int.ofNat 18976469557241, Int.negSucc 4446264059092, Int.negSucc 6642753840195,
    Int.ofNat 3461822292077, Int.ofNat 1551037939786, Int.negSucc 2020206774363, Int.ofNat 112119624889, Int.ofNat 994737725080, Int.negSucc 399038265681, Int.negSucc 416417650260, Int.ofNat 307548346554,
    Int.ofNat 134742370213, Int.negSucc 186803264478, Int.negSucc 12831546305, Int.ofNat 109513511797, Int.negSucc 21875106296, Int.negSucc 66262937417, Int.ofNat 31151045362, Int.ofNat 19836299277,
    Int.negSucc 15593777009, Int.negSucc 8415702875, Int.ofNat 10158769753, Int.ofNat 10076089297, Int.negSucc 6397996828, Int.negSucc 2126603988, Int.negSucc 7986432435, Int.ofNat 2133978031,
    Int.ofNat 4111693071, Int.ofNat 997725855, Int.ofNat 3377731886, Int.negSucc 2778006582, Int.negSucc 2198387062, Int.negSucc 588084844, Int.ofNat 505823743, Int.ofNat 574329155,
    Int.ofNat 554488496, Int.ofNat 214013422, Int.negSucc 183782445, Int.negSucc 12593604, Int.negSucc 149503306, Int.negSucc 17602112, Int.negSucc 34839813, Int.negSucc 3690027,
    Int.negSucc 4227883, Int.negSucc 389419, Int.negSucc 307644, Int.negSucc 24383, Int.negSucc 14240, Int.negSucc 962, Int.negSucc 430, Int.negSucc 24,
    Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 10500348425037053888, Int.negSucc 21328384699139124014, Int.ofNat 20257554930394536157, Int.negSucc 14587786564077002822, Int.ofNat 4916881353103728659, Int.ofNat 3907803566877646584, Int.negSucc 7355646012155899700, Int.ofNat 5238362943364840459,
    Int.negSucc 1020923561454582395, Int.negSucc 1869619360795726268, Int.ofNat 2450098213269642706, Int.negSucc 1685087091372851292, Int.ofNat 781913783374573058, Int.negSucc 256334062054658105, Int.ofNat 59870825763649172, Int.negSucc 10495005610813390,
    Int.ofNat 1667129754085811, Int.negSucc 192104926536875, Int.negSucc 98981258055219, Int.ofNat 84721874272284, Int.ofNat 4940898567386, Int.negSucc 38037230606822, Int.ofNat 8323389362641, Int.ofNat 13447310026316,
    Int.negSucc 6752992608413, Int.negSucc 3216901776817, Int.ofNat 3997538619990, Int.negSucc 163082457768, Int.negSucc 2010964598060, Int.ofNat 769040073172, Int.ofNat 855161353252, Int.negSucc 612944861255,
    Int.negSucc 269104883983, Int.ofNat 387583753979, Int.ofNat 26694660558, Int.negSucc 214156243271, Int.ofNat 48692211587, Int.ofNat 115908428367, Int.negSucc 78035536555, Int.negSucc 37853934265,
    Int.ofNat 33210481000, Int.ofNat 16919296257, Int.negSucc 7208635724, Int.negSucc 1648986594, Int.ofNat 13743471434, Int.negSucc 16171071129, Int.negSucc 4995254309, Int.negSucc 6033364404,
    Int.ofNat 7130668353, Int.ofNat 13381073887, Int.negSucc 3818654745, Int.negSucc 1864151921, Int.negSucc 3824158114, Int.negSucc 1870933640, Int.ofNat 634166640, Int.ofNat 1847523050,
    Int.ofNat 879063039, Int.ofNat 132866693, Int.ofNat 108076862, Int.negSucc 428781619, Int.negSucc 49703104, Int.negSucc 158143936, Int.negSucc 17805451, Int.negSucc 25781420,
    Int.negSucc 2549049, Int.negSucc 2389773, Int.negSucc 204225, Int.negSucc 137562, Int.negSucc 10067, Int.negSucc 5118, Int.negSucc 317, Int.negSucc 125,
    Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10391867462349081619, Int.ofNat 20257554930394536157, Int.negSucc 17413435857167102642, Int.ofNat 10648456792127941656, Int.negSucc 1484852173329804035, Int.negSucc 5669836499401744656, Int.ofNat 7464985040048841150, Int.negSucc 4540430798315475400,
    Int.ofNat 358784560017977836, Int.ofNat 2149532823843759838, Int.negSucc 2430820511201673479, Int.ofNat 1570208770295270795, Int.negSucc 693285333122937292, Int.ofNat 215419793709007974, Int.negSucc 47069010095390504, Int.ofNat 7702150957296087,
    Int.negSucc 1209958686160105, Int.ofNat 118449921134783, Int.ofNat 109819693426418, Int.negSucc 80482275900548, Int.negSucc 9518781558396, Int.ofNat 38114010104733, Int.negSucc 6552321725769, Int.negSucc 13941002548697,
    Int.ofNat 6229302425690, Int.ofNat 3532097128709, Int.negSucc 3922958959533, Int.ofNat 1702093554, Int.ofNat 2022765540552, Int.negSucc 699244602007, Int.negSucc 878901465001, Int.ofNat 578830040294,
    Int.ofNat 300751259653, Int.negSucc 364642906394, Int.negSucc 43361327824, Int.ofNat 219655525052, Int.negSucc 34581749491, Int.negSucc 135950949108, Int.ofNat 58255712760, Int.ofNat 42525060543,
    Int.negSucc 29818223256, Int.negSucc 17817237866, Int.ofNat 19875437534, Int.ofNat 20639436901, Int.negSucc 13126041031, Int.negSucc 4669624104, Int.negSucc 15752479942, Int.ofNat 4525954417,
    Int.ofNat 8627853606, Int.ofNat 1771996136, Int.ofNat 6450559256, Int.negSucc 5556121073, Int.negSucc 4396904542, Int.negSucc 1092050353, Int.ofNat 1080507796, Int.ofNat 1153110973,
    Int.ofNat 1078358128, Int.ofNat 414500772, Int.negSucc 377248482, Int.negSucc 27861446, Int.negSucc 294495985, Int.negSucc 34681312, Int.negSucc 67544747, Int.negSucc 7137889,
    Int.negSucc 8090272, Int.negSucc 742763, Int.negSucc 581165, Int.negSucc 45868, Int.negSucc 26532, Int.negSucc 1782, Int.negSucc 790, Int.negSucc 44,
    Int.negSucc 15, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7881007325612438744, Int.negSucc 14587786564077002822, Int.ofNat 10648456792127941656, Int.negSucc 3968730774852137084, Int.negSucc 3242265292661114496, Int.ofNat 7487738452229104658, Int.negSucc 6979177445127143281, Int.ofNat 3208019949070308083,
    Int.ofNat 651567344085226414, Int.negSucc 2489531598844537671, Int.ofNat 2334233402559944897, Int.negSucc 1369171604449444713, Int.ofNat 556115620610195921, Int.negSucc 156916166204266291, Int.ofNat 30196876799118902, Int.negSucc 4380465422916003,
    Int.ofNat 719167124565648, Int.negSucc 36836881879637, Int.negSucc 121084835503589, Int.ofNat 72159929537041, Int.ofNat 16800527167915, Int.negSucc 37754710622762, Int.ofNat 3591115485056, Int.ofNat 14558755604704,
    Int.negSucc 5296900968629, Int.negSucc 4029082687635, Int.ofNat 3725969771132, Int.ofNat 277341579274, Int.negSucc 2061032219171, Int.ofNat 568925107271, Int.ofNat 940366329406, Int.negSucc 536838233857,
    Int.negSucc 328071943151, Int.ofNat 366728445647, Int.ofNat 61065156525, Int.negSucc 213654553081, Int.ofNat 28936296356, Int.ofNat 120926669569, Int.negSucc 68642062363, Int.negSucc 42370546368,
    Int.ofNat 30193366080, Int.ofNat 19343377271, Int.negSucc 5377365497, Int.negSucc 3183939086, Int.ofNat 12593059570, Int.negSucc 16287801747, Int.negSucc 4595446547, Int.negSucc 4995903402,
    Int.ofNat 7015920091, Int.ofNat 13292204730, Int.negSucc 4111779433, Int.negSucc 2289542659, Int.negSucc 3652463087, Int.negSucc 1664238835, Int.ofNat 717320763, Int.ofNat 1847444881,
    Int.ofNat 852684103, Int.ofNat 81792777, Int.ofNat 92822992, Int.negSucc 425976450, Int.negSucc 49930433, Int.negSucc 150702912, Int.negSucc 16916953, Int.negSucc 23893976,
    Int.negSucc 2349202, Int.negSucc 2158724, Int.negSucc 183107, Int.negSucc 121006, Int.negSucc 8770, Int.negSucc 4372, Int.negSucc 267, Int.negSucc 103,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3054374853034233193, Int.ofNat 4916881353103728659, Int.negSucc 1484852173329804035, Int.negSucc 3242265292661114496, Int.ofNat 7107499746981127271, Int.negSucc 7911983790881361927, Int.ofNat 5325125788469442863, Int.negSucc 1270111602938745531,
    Int.negSucc 1777797270450089321, Int.ofNat 2710421510001999333, Int.negSucc 2094712512883145592, Int.ofNat 1085267557036248347, Int.negSucc 390221473561642687, Int.ofNat 94053929752605585, Int.negSucc 14382788499386871, Int.ofNat 1806609022385436,
    Int.negSucc 395528334715786, Int.negSucc 29829836524493, Int.ofNat 127985828662531, Int.negSucc 58710902847152, Int.negSucc 26005977582367, Int.ofNat 36226951292896, Int.ofNat 581332759793, Int.negSucc 15100309042656,
    Int.ofNat 3905822639148, Int.ofNat 4614841617481, Int.negSucc 3426063851812, Int.negSucc 641298127590, Int.ofNat 2054006632837, Int.negSucc 388755096982, Int.negSucc 989477799114, Int.ofNat 456077949402,
    Int.ofNat 385460635857, Int.negSucc 329266806424, Int.negSucc 94571592418, Int.ofNat 216901622752, Int.negSucc 6699980937, Int.negSucc 143862707923, Int.ofNat 45363827292, Int.ofNat 50127785808,
    Int.negSucc 25189678983, Int.negSucc 20419974323, Int.ofNat 18266343509, Int.ofNat 21893187488, Int.negSucc 14019486213, Int.negSucc 5815524512, Int.negSucc 15016051789, Int.ofNat 5267105479,
    Int.ofNat 9770860364, Int.ofNat 1090708410, Int.ofNat 5515654413, Int.negSucc 5529102464, Int.negSucc 4360829322, Int.negSucc 844704097, Int.ofNat 1275601336, Int.ofNat 1160494428,
    Int.ofNat 983769623, Int.ofNat 374508082, Int.negSucc 403512408, Int.negSucc 35120095, Int.negSucc 280732308, Int.negSucc 33057699, Int.negSucc 61408831, Int.negSucc 6444187,
    Int.negSucc 7071432, Int.negSucc 642790, Int.negSucc 488541, Int.negSucc 38062, Int.negSucc 21387, Int.negSucc 1413, Int.negSucc 607, Int.negSucc 33,
    Int.negSucc 11, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1607665513174909492, Int.ofNat 3907803566877646584, Int.negSucc 5669836499401744656, Int.ofNat 7487738452229104658, Int.negSucc 7911983790881361927, Int.ofNat 6061839285419757131, Int.negSucc 2551262653165399017, Int.negSucc 850793227455138879,
    Int.ofNat 2641833900555598846, Int.negSucc 2630382817703673792, Int.ofNat 1684171821373644503, Int.negSucc 749356681059807293, Int.ofNat 225711078182315000, Int.negSucc 41273493877418348, Int.ofNat 3840499447627431, Int.negSucc 650529379003714,
    Int.ofNat 260057409838165, Int.ofNat 86342921268202, Int.negSucc 127502850241958, Int.ofNat 39740601906536, Int.ofNat 35788097995924, Int.negSucc 32690461033779, Int.negSucc 5741113666862, Int.ofNat 15136927757636,
    Int.negSucc 2011042525273, Int.negSucc 5202184526188, Int.ofNat 2917332887275, Int.ofNat 1089203873296, Int.negSucc 2024954643370, Int.ofNat 149134151140, Int.ofNat 1053010735590, Int.negSucc 359426822893,
    Int.negSucc 426240037629, Int.ofNat 308542721007, Int.ofNat 125320265840, Int.negSucc 203612083197, Int.negSucc 11148629274, Int.ofNat 126555189378, Int.negSucc 48222010391, Int.negSucc 49606803422,
    Int.ofNat 23138590066, Int.ofNat 23582989221, Int.negSucc 1347540563, Int.negSucc 6187272083, Int.ofNat 10074085752, Int.negSucc 16376385354, Int.negSucc 3631739591, Int.negSucc 2886378963,
    Int.ofNat 6667887002, Int.ofNat 12944840979, Int.negSucc 4641364303, Int.negSucc 3064168834, Int.negSucc 3292124751, Int.negSucc 1238847842, Int.ofNat 865853987, Int.ofNat 1826220756,
    Int.ofNat 796542221, Int.negSucc 15560347, Int.ofNat 64572773, Int.negSucc 417652376, Int.negSucc 49792940, Int.negSucc 136321044, Int.negSucc 15199953, Int.negSucc 20443982,
    Int.negSucc 1986614, Int.negSucc 1753623, Int.negSucc 146457, Int.negSucc 93116, Int.negSucc 6614, Int.negSucc 3168, Int.negSucc 188, Int.negSucc 69,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3621612571983821085, Int.negSucc 7355646012155899700, Int.ofNat 7464985040048841150, Int.negSucc 6979177445127143281, Int.ofNat 5325125788469442863, Int.negSucc 2551262653165399017, Int.negSucc 435401305592970479, Int.ofNat 2439243078290538657,
    Int.negSucc 2890040764355423642, Int.ofNat 2178387021567580253, Int.negSucc 1154199444561212342, Int.ofNat 422330855585644027, Int.negSucc 95186812235647293, Int.ofNat 8719091777725750, Int.ofNat 125413107189783, Int.ofNat 613128343122348,
    Int.negSucc 165255740880812, Int.negSucc 143818148312765, Int.ofNat 115040739950957, Int.negSucc 15739600679288, Int.negSucc 44113743317446, Int.ofNat 26339043754137, Int.ofNat 11451193848751, Int.negSucc 14289424011876,
    Int.negSucc 331492419981, Int.ofNat 5600516699990, Int.negSucc 2216181467296, Int.negSucc 1556536559191, Int.ofNat 1886137039595, Int.ofNat 141928589045, Int.negSucc 1074237961454, Int.ofNat 217489115011,
    Int.ofNat 489830877091, Int.negSucc 245697063474, Int.negSucc 169888475389, Int.ofNat 197406066307, Int.ofNat 39156584698, Int.negSucc 148872624290, Int.ofNat 22184617712, Int.ofNat 59276580739,
    Int.negSucc 16040954902, Int.negSucc 23406087814, Int.ofNat 14722264782, Int.ofNat 23221283571, Int.negSucc 15177339994, Int.negSucc 7338393995, Int.negSucc 13549746746, Int.ofNat 6362810436,
    Int.ofNat 11419945775, Int.negSucc 63296824, Int.ofNat 3914753432, Int.negSucc 5396824077, Int.negSucc 4185317688, Int.negSucc 452441952, Int.ofNat 1559403984, Int.ofNat 1154193358,
    Int.ofNat 819324881, Int.ofNat 310300236, Int.negSucc 438175514, Int.negSucc 44812105, Int.negSucc 257288031, Int.negSucc 30222208, Int.negSucc 52063906, Int.negSucc 5395509,
    Int.negSucc 5611248, Int.negSucc 501239, Int.negSucc 362745, Int.negSucc 27626, Int.negSucc 14773, Int.negSucc 947, Int.negSucc 386, Int.negSucc 20,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2722695574207831793, Int.ofNat 5238362943364840459, Int.negSucc 4540430798315475400, Int.ofNat 3208019949070308083, Int.negSucc 1270111602938745531, Int.negSucc 850793227455138879, Int.ofNat 2439243078290538657, Int.negSucc 2954769906394384447,
    Int.ofNat 2446191858013380043, Int.negSucc 1473155271174199592, Int.ofNat 630538121784482767, Int.negSucc 171713427064044539, Int.ofNat 18905196278355862, Int.ofNat 2716763973121841, Int.ofNat 366515118511687, Int.negSucc 766796918231953,
    Int.negSucc 23797524450001, Int.ofNat 185271090973532, Int.negSucc 84810001030799, Int.negSucc 10518708599275, Int.ofNat 48411691325952, Int.negSucc 16814764700579, Int.negSucc 16821604875775, Int.ofNat 12063183513618,
    Int.ofNat 2961442652693, Int.negSucc 5654509897544, Int.ofNat 1265705212079, Int.ofNat 2000830208161, Int.negSucc 1660997825891, Int.negSucc 463357228386, Int.ofNat 1068122840783, Int.negSucc 56703821885,
    Int.negSucc 513087446095, Int.ofNat 188593747829, Int.ofNat 203514935801, Int.negSucc 167775787182, Int.negSucc 68861744373, Int.ofNat 123802978515, Int.negSucc 15356346439, Int.negSucc 55487660748,
    Int.ofNat 10736189783, Int.ofNat 28084923809, Int.ofNat 5313512491, Int.negSucc 10359309959, Int.ofNat 5906856993, Int.negSucc 16159372921, Int.negSucc 1844625970, Int.ofNat 301241358,
    Int.ofNat 5864623595, Int.ofNat 12025837835, Int.negSucc 5281387573, Int.negSucc 4017118378, Int.negSucc 2721619121, Int.negSucc 588501992, Int.ofNat 1044369022, Int.ofNat 1745484854,
    Int.ofNat 706125101, Int.negSucc 147928810, Int.ofNat 27837013, Int.negSucc 399257038, Int.negSucc 48333951, Int.negSucc 116135065, Int.negSucc 12797369, Int.negSucc 16019920,
    Int.negSucc 1527776, Int.negSucc 1269145, Int.negSucc 103401, Int.negSucc 61954, Int.negSucc 4260, Int.negSucc 1916, Int.negSucc 109, Int.negSucc 37,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 623641174019024338, Int.negSucc 1020923561454582395, Int.ofNat 358784560017977836, Int.ofNat 651567344085226414, Int.negSucc 1777797270450089321, Int.ofNat 2641833900555598846, Int.negSucc 2890040764355423642, Int.ofNat 2446191858013380043,
    Int.negSucc 1593627958537761894, Int.ofNat 766211893389549039, Int.negSucc 243190153684103805, Int.ofNat 33109902990835997, Int.ofNat 6564132536033094, Int.negSucc 1263275000651881, Int.negSucc 1616367338487113, Int.ofNat 430982443073559,
    Int.ofNat 251274013146587, Int.negSucc 168940932787211, Int.ofNat 38900262339310, Int.ofNat 33342075452146, Int.negSucc 46317362952902, Int.ofNat 4594611686895, Int.ofNat 20639631916905, Int.negSucc 8268496503212,
    Int.negSucc 5499152998237, Int.ofNat 5125710216619, Int.negSucc 155128361913, Int.negSucc 2315311420887, Int.ofNat 1270090180458, Int.ofNat 800681853415, Int.negSucc 979352166603, Int.negSucc 139558369122,
    Int.ofNat 543489720466, Int.negSucc 93690497616, Int.negSucc 243258673774, Int.ofNat 142930730272, Int.ofNat 95852455806, Int.negSucc 138749981438, Int.negSucc 10842605309, Int.ofNat 63959856471,
    Int.negSucc 1415752605, Int.negSucc 24331910767, Int.ofNat 8314892487, Int.ofNat 23317874536, Int.negSucc 16100077283, Int.negSucc 8544180233, Int.negSucc 11044870660, Int.ofNat 7510996542,
    Int.ofNat 13129782761, Int.negSucc 1655584134, Int.ofNat 1668739562, Int.negSucc 5045483309, Int.negSucc 3723773174, Int.ofNat 44952707, Int.ofNat 1861957834, Int.ofNat 1111144132,
    Int.ofNat 582648173, Int.ofNat 227001698, Int.negSucc 468508231, Int.negSucc 53849338, Int.negSucc 224257134, Int.negSucc 26144239, Int.negSucc 40760583, Int.negSucc 4143332,
    Int.negSucc 3997882, Int.negSucc 347845, Int.negSucc 234710, Int.negSucc 17268, Int.negSucc 8592, Int.negSucc 526, Int.negSucc 198, Int.negSucc 9,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 881931868881645191, Int.negSucc 1869619360795726268, Int.ofNat 2149532823843759838, Int.negSucc 2489531598844537671, Int.ofNat 2710421510001999333, Int.negSucc 2630382817703673792, Int.ofNat 2178387021567580253, Int.negSucc 1473155271174199592,
    Int.ofNat 766211893389549039, Int.negSucc 272766111304281291, Int.ofNat 44056529465512333, Int.ofNat 9926053823327752, Int.negSucc 4010255715969390, Int.negSucc 2317389795813671, Int.ofNat 1334662229211939, Int.ofNat 229278469306020,
    Int.negSucc 323759212380387, Int.ofNat 85330502358343, Int.ofNat 5093558186693, Int.negSucc 46399813985470, Int.ofNat 36912705819852, Int.ofNat 8692661916489, Int.negSucc 21499098763086, Int.ofNat 2971432238786,
    Int.ofNat 7426178225970, Int.negSucc 3944422013920, Int.negSucc 1023839907153, Int.ofNat 2423117183679, Int.negSucc 770714033233, Int.negSucc 1083893048266, Int.ofNat 817392114773, Int.ofNat 336287632842,
    Int.negSucc 501620478219, Int.negSucc 2133135623, Int.ofNat 259190518834, Int.negSucc 90264671849, Int.negSucc 131457458087, Int.ofNat 100733776112, Int.ofNat 27319408909, Int.negSucc 53553947373,
    Int.negSucc 6922163663, Int.ofNat 29983586267, Int.ofNat 14389662073, Int.negSucc 14901629916, Int.ofNat 113756125, Int.negSucc 15260669522, Int.ofNat 947578686, Int.ofNat 4416075983,
    Int.ofNat 4336860148, Int.ofNat 10154647108, Int.negSucc 5823771441, Int.negSucc 4863002729, Int.negSucc 1938475119, Int.ofNat 254627216, Int.ofNat 1202323307, Int.ofNat 1559403449,
    Int.ofNat 579819039, Int.negSucc 295459533, Int.negSucc 10901060, Int.negSucc 366138245, Int.negSucc 44639937, Int.negSucc 92069943, Int.negSucc 9958542, Int.negSucc 11351640,
    Int.negSucc 1053341, Int.negSucc 805986, Int.negSucc 63331, Int.negSucc 34955, Int.negSucc 2290, Int.negSucc 943, Int.negSucc 50, Int.negSucc 15,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1224636869071980488, Int.ofNat 2450098213269642706, Int.negSucc 2430820511201673479, Int.ofNat 2334233402559944897, Int.negSucc 2094712512883145592, Int.ofNat 1684171821373644503, Int.negSucc 1154199444561212342, Int.ofNat 630538121784482767,
    Int.negSucc 243190153684103805, Int.ofNat 44056529465512333, Int.ofNat 11232794930744333, Int.negSucc 6217466703103595, Int.negSucc 2618450178322972, Int.ofNat 2437052807550577, Int.ofNat 20776546232688, Int.negSucc 564070421881836,
    Int.ofNat 170303281738518, Int.ofNat 5157592807125, Int.negSucc 26964895832596, Int.ofNat 48414303278379, Int.negSucc 21525748797020, Int.negSucc 20439018848650, Int.ofNat 18299128866936, Int.ofNat 3050090144679,
    Int.negSucc 8092598343002, Int.ofNat 2083703688694, Int.ofNat 2049019821870, Int.negSucc 2230936129580, Int.ofNat 142836891618, Int.ofNat 1293542382107, Int.negSucc 553297962270, Int.negSucc 522497509023,
    Int.ofNat 448308879335, Int.ofNat 113803410670, Int.negSucc 266587609834, Int.ofNat 42478393349, Int.ofNat 143602067796, Int.negSucc 100128581357, Int.negSucc 47384434556, Int.ofNat 56057955108,
    Int.ofNat 17380192463, Int.negSucc 19653705117, Int.negSucc 1303368123, Int.ofNat 20329894222, Int.negSucc 16173517202, Int.negSucc 8377415721, Int.negSucc 7195072627, Int.ofNat 8160007886,
    Int.ofNat 14205764847, Int.negSucc 3521822590, Int.negSucc 1034437408, Int.negSucc 4359842781, Int.negSucc 2838029530, Int.ofNat 578295836, Int.ofNat 2079420540, Int.ofNat 1009279797,
    Int.ofNat 284545194, Int.ofNat 133730104, Int.negSucc 479475617, Int.negSucc 58995946, Int.negSucc 183146888, Int.negSucc 21027312, Int.negSucc 29043410, Int.negSucc 2871160,
    Int.negSucc 2514900, Int.negSucc 210767, Int.negSucc 129569, Int.negSucc 9068, Int.negSucc 4091, Int.negSucc 234, Int.negSucc 78, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 860930950142865836, Int.negSucc 1685087091372851292, Int.ofNat 1570208770295270795, Int.negSucc 1369171604449444713, Int.ofNat 1085267557036248347, Int.negSucc 749356681059807293, Int.ofNat 422330855585644027, Int.negSucc 171713427064044539,
    Int.ofNat 33109902990835997, Int.ofNat 9926053823327752, Int.negSucc 6217466703103595, Int.negSucc 2665987184915253, Int.ofNat 3201843876242420, Int.negSucc 287215392309316, Int.negSucc 808997220382641, Int.ofNat 328962959643240,
    Int.ofNat 32008296800213, Int.negSucc 30709602095253, Int.ofNat 29125064004056, Int.negSucc 43537105019377, Int.ofNat 2486044756337, Int.ofNat 27656889375516, Int.negSucc 10822231038845, Int.negSucc 8503231765535,
    Int.ofNat 7023517202643, Int.ofNat 112225252028, Int.negSucc 2683316760336, Int.ofNat 1717123505808, Int.ofNat 488028292369, Int.negSucc 1323939549607, Int.ofNat 212045484396, Int.ofNat 659386614006,
    Int.negSucc 302776440815, Int.negSucc 218768435371, Int.ofNat 238212572563, Int.ofNat 26932378902, Int.negSucc 171070506617, Int.ofNat 49115802503, Int.ofNat 68421129032, Int.negSucc 36947632752,
    Int.negSucc 25850078720, Int.ofNat 25426620270, Int.ofNat 23909566678, Int.negSucc 18359804121, Int.negSucc 6410632497, Int.negSucc 13265459616, Int.ofNat 4542670774, Int.ofNat 8969445658,
    Int.ofNat 1903145466, Int.ofNat 7044401750, Int.negSucc 5991375480, Int.negSucc 5216648243, Int.negSucc 988833077, Int.ofNat 1182447984, Int.ofNat 1282135152, Int.ofNat 1233062477,
    Int.ofNat 423470879, Int.negSucc 429498272, Int.negSucc 44129689, Int.negSucc 315913037, Int.negSucc 38311832, Int.negSucc 66807078, Int.negSucc 7030130, Int.negSucc 7140765,
    Int.negSucc 637654, Int.negSucc 439012, Int.negSucc 32771, Int.negSucc 16227, Int.negSucc 991, Int.negSucc 362, Int.negSucc 17, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 406174042783060029, Int.ofNat 781913783374573058, Int.negSucc 693285333122937292, Int.ofNat 556115620610195921, Int.negSucc 390221473561642687, Int.ofNat 225711078182315000, Int.negSucc 95186812235647293, Int.ofNat 18905196278355862,
    Int.ofNat 6564132536033094, Int.negSucc 4010255715969390, Int.negSucc 2618450178322972, Int.ofNat 3201843876242420, Int.negSucc 437909368434197, Int.negSucc 956735812670629, Int.ofNat 504916679909697, Int.ofNat 52666957385590,
    Int.negSucc 76971604456696, Int.ofNat 3291971586082, Int.negSucc 34803925397339, Int.ofNat 32991713187594, Int.ofNat 17630948120171, Int.negSucc 27410020455651, Int.ofNat 219068296410, Int.ofNat 11585013216696,
    Int.negSucc 4143847209952, Int.negSucc 2187303255016, Int.ofNat 2728015236931, Int.negSucc 938906663663, Int.negSucc 1051866451580, Int.ofNat 1188859248048, Int.ofNat 173921631054, Int.negSucc 705176256679,
    Int.ofNat 146443081111, Int.ofNat 294133081796, Int.negSucc 187096169922, Int.negSucc 86153431535, Int.ofNat 150380336119, Int.negSucc 28928365353, Int.negSucc 72297534235, Int.ofNat 29468640101,
    Int.ofNat 34533112045, Int.negSucc 6303556351, Int.negSucc 12771241178, Int.ofNat 12573564200, Int.negSucc 14899931076, Int.negSucc 5699941588, Int.negSucc 1878030061, Int.ofNat 7542246643,
    Int.ofNat 13764608952, Int.negSucc 5294061986, Int.negSucc 3731868406, Int.negSucc 3280863047, Int.negSucc 1484374559, Int.ofNat 1049628865, Int.ofNat 2089730899, Int.ofNat 837546943,
    Int.negSucc 42029238, Int.ofNat 43491397, Int.negSucc 457933590, Int.negSucc 57911261, Int.negSucc 137477463, Int.negSucc 15386350, Int.negSucc 18457452, Int.negSucc 1755014,
    Int.negSucc 1363036, Int.negSucc 108402, Int.negSucc 59105, Int.negSucc 3851, Int.negSucc 1524, Int.negSucc 78, Int.negSucc 22, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 135480779839539521, Int.negSucc 256334062054658105, Int.ofNat 215419793709007974, Int.negSucc 156916166204266291, Int.ofNat 94053929752605585, Int.negSucc 41273493877418348, Int.ofNat 8719091777725750, Int.ofNat 2716763973121841,
    Int.negSucc 1263275000651881, Int.negSucc 2317389795813671, Int.ofNat 2437052807550577, Int.negSucc 287215392309316, Int.negSucc 956735812670629, Int.ofNat 583085575392740, Int.ofNat 56205153951260, Int.negSucc 136547667849874,
    Int.negSucc 5022942549417, Int.negSucc 944181582766, Int.ofNat 48924891738398, Int.negSucc 10420342797791, Int.negSucc 33754995429610, Int.ofNat 17707243761938, Int.ofNat 10447787327889, Int.negSucc 10779535507985,
    Int.ofNat 137358966786, Int.ofNat 3410719226533, Int.negSucc 2107133718173, Int.ofNat 37176088691, Int.ofNat 1399927968817, Int.negSucc 816716894724, Int.negSucc 545568717494, Int.ofNat 648749755964,
    Int.ofNat 71964561113, Int.negSucc 340055435747, Int.ofNat 103993803152, Int.ofNat 142638609545, Int.negSucc 151995484556, Int.negSucc 23104047341, Int.ofNat 86862288649, Int.negSucc 4076664666,
    Int.negSucc 36581737656, Int.ofNat 11581443716, Int.ofNat 29303029693, Int.negSucc 18953857116, Int.negSucc 11394315894, Int.negSucc 9792952678, Int.ofNat 7997154661, Int.ofNat 12963310938,
    Int.negSucc 1305931691, Int.ofNat 2759550152, Int.negSucc 5508207735, Int.negSucc 4687826161, Int.ofNat 10511210, Int.ofNat 1991679408, Int.ofNat 1235005836, Int.ofNat 767951174,
    Int.ofNat 253316120, Int.negSucc 517057083, Int.negSucc 65109550, Int.negSucc 250735520, Int.negSucc 29806850, Int.negSucc 43393306, Int.negSucc 4391807, Int.negSucc 3884686,
    Int.negSucc 328914, Int.negSucc 198286, Int.negSucc 13761, Int.negSucc 5914, Int.negSucc 325, Int.negSucc 101, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32314471349261134, Int.ofNat 59870825763649172, Int.negSucc 47069010095390504, Int.ofNat 30196876799118902, Int.negSucc 14382788499386871, Int.ofNat 3840499447627431, Int.ofNat 125413107189783, Int.ofNat 366515118511687,
    Int.negSucc 1616367338487113, Int.ofNat 1334662229211939, Int.ofNat 20776546232688, Int.negSucc 808997220382641, Int.ofNat 504916679909697, Int.ofNat 56205153951260, Int.negSucc 163314188815587, Int.negSucc 397392914997,
    Int.ofNat 33206228135329, Int.ofNat 44546197806176, Int.negSucc 41647819608190, Int.negSucc 23578735927358, Int.ofNat 35913879383996, Int.negSucc 46393034342, Int.negSucc 16614028544908, Int.ofNat 5757379795203,
    Int.ofNat 3542540771244, Int.negSucc 3354439451195, Int.ofNat 1041243668010, Int.ofNat 749678593035, Int.negSucc 1448316765309, Int.ofNat 316740043839, Int.ofNat 808957179685, Int.negSucc 446210688231,
    Int.negSucc 255259028021, Int.ofNat 306750661993, Int.negSucc 2536682016, Int.negSucc 181235166970, Int.ofNat 90528821132, Int.ofNat 54994636042, Int.negSucc 65788166478, Int.negSucc 11679368667,
    Int.ofNat 39621997269, Int.ofNat 14586735734, Int.negSucc 22222643817, Int.ofNat 269715534, Int.negSucc 12193300220, Int.negSucc 97961205, Int.ofNat 4553087917, Int.ofNat 4969052546,
    Int.ofNat 11001090405, Int.negSucc 6408951548, Int.negSucc 5668186248, Int.negSucc 1874130767, Int.ofNat 185501833, Int.ofNat 1349976603, Int.ofNat 1795129658, Int.ofNat 605511192,
    Int.negSucc 340334727, Int.negSucc 29132000, Int.negSucc 398240826, Int.negSucc 50132700, Int.negSucc 92553316, Int.negSucc 9970029, Int.negSucc 10173386, Int.negSucc 916639,
    Int.negSucc 614236, Int.negSucc 45371, Int.negSucc 21214, Int.negSucc 1244, Int.negSucc 413, Int.negSucc 18, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5791198678966822, Int.negSucc 10495005610813390, Int.ofNat 7702150957296087, Int.negSucc 4380465422916003, Int.ofNat 1806609022385436, Int.negSucc 650529379003714, Int.ofNat 613128343122348, Int.negSucc 766796918231953,
    Int.ofNat 430982443073559, Int.ofNat 229278469306020, Int.negSucc 564070421881836, Int.ofNat 328962959643240, Int.ofNat 52666957385590, Int.negSucc 136547667849874, Int.negSucc 397392914997, Int.ofNat 46871387970980,
    Int.ofNat 34302699331609, Int.negSucc 62588691489194, Int.negSucc 4061167832129, Int.ofNat 46730382775398, Int.negSucc 17282355404498, Int.negSucc 17311361523997, Int.ofNat 14141097310327, Int.ofNat 1489680597499,
    Int.negSucc 5177868926946, Int.ofNat 2009992848722, Int.ofNat 102775997951, Int.negSucc 1253707098955, Int.ofNat 1183458694219, Int.ofNat 273001561480, Int.negSucc 901612392460, Int.ofNat 168135984741,
    Int.ofNat 401385151837, Int.negSucc 232839895018, Int.negSucc 96941538186, Int.ofNat 179864810804, Int.negSucc 60128338940, Int.negSucc 82251015626, Int.ofNat 62298181651, Int.ofNat 33762881294,
    Int.negSucc 27388601115, Int.negSucc 9536238605, Int.ofNat 24530689626, Int.negSucc 15688489433, Int.negSucc 11511303948, Int.negSucc 4582965258, Int.ofNat 9539289281, Int.ofNat 14883992531,
    Int.negSucc 4624516218, Int.negSucc 2003100320, Int.negSucc 4238457916, Int.negSucc 3080931393, Int.ofNat 878540118, Int.ofNat 2416864117, Int.ofNat 1041996284, Int.ofNat 224378421,
    Int.ofNat 94655321, Int.negSucc 531279634, Int.negSucc 70178684, Int.negSucc 178199501, Int.negSucc 20435560, Int.negSucc 24486436, Int.negSucc 2347493, Int.negSucc 1760430,
    Int.negSucc 138325, Int.negSucc 70558, Int.negSucc 4401, Int.negSucc 1568, Int.negSucc 73, Int.negSucc 17, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 926944989463693, Int.ofNat 1667129754085811, Int.negSucc 1209958686160105, Int.ofNat 719167124565648, Int.negSucc 395528334715786, Int.ofNat 260057409838165, Int.negSucc 165255740880812, Int.negSucc 23797524450001,
    Int.ofNat 251274013146587, Int.negSucc 323759212380387, Int.ofNat 170303281738518, Int.ofNat 32008296800213, Int.negSucc 76971604456696, Int.negSucc 5022942549417, Int.ofNat 33206228135329, Int.ofNat 34302699331609,
    Int.negSucc 69412596358585, Int.ofNat 10695726779348, Int.ofNat 49451408945637, Int.negSucc 34016515589755, Int.negSucc 12117428840550, Int.ofNat 22398930333390, Int.negSucc 3795136189342, Int.negSucc 6841946011713,
    Int.ofNat 3867735928258, Int.negSucc 186052496257, Int.negSucc 841660147956, Int.ofNat 1350057868740, Int.negSucc 630437125790, Int.negSucc 761745000995, Int.ofNat 756524391316, Int.ofNat 184271994493,
    Int.negSucc 443216471658, Int.ofNat 80238530165, Int.ofNat 179538923494, Int.negSucc 165458081579, Int.negSucc 18686106546, Int.ofNat 104627009255, Int.negSucc 19993207167, Int.negSucc 46174285116,
    Int.ofNat 23384827307, Int.ofNat 33581598200, Int.negSucc 24419876255, Int.negSucc 12303072922, Int.negSucc 8407326069, Int.ofNat 6918903204, Int.ofNat 10901008935, Int.ofNat 448689088,
    Int.ofNat 5723873889, Int.negSucc 6290770435, Int.negSucc 5991535570, Int.negSucc 369131345, Int.ofNat 1771404384, Int.ofNat 1396237782, Int.ofNat 1186105853, Int.ofNat 347145475,
    Int.negSucc 542743135, Int.negSucc 72509370, Int.negSucc 306926998, Int.negSucc 37486143, Int.negSucc 54125050, Int.negSucc 5522144, Int.negSucc 4675159, Int.negSucc 390646,
    Int.negSucc 218172, Int.negSucc 14466, Int.negSucc 5534, Int.negSucc 275, Int.negSucc 71, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 111169402100951, Int.negSucc 192104926536875, Int.ofNat 118449921134783, Int.negSucc 36836881879637, Int.negSucc 29829836524493, Int.ofNat 86342921268202, Int.negSucc 143818148312765, Int.ofNat 185271090973532,
    Int.negSucc 168940932787211, Int.ofNat 85330502358343, Int.ofNat 5157592807125, Int.negSucc 30709602095253, Int.ofNat 3291971586082, Int.negSucc 944181582766, Int.ofNat 44546197806176, Int.negSucc 62588691489194,
    Int.ofNat 10695726779348, Int.ofNat 49283313503014, Int.negSucc 43805383271332, Int.negSucc 5117059570864, Int.ofNat 27850001334018, Int.negSucc 10970567123077, Int.negSucc 7124994577021, Int.ofNat 6820374244526,
    Int.negSucc 740606583308, Int.negSucc 1004020640056, Int.ofNat 1048074684103, Int.negSucc 1128537900634, Int.negSucc 23285802771, Int.ofNat 1038221708849, Int.negSucc 397069994866, Int.negSucc 451085105826,
    Int.ofNat 349368419672, Int.ofNat 69102114752, Int.negSucc 212563473124, Int.ofNat 89247654214, Int.ofNat 59909479208, Int.negSucc 82816248327, Int.negSucc 1197100189, Int.ofNat 51558998001,
    Int.ofNat 4513752211, Int.negSucc 28191732678, Int.ofNat 7050814912, Int.negSucc 9730331224, Int.negSucc 4521494447, Int.ofNat 2282220521, Int.ofNat 7288780023, Int.ofNat 13121563579,
    Int.negSucc 6871002726, Int.negSucc 5828540144, Int.negSucc 2343533407, Int.negSucc 645499251, Int.ofNat 1421730619, Int.ofNat 2240170221, Int.ofNat 731154119, Int.negSucc 278559466,
    Int.negSucc 25246062, Int.negSucc 465085631, Int.negSucc 60517104, Int.negSucc 109643040, Int.negSucc 11911827, Int.negSucc 11515973, Int.negSucc 1023236, Int.negSucc 628497,
    Int.negSucc 44279, Int.negSucc 18217, Int.negSucc 961, Int.negSucc 263, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47220213357399, Int.negSucc 98981258055219, Int.ofNat 109819693426418, Int.negSucc 121084835503589, Int.ofNat 127985828662531, Int.negSucc 127502850241958, Int.ofNat 115040739950957, Int.negSucc 84810001030799,
    Int.ofNat 38900262339310, Int.ofNat 5093558186693, Int.negSucc 26964895832596, Int.ofNat 29125064004056, Int.negSucc 34803925397339, Int.ofNat 48924891738398, Int.negSucc 41647819608190, Int.negSucc 4061167832129,
    Int.ofNat 49451408945637, Int.negSucc 43805383271332, Int.negSucc 1926721179693, Int.ofNat 30096196951874, Int.negSucc 17092910259931, Int.negSucc 5914161594593, Int.ofNat 9952409412896, Int.negSucc 2123050538100,
    Int.negSucc 1674543781653, Int.ofNat 1030250765583, Int.negSucc 923075279873, Int.ofNat 675497562188, Int.ofNat 685095494253, Int.negSucc 980859872223, Int.negSucc 87416136999, Int.ofNat 593609189563,
    Int.negSucc 166867010726, Int.negSucc 209241535821, Int.ofNat 189611693225, Int.negSucc 33114076160, Int.negSucc 99938504969, Int.ofNat 76551013315, Int.ofNat 40122034611, Int.negSucc 43684939198,
    Int.negSucc 10509233232, Int.ofNat 34633551028, Int.negSucc 16947404238, Int.negSucc 16878171971, Int.negSucc 3766112894, Int.ofNat 11380562449, Int.ofNat 14906853109, Int.negSucc 4672934459,
    Int.negSucc 987621179, Int.negSucc 4720015773, Int.negSucc 4229301666, Int.ofNat 885956663, Int.ofNat 2714796327, Int.ofNat 1174732113, Int.ofNat 393172433, Int.ofNat 113349055,
    Int.negSucc 599367149, Int.negSucc 83028804, Int.negSucc 202745549, Int.negSucc 23481232, Int.negSucc 26322381, Int.negSucc 2487619, Int.negSucc 1689883, Int.negSucc 126483,
    Int.negSucc 56066, Int.negSucc 3136, Int.negSucc 910, Int.negSucc 33, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42975931545605, Int.ofNat 84721874272284, Int.negSucc 80482275900548, Int.ofNat 72159929537041, Int.negSucc 58710902847152, Int.ofNat 39740601906536, Int.negSucc 15739600679288, Int.negSucc 10518708599275,
    Int.ofNat 33342075452146, Int.negSucc 46399813985470, Int.ofNat 48414303278379, Int.negSucc 43537105019377, Int.ofNat 32991713187594, Int.negSucc 10420342797791, Int.negSucc 23578735927358, Int.ofNat 46730382775398,
    Int.negSucc 34016515589755, Int.negSucc 5117059570864, Int.ofNat 30096196951874, Int.negSucc 19485028173195, Int.negSucc 4559321357802, Int.ofNat 12211135453632, Int.negSucc 4023176439890, Int.negSucc 2278980429469,
    Int.ofNat 1624369394453, Int.negSucc 462963318774, Int.ofNat 802476312523, Int.negSucc 56424051216, Int.negSucc 1088087010608, Int.ofNat 558731730830, Int.ofNat 547611442205, Int.negSucc 497217871215,
    Int.negSucc 102235113356, Int.ofNat 263545044180, Int.negSucc 119319523892, Int.negSucc 59663876285, Int.ofNat 114742023946, Int.negSucc 14678688531, Int.negSucc 58150972433, Int.ofNat 28190720535,
    Int.ofNat 39757072813, Int.negSucc 31018246779, Int.negSucc 15025637801, Int.negSucc 4212581359, Int.ofNat 7038896906, Int.ofNat 9751406923, Int.ofNat 1006976885, Int.ofNat 7034318107,
    Int.negSucc 6888658219, Int.negSucc 7019361547, Int.negSucc 325383329, Int.ofNat 1805358864, Int.ofNat 1521691352, Int.ofNat 1451694182, Int.ofNat 377359766, Int.negSucc 603390602,
    Int.negSucc 88367517, Int.negSucc 339836704, Int.negSucc 42036823, Int.negSucc 55819023, Int.negSucc 5613743, Int.negSucc 4247367, Int.negSucc 337745, Int.negSucc 161692,
    Int.negSucc 9588, Int.negSucc 2943, Int.negSucc 115, Int.negSucc 20, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1690413157220, Int.ofNat 4940898567386, Int.negSucc 9518781558396, Int.ofNat 16800527167915, Int.negSucc 26005977582367, Int.ofNat 35788097995924, Int.negSucc 44113743317446, Int.ofNat 48411691325952,
    Int.negSucc 46317362952902, Int.ofNat 36912705819852, Int.negSucc 21525748797020, Int.ofNat 2486044756337, Int.ofNat 17630948120171, Int.negSucc 33754995429610, Int.ofNat 35913879383996, Int.negSucc 17282355404498,
    Int.negSucc 12117428840550, Int.ofNat 27850001334018, Int.negSucc 17092910259931, Int.negSucc 4559321357802, Int.ofNat 13018445185555, Int.negSucc 5429078097434, Int.negSucc 2561781577055, Int.ofNat 2542313412010,
    Int.negSucc 236863569020, Int.ofNat 405612023315, Int.negSucc 625988892042, Int.negSucc 654898850385, Int.ofNat 1102522632070, Int.ofNat 90804631344, Int.negSucc 756184218295, Int.ofNat 195316139380,
    Int.ofNat 284835970290, Int.negSucc 219078014614, Int.ofNat 8994943553, Int.ofNat 93947906952, Int.negSucc 76196322543, Int.negSucc 12231876717, Int.ofNat 61556739144, Int.ofNat 4013852075,
    Int.negSucc 38633492706, Int.ofNat 9246441231, Int.negSucc 4821031786, Int.negSucc 7128726403, Int.ofNat 2263791136, Int.ofNat 8833751773, Int.ofNat 13784577293, Int.negSucc 7864786949,
    Int.negSucc 6550536042, Int.negSucc 2175072449, Int.negSucc 875907910, Int.ofNat 1574082525, Int.ofNat 2585572693, Int.ofNat 764500035, Int.negSucc 329912953, Int.negSucc 47538552,
    Int.negSucc 509947076, Int.negSucc 67585239, Int.negSucc 109705274, Int.negSucc 11751766, Int.negSucc 9991357, Int.negSucc 844275, Int.negSucc 437822, Int.negSucc 27515,
    Int.negSucc 8937, Int.negSucc 367, Int.negSucc 68, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18976469557241, Int.negSucc 38037230606822, Int.ofNat 38114010104733, Int.negSucc 37754710622762, Int.ofNat 36226951292896, Int.negSucc 32690461033779, Int.ofNat 26339043754137, Int.negSucc 16814764700579,
    Int.ofNat 4594611686895, Int.ofNat 8692661916489, Int.negSucc 20439018848650, Int.ofNat 27656889375516, Int.negSucc 27410020455651, Int.ofNat 17707243761938, Int.negSucc 46393034342, Int.negSucc 17311361523997,
    Int.ofNat 22398930333390, Int.negSucc 10970567123077, Int.negSucc 5914161594593, Int.ofNat 12211135453632, Int.negSucc 5429078097434, Int.negSucc 2627175748853, Int.ofNat 3223543114150, Int.negSucc 257312596395,
    Int.negSucc 156215096124, Int.negSucc 774263577192, Int.negSucc 13301282631, Int.ofNat 1223954855534, Int.negSucc 555441666515, Int.negSucc 723135062525, Int.ofNat 617285780896, Int.ofNat 174408056903,
    Int.negSucc 361231459603, Int.ofNat 96368664339, Int.ofNat 64813371147, Int.negSucc 108344599769, Int.ofNat 55753255241, Int.ofNat 59782425895, Int.negSucc 49600588857, Int.negSucc 23188885542,
    Int.ofNat 42373367391, Int.negSucc 14524363403, Int.negSucc 22823336674, Int.negSucc 917314883, Int.ofNat 14294568804, Int.ofNat 14871756326, Int.negSucc 6253257341, Int.negSucc 1618921610,
    Int.negSucc 4517943844, Int.negSucc 4703186800, Int.ofNat 1174278659, Int.ofNat 3162802238, Int.ofNat 1210313471, Int.ofNat 351510919, Int.ofNat 76604734, Int.negSucc 668857556,
    Int.negSucc 95527048, Int.negSucc 199400984, Int.negSucc 22783901, Int.negSucc 22017695, Int.negSucc 1977912, Int.negSucc 1115061, Int.negSucc 74274, Int.negSucc 25539,
    Int.negSucc 1104, Int.negSucc 214, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4446264059092, Int.ofNat 8323389362641, Int.negSucc 6552321725769, Int.ofNat 3591115485056, Int.ofNat 581332759793, Int.negSucc 5741113666862, Int.ofNat 11451193848751, Int.negSucc 16821604875775,
    Int.ofNat 20639631916905, Int.negSucc 21499098763086, Int.ofNat 18299128866936, Int.negSucc 10822231038845, Int.ofNat 219068296410, Int.ofNat 10447787327889, Int.negSucc 16614028544908, Int.ofNat 14141097310327,
    Int.negSucc 3795136189342, Int.negSucc 7124994577021, Int.ofNat 9952409412896, Int.negSucc 4023176439890, Int.negSucc 2561781577055, Int.ofNat 3223543114150, Int.negSucc 299639476981, Int.negSucc 543552779980,
    Int.negSucc 689195677217, Int.ofNat 525659626650, Int.ofNat 987956765159, Int.negSucc 1076563593406, Int.negSucc 357794806474, Int.ofNat 940021058780, Int.negSucc 127904034694, Int.negSucc 467550378377,
    Int.ofNat 233622618920, Int.ofNat 52041423135, Int.negSucc 117445601926, Int.ofNat 88511837409, Int.ofNat 21877775760, Int.negSucc 72027301746, Int.ofNat 15704172298, Int.ofNat 53538290056,
    Int.negSucc 34084618584, Int.negSucc 24146992558, Int.ofNat 1982492473, Int.ofNat 10998622784, Int.ofNat 9799484213, Int.negSucc 755233761, Int.ofNat 6256224322, Int.negSucc 7089434110,
    Int.negSucc 7899902062, Int.ofNat 264451481, Int.ofNat 2427807485, Int.ofNat 1588920388, Int.ofNat 1450243506, Int.ofNat 315294687, Int.negSucc 726722916, Int.negSucc 113261596,
    Int.negSucc 333900862, Int.negSucc 40785132, Int.negSucc 45480290, Int.negSucc 4346244, Int.negSucc 2675435, Int.negSucc 188924, Int.negSucc 68790, Int.negSucc 3125,
    Int.negSucc 628, Int.negSucc 12, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6642753840195, Int.ofNat 13447310026316, Int.negSucc 13941002548697, Int.ofNat 14558755604704, Int.negSucc 15100309042656, Int.ofNat 15136927757636, Int.negSucc 14289424011876, Int.ofNat 12063183513618,
    Int.negSucc 8268496503212, Int.ofNat 2971432238786, Int.ofNat 3050090144679, Int.negSucc 8503231765535, Int.ofNat 11585013216696, Int.negSucc 10779535507985, Int.ofNat 5757379795203, Int.ofNat 1489680597499,
    Int.negSucc 6841946011713, Int.ofNat 6820374244526, Int.negSucc 2123050538100, Int.negSucc 2278980429469, Int.ofNat 2542313412010, Int.negSucc 257312596395, Int.negSucc 543552779980, Int.negSucc 629931570533,
    Int.ofNat 823896276619, Int.ofNat 701630572099, Int.negSucc 1369028622679, Int.ofNat 127416537906, Int.ofNat 1029017703059, Int.negSucc 548735166692, Int.negSucc 414933273019, Int.ofNat 430975359469,
    Int.negSucc 4012096063, Int.negSucc 137676816224, Int.ofNat 88411874500, Int.negSucc 20769905223, Int.negSucc 42353996464, Int.ofNat 56111634647, Int.ofNat 23095280080, Int.negSucc 51274870142,
    Int.negSucc 353538046, Int.ofNat 4828720578, Int.negSucc 4413728637, Int.ofNat 3082076239, Int.ofNat 8417640531, Int.ofNat 13139495935, Int.negSucc 9282657508, Int.negSucc 8245193535,
    Int.negSucc 1147412948, Int.negSucc 66255982, Int.ofNat 1757044979, Int.ofNat 2741107972, Int.ofNat 671471828, Int.negSucc 552135520, Int.negSucc 97992270, Int.negSucc 511728735,
    Int.negSucc 67054152, Int.negSucc 88080763, Int.negSucc 8962254, Int.negSucc 6056562, Int.negSucc 453562, Int.negSucc 174959, Int.negSucc 8346, Int.negSucc 1736,
    Int.negSucc 34, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 3461822292077, Int.negSucc 6752992608413, Int.ofNat 6229302425690, Int.negSucc 5296900968629, Int.ofNat 3905822639148, Int.negSucc 2011042525273, Int.negSucc 331492419981, Int.ofNat 2961442652693,
    Int.negSucc 5499152998237, Int.ofNat 7426178225970, Int.negSucc 8092598343002, Int.ofNat 7023517202643, Int.negSucc 4143847209952, Int.ofNat 137358966786, Int.ofNat 3542540771244, Int.negSucc 5177868926946,
    Int.ofNat 3867735928258, Int.negSucc 740606583308, Int.negSucc 1674543781653, Int.ofNat 1624369394453, Int.negSucc 236863569020, Int.negSucc 156215096124, Int.negSucc 689195677217, Int.ofNat 823896276619,
    Int.ofNat 586884709472, Int.negSucc 1491831280704, Int.ofNat 479998196450, Int.ofNat 966216610001, Int.negSucc 913205135252, Int.negSucc 205181439489, Int.ofNat 623207368696, Int.negSucc 162673376119,
    Int.negSucc 175096132359, Int.ofNat 116458129892, Int.negSucc 38361515072, Int.ofNat 2579979346, Int.ofNat 70996537344, Int.negSucc 31342616326, Int.negSucc 49292922706, Int.ofNat 39709499878,
    Int.negSucc 1825053919, Int.negSucc 26424660451, Int.ofNat 1025996763, Int.ofNat 17861913270, Int.ofNat 15056771782, Int.negSucc 9802052759, Int.negSucc 4436120412, Int.negSucc 3108356985,
    Int.negSucc 3980827818, Int.ofNat 1627768467, Int.ofNat 3719194905, Int.ofNat 1099348183, Int.negSucc 6383423, Int.negSucc 18623695, Int.negSucc 709512618, Int.negSucc 100323838,
    Int.negSucc 159902588, Int.negSucc 17344542, Int.negSucc 12953452, Int.negSucc 1029296, Int.negSucc 420820, Int.negSucc 21056, Int.negSucc 4530, Int.negSucc 91,
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1551037939786, Int.negSucc 3216901776817, Int.ofNat 3532097128709, Int.negSucc 4029082687635, Int.ofNat 4614841617481, Int.negSucc 5202184526188, Int.ofNat 5600516699990, Int.negSucc 5654509897544,
    Int.ofNat 5125710216619, Int.negSucc 3944422013920, Int.ofNat 2083703688694, Int.ofNat 112225252028, Int.negSucc 2187303255016, Int.ofNat 3410719226533, Int.negSucc 3354439451195, Int.ofNat 2009992848722,
    Int.negSucc 186052496257, Int.negSucc 1004020640056, Int.ofNat 1030250765583, Int.negSucc 462963318774, Int.ofNat 405612023315, Int.negSucc 774263577192, Int.ofNat 525659626650, Int.ofNat 701630572099,
    Int.negSucc 1491831280704, Int.ofNat 599019519597, Int.ofNat 899938661049, Int.negSucc 1110986423607, Int.ofNat 24962232068, Int.ofNat 722778629678, Int.negSucc 380926822323, Int.negSucc 187066060703,
    Int.ofNat 205336533445, Int.negSucc 38233458197, Int.ofNat 8027297644, Int.ofNat 54218473576, Int.negSucc 64969060246, Int.negSucc 21913961061, Int.ofNat 67970300841, Int.negSucc 22063873966,
    Int.negSucc 40034034244, Int.ofNat 6497628295, Int.ofNat 20892884917, Int.ofNat 10913206482, Int.negSucc 6671795484, Int.ofNat 2743286764, Int.negSucc 5790294495, Int.negSucc 8012703700,
    Int.ofNat 1220649777, Int.ofNat 3705183719, Int.ofNat 1503403242, Int.ofNat 987894641, Int.ofNat 155484807, Int.negSucc 870533646, Int.negSucc 134303444, Int.negSucc 271898903,
    Int.negSucc 31491596, Int.negSucc 26207443, Int.negSucc 2211118, Int.negSucc 958543, Int.negSucc 50266, Int.negSucc 11173, Int.negSucc 230, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2020206774363, Int.ofNat 3997538619990, Int.negSucc 3922958959533, Int.ofNat 3725969771132, Int.negSucc 3426063851812, Int.ofNat 2917332887275, Int.negSucc 2216181467296, Int.ofNat 1265705212079,
    Int.negSucc 155128361913, Int.negSucc 1023839907153, Int.ofNat 2049019821870, Int.negSucc 2683316760336, Int.ofNat 2728015236931, Int.negSucc 2107133718173, Int.ofNat 1041243668010, Int.ofNat 102775997951,
    Int.negSucc 841660147956, Int.ofNat 1048074684103, Int.negSucc 923075279873, Int.ofNat 802476312523, Int.negSucc 625988892042, Int.negSucc 13301282631, Int.ofNat 987956765159, Int.negSucc 1369028622679,
    Int.ofNat 479998196450, Int.ofNat 899938661049, Int.negSucc 1164238287400, Int.ofNat 156053249833, Int.ofNat 724085090895, Int.negSucc 555085796723, Int.negSucc 134996539955, Int.ofNat 310119652726,
    Int.negSucc 58820661651, Int.negSucc 33018563896, Int.ofNat 29617846526, Int.negSucc 49560276290, Int.ofNat 18126791067, Int.ofNat 58481276300, Int.negSucc 49391549617, Int.negSucc 29524048253,
    Int.ofNat 16025884993, Int.ofNat 10725900013, Int.ofNat 3654317113, Int.ofNat 1835936292, Int.ofNat 10414771942, Int.negSucc 9312329988, Int.negSucc 10281767404, Int.ofNat 620868692,
    Int.ofNat 2122238545, Int.ofNat 1772030439, Int.ofNat 2360550366, Int.ofNat 438603852, Int.negSucc 899858561, Int.negSucc 155316267, Int.negSucc 432366904, Int.negSucc 53591180,
    Int.negSucc 50218901, Int.negSucc 4502227, Int.negSucc 2070305, Int.negSucc 113681, Int.negSucc 26083, Int.negSucc 549, Int.negSucc 29, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 112119624889, Int.negSucc 163082457768, Int.ofNat 1702093554, Int.ofNat 277341579274, Int.negSucc 641298127590, Int.ofNat 1089203873296, Int.negSucc 1556536559191, Int.ofNat 2000830208161,
    Int.negSucc 2315311420887, Int.ofNat 2423117183679, Int.negSucc 2230936129580, Int.ofNat 1717123505808, Int.negSucc 938906663663, Int.ofNat 37176088691, Int.ofNat 749678593035, Int.negSucc 1253707098955,
    Int.ofNat 1350057868740, Int.negSucc 1128537900634, Int.ofNat 675497562188, Int.negSucc 56424051216, Int.negSucc 654898850385, Int.ofNat 1223954855534, Int.negSucc 1076563593406, Int.ofNat 127416537906,
    Int.ofNat 966216610001, Int.negSucc 1110986423607, Int.ofNat 156053249833, Int.ofNat 707399051789, Int.negSucc 635381168306, Int.negSucc 47432487636, Int.ofNat 368917900533, Int.negSucc 123176614384,
    Int.negSucc 73463267560, Int.ofNat 31445366427, Int.negSucc 4622247127, Int.ofNat 45682260950, Int.ofNat 13060949957, Int.negSucc 69359281542, Int.ofNat 7756131409, Int.ofNat 21547749107,
    Int.negSucc 13871567870, Int.negSucc 1347756214, Int.ofNat 15389574042, Int.ofNat 15000923355, Int.negSucc 13259407377, Int.negSucc 9214713747, Int.negSucc 175877850, Int.negSucc 1150913174,
    Int.ofNat 1844195724, Int.ofNat 3831634889, Int.ofNat 810021417, Int.negSucc 674274615, Int.negSucc 141475252, Int.negSucc 641198116, Int.negSucc 85324699, Int.negSucc 91247120,
    Int.negSucc 8700297, Int.negSucc 4244926, Int.negSucc 243839, Int.negSucc 57699, Int.negSucc 1242, Int.negSucc 68, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 994737725080, Int.negSucc 2010964598060, Int.ofNat 2022765540552, Int.negSucc 2061032219171, Int.ofNat 2054006632837, Int.negSucc 2024954643370, Int.ofNat 1886137039595, Int.negSucc 1660997825891,
    Int.ofNat 1270090180458, Int.negSucc 770714033233, Int.ofNat 142836891618, Int.ofNat 488028292369, Int.negSucc 1051866451580, Int.ofNat 1399927968817, Int.negSucc 1448316765309, Int.ofNat 1183458694219,
    Int.negSucc 630437125790, Int.negSucc 23285802771, Int.ofNat 685095494253, Int.negSucc 1088087010608, Int.ofNat 1102522632070, Int.negSucc 555441666515, Int.negSucc 357794806474, Int.ofNat 1029017703059,
    Int.negSucc 913205135252, Int.ofNat 24962232068, Int.ofNat 724085090895, Int.negSucc 635381168306, Int.negSucc 3788179264, Int.ofNat 379951267368, Int.negSucc 203166254028, Int.negSucc 75180074322,
    Int.ofNat 71641634658, Int.ofNat 23305907367, Int.ofNat 40923615706, Int.negSucc 35918952824, Int.negSucc 68154365802, Int.ofNat 54610192494, Int.ofNat 15200287950, Int.negSucc 44497070832,
    Int.ofNat 571418901, Int.ofNat 29995432493, Int.ofNat 14164182551, Int.negSucc 16152959017, Int.negSucc 4444823552, Int.negSucc 1462212271, Int.negSucc 5548667068, Int.ofNat 1781336490,
    Int.ofNat 4924921831, Int.ofNat 1202179291, Int.negSucc 72640766, Int.negSucc 65129678, Int.negSucc 882684225, Int.negSucc 126711268, Int.negSucc 157391406, Int.negSucc 15975564,
    Int.negSucc 8271414, Int.negSucc 496536, Int.negSucc 121079, Int.negSucc 2662, Int.negSucc 149, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 399038265681, Int.ofNat 769040073172, Int.negSucc 699244602007, Int.ofNat 568925107271, Int.negSucc 388755096982, Int.ofNat 149134151140, Int.ofNat 141928589045, Int.negSucc 463357228386,
    Int.ofNat 800681853415, Int.negSucc 1083893048266, Int.ofNat 1293542382107, Int.negSucc 1323939549607, Int.ofNat 1188859248048, Int.negSucc 816716894724, Int.ofNat 316740043839, Int.ofNat 273001561480,
    Int.negSucc 761745000995, Int.ofNat 1038221708849, Int.negSucc 980859872223, Int.ofNat 558731730830, Int.ofNat 90804631344, Int.negSucc 723135062525, Int.ofNat 940021058780, Int.negSucc 548735166692,
    Int.negSucc 205181439489, Int.ofNat 722778629678, Int.negSucc 555085796723, Int.negSucc 47432487636, Int.ofNat 379951267368, Int.negSucc 239935456374, Int.negSucc 55871351711, Int.ofNat 125036962494,
    Int.ofNat 12711966418, Int.ofNat 5381592771, Int.negSucc 53395661403, Int.negSucc 41580124255, Int.ofNat 83472507428, Int.negSucc 6280084108, Int.negSucc 65270273147, Int.ofNat 11044971328,
    Int.ofNat 38273184457, Int.ofNat 7935106766, Int.negSucc 15376020298, Int.ofNat 2883431009, Int.negSucc 3910750357, Int.negSucc 9901549712, Int.ofNat 1798456178, Int.ofNat 5088671702,
    Int.ofNat 1506354024, Int.ofNat 975884833, Int.ofNat 100328394, Int.negSucc 1119004358, Int.negSucc 174634569, Int.negSucc 258024551, Int.negSucc 27906186, Int.negSucc 15331488,
    Int.negSucc 960783, Int.negSucc 241252, Int.negSucc 5417, Int.negSucc 308, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 416417650260, Int.ofNat 855161353252, Int.negSucc 878901465001, Int.ofNat 940366329406, Int.negSucc 989477799114, Int.ofNat 1053010735590, Int.negSucc 1074237961454, Int.ofNat 1068122840783,
    Int.negSucc 979352166603, Int.ofNat 817392114773, Int.negSucc 553297962270, Int.ofNat 212045484396, Int.ofNat 173921631054, Int.negSucc 545568717494, Int.ofNat 808957179685, Int.negSucc 901612392460,
    Int.ofNat 756524391316, Int.negSucc 397069994866, Int.negSucc 87416136999, Int.ofNat 547611442205, Int.negSucc 756184218295, Int.ofNat 617285780896, Int.negSucc 127904034694, Int.negSucc 414933273019,
    Int.ofNat 623207368696, Int.negSucc 380926822323, Int.negSucc 134996539955, Int.ofNat 368917900533, Int.negSucc 203166254028, Int.negSucc 55871351711, Int.ofNat 149640417544, Int.negSucc 11021486394,
    Int.negSucc 36796044153, Int.negSucc 34788674657, Int.ofNat 868033535, Int.ofNat 77486101350, Int.negSucc 39718222350, Int.negSucc 61971986875, Int.ofNat 28422040784, Int.ofNat 32496782258,
    Int.negSucc 1683232906, Int.negSucc 7951565992, Int.ofNat 10676120719, Int.negSucc 8420567662, Int.negSucc 12871288119, Int.ofNat 2217054163, Int.ofNat 3901689910, Int.ofNat 1601103246,
    Int.ofNat 2440113098, Int.ofNat 370041673, Int.negSucc 1287676497, Int.negSucc 221481167, Int.negSucc 402522410, Int.negSucc 46425926, Int.negSucc 27056242, Int.negSucc 1767988,
    Int.negSucc 456828, Int.negSucc 10473, Int.negSucc 607, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 307548346554, Int.negSucc 612944861255, Int.ofNat 578830040294, Int.negSucc 536838233857, Int.ofNat 456077949402, Int.negSucc 359426822893, Int.ofNat 217489115011, Int.negSucc 56703821885,
    Int.negSucc 139558369122, Int.ofNat 336287632842, Int.negSucc 522497509023, Int.ofNat 659386614006, Int.negSucc 705176256679, Int.ofNat 648749755964, Int.negSucc 446210688231, Int.ofNat 168135984741,
    Int.ofNat 184271994493, Int.negSucc 451085105826, Int.ofNat 593609189563, Int.negSucc 497217871215, Int.ofNat 195316139380, Int.ofNat 174408056903, Int.negSucc 467550378377, Int.ofNat 430975359469,
    Int.negSucc 162673376119, Int.negSucc 187066060703, Int.ofNat 310119652726, Int.negSucc 123176614384, Int.negSucc 75180074322, Int.ofNat 125036962494, Int.negSucc 11021486394, Int.negSucc 55385419793,
    Int.negSucc 9569772577, Int.ofNat 39621663397, Int.ofNat 45670317427, Int.negSucc 76368343586, Int.negSucc 32742566092, Int.ofNat 48968777892, Int.ofNat 9310334063, Int.negSucc 12112931510,
    Int.ofNat 7936923269, Int.ofNat 16978536248, Int.negSucc 15711021491, Int.negSucc 13544993761, Int.ofNat 3342173614, Int.ofNat 1280435640, Int.ofNat 1396749059, Int.ofNat 4155750332,
    Int.ofNat 736940541, Int.negSucc 1306435327, Int.negSucc 254585310, Int.negSucc 598325483, Int.negSucc 73641161, Int.negSucc 45496531, Int.negSucc 3096221, Int.negSucc 822716,
    Int.negSucc 19257, Int.negSucc 1136, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 134742370213, Int.negSucc 269104883983, Int.ofNat 300751259653, Int.negSucc 328071943151, Int.ofNat 385460635857, Int.negSucc 426240037629, Int.ofNat 489830877091, Int.negSucc 513087446095,
    Int.ofNat 543489720466, Int.negSucc 501620478219, Int.ofNat 448308879335, Int.negSucc 302776440815, Int.ofNat 146443081111, Int.ofNat 71964561113, Int.negSucc 255259028021, Int.ofNat 401385151837,
    Int.negSucc 443216471658, Int.ofNat 349368419672, Int.negSucc 166867010726, Int.negSucc 102235113356, Int.ofNat 284835970290, Int.negSucc 361231459603, Int.ofNat 233622618920, Int.negSucc 4012096063,
    Int.negSucc 175096132359, Int.ofNat 205336533445, Int.negSucc 58820661651, Int.negSucc 73463267560, Int.ofNat 71641634658, Int.ofNat 12711966418, Int.negSucc 36796044153, Int.negSucc 9569772577,
    Int.ofNat 55242067688, Int.ofNat 17103531105, Int.negSucc 104887561067, Int.ofNat 8034690232, Int.ofNat 68210965590, Int.negSucc 26738475933, Int.negSucc 21407774780, Int.ofNat 31405096755,
    Int.ofNat 20862654606, Int.negSucc 25831719347, Int.negSucc 11853151431, Int.ofNat 5315456715, Int.negSucc 2426099222, Int.ofNat 876872802, Int.ofNat 5839401985, Int.ofNat 1165910394,
    Int.negSucc 1087548473, Int.negSucc 257250192, Int.negSucc 848648394, Int.negSucc 111495508, Int.negSucc 72951304, Int.negSucc 5163791, Int.negSucc 1410163, Int.negSucc 33700,
    Int.negSucc 2024, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 186803264478, Int.ofNat 387583753979, Int.negSucc 364642906394, Int.ofNat 366728445647, Int.negSucc 329266806424, Int.ofNat 308542721007, Int.negSucc 245697063474, Int.ofNat 188593747829,
    Int.negSucc 93690497616, Int.negSucc 2133135623, Int.ofNat 113803410670, Int.negSucc 218768435371, Int.ofNat 294133081796, Int.negSucc 340055435747, Int.ofNat 306750661993, Int.negSucc 232839895018,
    Int.ofNat 80238530165, Int.ofNat 69102114752, Int.negSucc 209241535821, Int.ofNat 263545044180, Int.negSucc 219078014614, Int.ofNat 96368664339, Int.ofNat 52041423135, Int.negSucc 137676816224,
    Int.ofNat 116458129892, Int.negSucc 38233458197, Int.negSucc 33018563896, Int.ofNat 31445366427, Int.ofNat 23305907367, Int.ofNat 5381592771, Int.negSucc 34788674657, Int.ofNat 39621663397,
    Int.ofNat 17103531105, Int.negSucc 115655552365, Int.ofNat 37134937782, Int.ofNat 81893166500, Int.negSucc 63652047129, Int.negSucc 28539321888, Int.ofNat 58273342643, Int.ofNat 22570497730,
    Int.negSucc 37852529613, Int.negSucc 8555751390, Int.ofNat 8020160271, Int.negSucc 6529513048, Int.ofNat 114112586, Int.ofNat 7158125388, Int.ofNat 1597818688, Int.negSucc 560471256,
    Int.negSucc 211833183, Int.negSucc 1150418948, Int.negSucc 161302312, Int.negSucc 111613584, Int.negSucc 8206258, Int.negSucc 2301880, Int.negSucc 56166, Int.negSucc 3436,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12831546305, Int.ofNat 26694660558, Int.negSucc 43361327824, Int.ofNat 61065156525, Int.negSucc 94571592418, Int.ofNat 125320265840, Int.negSucc 169888475389, Int.ofNat 203514935801,
    Int.negSucc 243258673774, Int.ofNat 259190518834, Int.negSucc 266587609834, Int.ofNat 238212572563, Int.negSucc 187096169922, Int.ofNat 103993803152, Int.negSucc 2536682016, Int.negSucc 96941538186,
    Int.ofNat 179538923494, Int.negSucc 212563473124, Int.ofNat 189611693225, Int.negSucc 119319523892, Int.ofNat 8994943553, Int.ofNat 64813371147, Int.negSucc 117445601926, Int.ofNat 88411874500,
    Int.negSucc 38361515072, Int.ofNat 8027297644, Int.ofNat 29617846526, Int.negSucc 4622247127, Int.ofNat 40923615706, Int.negSucc 53395661403, Int.ofNat 868033535, Int.ofNat 45670317427,
    Int.negSucc 104887561067, Int.ofNat 37134937782, Int.ofNat 86850901360, Int.negSucc 86993038398, Int.negSucc 33018815432, Int.ofNat 82005790620, Int.ofNat 22977068572, Int.negSucc 49932179769,
    Int.negSucc 4816500918, Int.ofNat 11090201778, Int.negSucc 10261107019, Int.negSucc 751975228, Int.ofNat 7839629605, Int.ofNat 1964923943, Int.ofNat 302147870, Int.negSucc 104696238,
    Int.negSucc 1493137512, Int.negSucc 223219198, Int.negSucc 163036853, Int.negSucc 12433355, Int.negSucc 3580415, Int.negSucc 89206, Int.negSucc 5558, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 109513511797, Int.negSucc 214156243271, Int.ofNat 219655525052, Int.negSucc 213654553081, Int.ofNat 216901622752, Int.negSucc 203612083197, Int.ofNat 197406066307, Int.negSucc 167775787182,
    Int.ofNat 142930730272, Int.negSucc 90264671849, Int.ofNat 42478393349, Int.ofNat 26932378902, Int.negSucc 86153431535, Int.ofNat 142638609545, Int.negSucc 181235166970, Int.ofNat 179864810804,
    Int.negSucc 165458081579, Int.ofNat 89247654214, Int.negSucc 33114076160, Int.negSucc 59663876285, Int.ofNat 93947906952, Int.negSucc 108344599769, Int.ofNat 88511837409, Int.negSucc 20769905223,
    Int.ofNat 2579979346, Int.ofNat 54218473576, Int.negSucc 49560276290, Int.ofNat 45682260950, Int.negSucc 35918952824, Int.negSucc 41580124255, Int.ofNat 77486101350, Int.negSucc 76368343586,
    Int.ofNat 8034690232, Int.ofNat 81893166500, Int.negSucc 86993038398, Int.negSucc 34551701242, Int.ofNat 95957958055, Int.ofNat 22916355305, Int.negSucc 59776420337, Int.negSucc 1659793620,
    Int.ofNat 14016494702, Int.negSucc 13070790595, Int.negSucc 1566363972, Int.ofNat 7782697306, Int.ofNat 2213534674, Int.ofNat 1463139189, Int.ofNat 68099422, Int.negSucc 1859188342,
    Int.negSucc 295786945, Int.negSucc 227491961, Int.negSucc 17967940, Int.negSucc 5309292, Int.negSucc 135083, Int.negSucc 8576, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21875106296, Int.ofNat 48692211587, Int.negSucc 34581749491, Int.ofNat 28936296356, Int.negSucc 6699980937, Int.negSucc 11148629274, Int.ofNat 39156584698, Int.negSucc 68861744373,
    Int.ofNat 95852455806, Int.negSucc 131457458087, Int.ofNat 143602067796, Int.negSucc 171070506617, Int.ofNat 150380336119, Int.negSucc 151995484556, Int.ofNat 90528821132, Int.negSucc 60128338940,
    Int.negSucc 18686106546, Int.ofNat 59909479208, Int.negSucc 99938504969, Int.ofNat 114742023946, Int.negSucc 76196322543, Int.ofNat 55753255241, Int.ofNat 21877775760, Int.negSucc 42353996464,
    Int.ofNat 70996537344, Int.negSucc 64969060246, Int.ofNat 18126791067, Int.ofNat 13060949957, Int.negSucc 68154365802, Int.ofNat 83472507428, Int.negSucc 39718222350, Int.negSucc 32742566092,
    Int.ofNat 68210965590, Int.negSucc 63652047129, Int.negSucc 33018815432, Int.ofNat 95957958055, Int.ofNat 22852906210, Int.negSucc 65310513264, Int.ofNat 341141929, Int.ofNat 16292231163,
    Int.negSucc 14801123272, Int.negSucc 2212238553, Int.ofNat 7116799565, Int.ofNat 2324686460, Int.ofNat 2812708375, Int.ofNat 296252081, Int.negSucc 2225710033, Int.negSucc 375675449,
    Int.negSucc 303358901, Int.negSucc 24777051, Int.negSucc 7508985, Int.negSucc 195120, Int.negSucc 12626, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 66262937417, Int.ofNat 115908428367, Int.negSucc 135950949108, Int.ofNat 120926669569, Int.negSucc 143862707923, Int.ofNat 126555189378, Int.negSucc 148872624290, Int.ofNat 123802978515,
    Int.negSucc 138749981438, Int.ofNat 100733776112, Int.negSucc 100128581357, Int.ofNat 49115802503, Int.negSucc 28928365353, Int.negSucc 23104047341, Int.ofNat 54994636042, Int.negSucc 82251015626,
    Int.ofNat 104627009255, Int.negSucc 82816248327, Int.ofNat 76551013315, Int.negSucc 14678688531, Int.negSucc 12231876717, Int.ofNat 59782425895, Int.negSucc 72027301746, Int.ofNat 56111634647,
    Int.negSucc 31342616326, Int.negSucc 21913961061, Int.ofNat 58481276300, Int.negSucc 69359281542, Int.ofNat 54610192494, Int.negSucc 6280084108, Int.negSucc 61971986875, Int.ofNat 48968777892,
    Int.negSucc 26738475933, Int.negSucc 28539321888, Int.ofNat 82005790620, Int.ofNat 22916355305, Int.negSucc 65310513264, Int.ofNat 1013017086, Int.ofNat 17531442805, Int.negSucc 15637269191,
    Int.negSucc 2637528042, Int.ofNat 6174214822, Int.ofNat 2322428897, Int.ofNat 4179272123, Int.ofNat 553906545, Int.negSucc 2567595538, Int.negSucc 457756905, Int.negSucc 386749177,
    Int.negSucc 32613147, Int.negSucc 10132839, Int.negSucc 268950, Int.negSucc 17744, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31151045362, Int.negSucc 78035536555, Int.ofNat 58255712760, Int.negSucc 68642062363, Int.ofNat 45363827292, Int.negSucc 48222010391, Int.ofNat 22184617712, Int.negSucc 15356346439,
    Int.negSucc 10842605309, Int.ofNat 27319408909, Int.negSucc 47384434556, Int.ofNat 68421129032, Int.negSucc 72297534235, Int.ofNat 86862288649, Int.negSucc 65788166478, Int.ofNat 62298181651,
    Int.negSucc 19993207167, Int.negSucc 1197100189, Int.ofNat 40122034611, Int.negSucc 58150972433, Int.ofNat 61556739144, Int.negSucc 49600588857, Int.ofNat 15704172298, Int.ofNat 23095280080,
    Int.negSucc 49292922706, Int.ofNat 67970300841, Int.negSucc 49391549617, Int.ofNat 7756131409, Int.ofNat 15200287950, Int.negSucc 65270273147, Int.ofNat 28422040784, Int.ofNat 9310334063,
    Int.negSucc 21407774780, Int.ofNat 58273342643, Int.ofNat 22977068572, Int.negSucc 59776420337, Int.ofNat 341141929, Int.ofNat 17531442805, Int.negSucc 15870978919, Int.negSucc 2842433486,
    Int.ofNat 5374499441, Int.ofNat 2263820148, Int.ofNat 5359350045, Int.ofNat 802934670, Int.negSucc 2860793976, Int.negSucc 535560089, Int.negSucc 471551003, Int.negSucc 40987809,
    Int.negSucc 13050474, Int.negSucc 353882, Int.negSucc 23815, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19836299277, Int.negSucc 37853934265, Int.ofNat 42525060543, Int.negSucc 42370546368, Int.ofNat 50127785808, Int.negSucc 49606803422, Int.ofNat 59276580739, Int.negSucc 55487660748,
    Int.ofNat 63959856471, Int.negSucc 53553947373, Int.ofNat 56057955108, Int.negSucc 36947632752, Int.ofNat 29468640101, Int.negSucc 4076664666, Int.negSucc 11679368667, Int.ofNat 33762881294,
    Int.negSucc 46174285116, Int.ofNat 51558998001, Int.negSucc 43684939198, Int.ofNat 28190720535, Int.ofNat 4013852075, Int.negSucc 23188885542, Int.ofNat 53538290056, Int.negSucc 51274870142,
    Int.ofNat 39709499878, Int.negSucc 22063873966, Int.negSucc 29524048253, Int.ofNat 21547749107, Int.negSucc 44497070832, Int.ofNat 11044971328, Int.ofNat 32496782258, Int.negSucc 12112931510,
    Int.ofNat 31405096755, Int.ofNat 22570497730, Int.negSucc 49932179769, Int.negSucc 1659793620, Int.ofNat 16292231163, Int.negSucc 15637269191, Int.negSucc 2842433486, Int.ofNat 5063453313,
    Int.ofNat 2213412910, Int.ofNat 6160173919, Int.ofNat 1000675369, Int.negSucc 3085041197, Int.negSucc 602066201, Int.negSucc 550012583, Int.negSucc 49197196, Int.negSucc 16046621,
    Int.negSucc 444621, Int.negSucc 30532, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 15593777009, Int.ofNat 33210481000, Int.negSucc 29818223256, Int.ofNat 30193366080, Int.negSucc 25189678983, Int.ofNat 23138590066, Int.negSucc 16040954902, Int.ofNat 10736189783,
    Int.negSucc 1415752605, Int.negSucc 6922163663, Int.ofNat 17380192463, Int.negSucc 25850078720, Int.ofNat 34533112045, Int.negSucc 36581737656, Int.ofNat 39621997269, Int.negSucc 27388601115,
    Int.ofNat 23384827307, Int.ofNat 4513752211, Int.negSucc 10509233232, Int.ofNat 39757072813, Int.negSucc 38633492706, Int.ofNat 42373367391, Int.negSucc 34084618584, Int.negSucc 353538046,
    Int.negSucc 1825053919, Int.negSucc 40034034244, Int.ofNat 16025884993, Int.negSucc 13871567870, Int.ofNat 571418901, Int.ofNat 38273184457, Int.negSucc 1683232906, Int.ofNat 7936923269,
    Int.ofNat 20862654606, Int.negSucc 37852529613, Int.negSucc 4816500918, Int.ofNat 14016494702, Int.negSucc 14801123272, Int.negSucc 2637528042, Int.ofNat 5374499441, Int.ofNat 2213412910,
    Int.ofNat 6443802031, Int.ofNat 1110240535, Int.negSucc 3225492563, Int.negSucc 650714661, Int.negSucc 613836795, Int.negSucc 56406951, Int.negSucc 18840731, Int.negSucc 533545,
    Int.negSucc 37402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8415702875, Int.ofNat 16919296257, Int.negSucc 17817237866, Int.ofNat 19343377271, Int.negSucc 20419974323, Int.ofNat 23582989221, Int.negSucc 23406087814, Int.ofNat 28084923809,
    Int.negSucc 24331910767, Int.ofNat 29983586267, Int.negSucc 19653705117, Int.ofNat 25426620270, Int.negSucc 6303556351, Int.ofNat 11581443716, Int.ofNat 14586735734, Int.negSucc 9536238605,
    Int.ofNat 33581598200, Int.negSucc 28191732678, Int.ofNat 34633551028, Int.negSucc 31018246779, Int.ofNat 9246441231, Int.negSucc 14524363403, Int.negSucc 24146992558, Int.ofNat 4828720578,
    Int.negSucc 26424660451, Int.ofNat 6497628295, Int.ofNat 10725900013, Int.negSucc 1347756214, Int.ofNat 29995432493, Int.ofNat 7935106766, Int.negSucc 7951565992, Int.ofNat 16978536248,
    Int.negSucc 25831719347, Int.negSucc 8555751390, Int.ofNat 11090201778, Int.negSucc 13070790595, Int.negSucc 2212238553, Int.ofNat 6174214822, Int.ofNat 2263820148, Int.ofNat 6160173919,
    Int.ofNat 1110240535, Int.negSucc 3273284222, Int.negSucc 676424818, Int.negSucc 655593972, Int.negSucc 61786465, Int.negSucc 21127193, Int.negSucc 611625, Int.negSucc 43787,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10158769753, Int.negSucc 7208635724, Int.ofNat 19875437534, Int.negSucc 5377365497, Int.ofNat 18266343509, Int.negSucc 1347540563, Int.ofNat 14722264782, Int.ofNat 5313512491,
    Int.ofNat 8314892487, Int.ofNat 14389662073, Int.negSucc 1303368123, Int.ofNat 23909566678, Int.negSucc 12771241178, Int.ofNat 29303029693, Int.negSucc 22222643817, Int.ofNat 24530689626,
    Int.negSucc 24419876255, Int.ofNat 7050814912, Int.negSucc 16947404238, Int.negSucc 15025637801, Int.negSucc 4821031786, Int.negSucc 22823336674, Int.ofNat 1982492473, Int.negSucc 4413728637,
    Int.ofNat 1025996763, Int.ofNat 20892884917, Int.ofNat 3654317113, Int.ofNat 15389574042, Int.ofNat 14164182551, Int.negSucc 15376020298, Int.ofNat 10676120719, Int.negSucc 15711021491,
    Int.negSucc 11853151431, Int.ofNat 8020160271, Int.negSucc 10261107019, Int.negSucc 1566363972, Int.ofNat 7116799565, Int.ofNat 2322428897, Int.ofNat 5359350045, Int.ofNat 1000675369,
    Int.negSucc 3225492563, Int.negSucc 676424818, Int.negSucc 670128271, Int.negSucc 64664138, Int.negSucc 22629115, Int.negSucc 669875, Int.negSucc 49000, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10076089297, Int.negSucc 1648986594, Int.ofNat 20639436901, Int.negSucc 3183939086, Int.ofNat 21893187488, Int.negSucc 6187272083, Int.ofNat 23221283571, Int.negSucc 10359309959,
    Int.ofNat 23317874536, Int.negSucc 14901629916, Int.ofNat 20329894222, Int.negSucc 18359804121, Int.ofNat 12573564200, Int.negSucc 18953857116, Int.ofNat 269715534, Int.negSucc 15688489433,
    Int.negSucc 12303072922, Int.negSucc 9730331224, Int.negSucc 16878171971, Int.negSucc 4212581359, Int.negSucc 7128726403, Int.negSucc 917314883, Int.ofNat 10998622784, Int.ofNat 3082076239,
    Int.ofNat 17861913270, Int.ofNat 10913206482, Int.ofNat 1835936292, Int.ofNat 15000923355, Int.negSucc 16152959017, Int.ofNat 2883431009, Int.negSucc 8420567662, Int.negSucc 13544993761,
    Int.ofNat 5315456715, Int.negSucc 6529513048, Int.negSucc 751975228, Int.ofNat 7782697306, Int.ofNat 2324686460, Int.ofNat 4179272123, Int.ofNat 802934670, Int.negSucc 3085041197,
    Int.negSucc 650714661, Int.negSucc 655593972, Int.negSucc 64664138, Int.negSucc 23152935, Int.negSucc 701032, Int.negSucc 52419, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6397996828, Int.ofNat 13743471434, Int.negSucc 13126041031, Int.ofNat 12593059570, Int.negSucc 14019486213, Int.ofNat 10074085752, Int.negSucc 15177339994, Int.ofNat 5906856993,
    Int.negSucc 16100077283, Int.ofNat 113756125, Int.negSucc 16173517202, Int.negSucc 6410632497, Int.negSucc 14899931076, Int.negSucc 11394315894, Int.negSucc 12193300220, Int.negSucc 11511303948,
    Int.negSucc 8407326069, Int.negSucc 4521494447, Int.negSucc 3766112894, Int.ofNat 7038896906, Int.ofNat 2263791136, Int.ofNat 14294568804, Int.ofNat 9799484213, Int.ofNat 8417640531,
    Int.ofNat 15056771782, Int.negSucc 6671795484, Int.ofNat 10414771942, Int.negSucc 13259407377, Int.negSucc 4444823552, Int.negSucc 3910750357, Int.negSucc 12871288119, Int.ofNat 3342173614,
    Int.negSucc 2426099222, Int.ofNat 114112586, Int.ofNat 7839629605, Int.ofNat 2213534674, Int.ofNat 2812708375, Int.ofNat 553906545, Int.negSucc 2860793976, Int.negSucc 602066201,
    Int.negSucc 613836795, Int.negSucc 61786465, Int.negSucc 22629115, Int.negSucc 701032, Int.negSucc 53610, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2126603988, Int.negSucc 16171071129, Int.negSucc 4669624104, Int.negSucc 16287801747, Int.negSucc 5815524512, Int.negSucc 16376385354, Int.negSucc 7338393995, Int.negSucc 16159372921,
    Int.negSucc 8544180233, Int.negSucc 15260669522, Int.negSucc 8377415721, Int.negSucc 13265459616, Int.negSucc 5699941588, Int.negSucc 9792952678, Int.negSucc 97961205, Int.negSucc 4582965258,
    Int.ofNat 6918903204, Int.ofNat 2282220521, Int.ofNat 11380562449, Int.ofNat 9751406923, Int.ofNat 8833751773, Int.ofNat 14871756326, Int.negSucc 755233761, Int.ofNat 13139495935,
    Int.negSucc 9802052759, Int.ofNat 2743286764, Int.negSucc 9312329988, Int.negSucc 9214713747, Int.negSucc 1462212271, Int.negSucc 9901549712, Int.ofNat 2217054163, Int.ofNat 1280435640,
    Int.ofNat 876872802, Int.ofNat 7158125388, Int.ofNat 1964923943, Int.ofNat 1463139189, Int.ofNat 296252081, Int.negSucc 2567595538, Int.negSucc 535560089, Int.negSucc 550012583,
    Int.negSucc 56406951, Int.negSucc 21127193, Int.negSucc 669875, Int.negSucc 52419, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7986432435, Int.negSucc 4995254309, Int.negSucc 15752479942, Int.negSucc 4595446547, Int.negSucc 15016051789, Int.negSucc 3631739591, Int.negSucc 13549746746, Int.negSucc 1844625970,
    Int.negSucc 11044870660, Int.ofNat 947578686, Int.negSucc 7195072627, Int.ofNat 4542670774, Int.negSucc 1878030061, Int.ofNat 7997154661, Int.ofNat 4553087917, Int.ofNat 9539289281,
    Int.ofNat 10901008935, Int.ofNat 7288780023, Int.ofNat 14906853109, Int.ofNat 1006976885, Int.ofNat 13784577293, Int.negSucc 6253257341, Int.ofNat 6256224322, Int.negSucc 9282657508,
    Int.negSucc 4436120412, Int.negSucc 5790294495, Int.negSucc 10281767404, Int.negSucc 175877850, Int.negSucc 5548667068, Int.ofNat 1798456178, Int.ofNat 3901689910, Int.ofNat 1396749059,
    Int.ofNat 5839401985, Int.ofNat 1597818688, Int.ofNat 302147870, Int.ofNat 68099422, Int.negSucc 2225710033, Int.negSucc 457756905, Int.negSucc 471551003, Int.negSucc 49197196,
    Int.negSucc 18840731, Int.negSucc 611625, Int.negSucc 49000, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2133978031, Int.negSucc 6033364404, Int.ofNat 4525954417, Int.negSucc 4995903402, Int.ofNat 5267105479, Int.negSucc 2886378963, Int.ofNat 6362810436, Int.ofNat 301241358,
    Int.ofNat 7510996542, Int.ofNat 4416075983, Int.ofNat 8160007886, Int.ofNat 8969445658, Int.ofNat 7542246643, Int.ofNat 12963310938, Int.ofNat 4969052546, Int.ofNat 14883992531,
    Int.ofNat 448689088, Int.ofNat 13121563579, Int.negSucc 4672934459, Int.ofNat 7034318107, Int.negSucc 7864786949, Int.negSucc 1618921610, Int.negSucc 7089434110, Int.negSucc 8245193535,
    Int.negSucc 3108356985, Int.negSucc 8012703700, Int.ofNat 620868692, Int.negSucc 1150913174, Int.ofNat 1781336490, Int.ofNat 5088671702, Int.ofNat 1601103246, Int.ofNat 4155750332,
    Int.ofNat 1165910394, Int.negSucc 560471256, Int.negSucc 104696238, Int.negSucc 1859188342, Int.negSucc 375675449, Int.negSucc 386749177, Int.negSucc 40987809, Int.negSucc 16046621,
    Int.negSucc 533545, Int.negSucc 43787, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 4111693071, Int.ofNat 7130668353, Int.ofNat 8627853606, Int.ofNat 7015920091, Int.ofNat 9770860364, Int.ofNat 6667887002, Int.ofNat 11419945775, Int.ofNat 5864623595,
    Int.ofNat 13129782761, Int.ofNat 4336860148, Int.ofNat 14205764847, Int.ofNat 1903145466, Int.ofNat 13764608952, Int.negSucc 1305931691, Int.ofNat 11001090405, Int.negSucc 4624516218,
    Int.ofNat 5723873889, Int.negSucc 6871002726, Int.negSucc 987621179, Int.negSucc 6888658219, Int.negSucc 6550536042, Int.negSucc 4517943844, Int.negSucc 7899902062, Int.negSucc 1147412948,
    Int.negSucc 3980827818, Int.ofNat 1220649777, Int.ofNat 2122238545, Int.ofNat 1844195724, Int.ofNat 4924921831, Int.ofNat 1506354024, Int.ofNat 2440113098, Int.ofNat 736940541,
    Int.negSucc 1087548473, Int.negSucc 211833183, Int.negSucc 1493137512, Int.negSucc 295786945, Int.negSucc 303358901, Int.negSucc 32613147, Int.negSucc 13050474, Int.negSucc 444621,
    Int.negSucc 37402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 997725855, Int.ofNat 13381073887, Int.ofNat 1771996136, Int.ofNat 13292204730, Int.ofNat 1090708410, Int.ofNat 12944840979, Int.negSucc 63296824, Int.ofNat 12025837835,
    Int.negSucc 1655584134, Int.ofNat 10154647108, Int.negSucc 3521822590, Int.ofNat 7044401750, Int.negSucc 5294061986, Int.ofNat 2759550152, Int.negSucc 6408951548, Int.negSucc 2003100320,
    Int.negSucc 6290770435, Int.negSucc 5828540144, Int.negSucc 4720015773, Int.negSucc 7019361547, Int.negSucc 2175072449, Int.negSucc 4703186800, Int.ofNat 264451481, Int.negSucc 66255982,
    Int.ofNat 1627768467, Int.ofNat 3705183719, Int.ofNat 1772030439, Int.ofNat 3831634889, Int.ofNat 1202179291, Int.ofNat 975884833, Int.ofNat 370041673, Int.negSucc 1306435327,
    Int.negSucc 257250192, Int.negSucc 1150418948, Int.negSucc 223219198, Int.negSucc 227491961, Int.negSucc 24777051, Int.negSucc 10132839, Int.negSucc 353882, Int.negSucc 30532,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3377731886, Int.negSucc 3818654745, Int.ofNat 6450559256, Int.negSucc 4111779433, Int.ofNat 5515654413, Int.negSucc 4641364303, Int.ofNat 3914753432, Int.negSucc 5281387573,
    Int.ofNat 1668739562, Int.negSucc 5823771441, Int.negSucc 1034437408, Int.negSucc 5991375480, Int.negSucc 3731868406, Int.negSucc 5508207735, Int.negSucc 5668186248, Int.negSucc 4238457916,
    Int.negSucc 5991535570, Int.negSucc 2343533407, Int.negSucc 4229301666, Int.negSucc 325383329, Int.negSucc 875907910, Int.ofNat 1174278659, Int.ofNat 2427807485, Int.ofNat 1757044979,
    Int.ofNat 3719194905, Int.ofNat 1503403242, Int.ofNat 2360550366, Int.ofNat 810021417, Int.negSucc 72640766, Int.ofNat 100328394, Int.negSucc 1287676497, Int.negSucc 254585310,
    Int.negSucc 848648394, Int.negSucc 161302312, Int.negSucc 163036853, Int.negSucc 17967940, Int.negSucc 7508985, Int.negSucc 268950, Int.negSucc 23815, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2778006582, Int.negSucc 1864151921, Int.negSucc 5556121073, Int.negSucc 2289542659, Int.negSucc 5529102464, Int.negSucc 3064168834, Int.negSucc 5396824077, Int.negSucc 4017118378,
    Int.negSucc 5045483309, Int.negSucc 4863002729, Int.negSucc 4359842781, Int.negSucc 5216648243, Int.negSucc 3280863047, Int.negSucc 4687826161, Int.negSucc 1874130767, Int.negSucc 3080931393,
    Int.negSucc 369131345, Int.negSucc 645499251, Int.ofNat 885956663, Int.ofNat 1805358864, Int.ofNat 1574082525, Int.ofNat 3162802238, Int.ofNat 1588920388, Int.ofNat 2741107972,
    Int.ofNat 1099348183, Int.ofNat 987894641, Int.ofNat 438603852, Int.negSucc 674274615, Int.negSucc 65129678, Int.negSucc 1119004358, Int.negSucc 221481167, Int.negSucc 598325483,
    Int.negSucc 111495508, Int.negSucc 111613584, Int.negSucc 12433355, Int.negSucc 5309292, Int.negSucc 195120, Int.negSucc 17744, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2198387062, Int.negSucc 3824158114, Int.negSucc 4396904542, Int.negSucc 3652463087, Int.negSucc 4360829322, Int.negSucc 3292124751, Int.negSucc 4185317688, Int.negSucc 2721619121,
    Int.negSucc 3723773174, Int.negSucc 1938475119, Int.negSucc 2838029530, Int.negSucc 988833077, Int.negSucc 1484374559, Int.ofNat 10511210, Int.ofNat 185501833, Int.ofNat 878540118,
    Int.ofNat 1771404384, Int.ofNat 1421730619, Int.ofNat 2714796327, Int.ofNat 1521691352, Int.ofNat 2585572693, Int.ofNat 1210313471, Int.ofNat 1450243506, Int.ofNat 671471828,
    Int.negSucc 6383423, Int.ofNat 155484807, Int.negSucc 899858561, Int.negSucc 141475252, Int.negSucc 882684225, Int.negSucc 174634569, Int.negSucc 402522410, Int.negSucc 73641161,
    Int.negSucc 72951304, Int.negSucc 8206258, Int.negSucc 3580415, Int.negSucc 135083, Int.negSucc 12626, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 588084844, Int.negSucc 1870933640, Int.negSucc 1092050353, Int.negSucc 1664238835, Int.negSucc 844704097, Int.negSucc 1238847842, Int.negSucc 452441952, Int.negSucc 588501992,
    Int.ofNat 44952707, Int.ofNat 254627216, Int.ofNat 578295836, Int.ofNat 1182447984, Int.ofNat 1049628865, Int.ofNat 1991679408, Int.ofNat 1349976603, Int.ofNat 2416864117,
    Int.ofNat 1396237782, Int.ofNat 2240170221, Int.ofNat 1174732113, Int.ofNat 1451694182, Int.ofNat 764500035, Int.ofNat 351510919, Int.ofNat 315294687, Int.negSucc 552135520,
    Int.negSucc 18623695, Int.negSucc 870533646, Int.negSucc 155316267, Int.negSucc 641198116, Int.negSucc 126711268, Int.negSucc 258024551, Int.negSucc 46425926, Int.negSucc 45496531,
    Int.negSucc 5163791, Int.negSucc 2301880, Int.negSucc 89206, Int.negSucc 8576, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 505823743, Int.ofNat 634166640, Int.ofNat 1080507796, Int.ofNat 717320763, Int.ofNat 1275601336, Int.ofNat 865853987, Int.ofNat 1559403984, Int.ofNat 1044369022,
    Int.ofNat 1861957834, Int.ofNat 1202323307, Int.ofNat 2079420540, Int.ofNat 1282135152, Int.ofNat 2089730899, Int.ofNat 1235005836, Int.ofNat 1795129658, Int.ofNat 1041996284,
    Int.ofNat 1186105853, Int.ofNat 731154119, Int.ofNat 393172433, Int.ofNat 377359766, Int.negSucc 329912953, Int.ofNat 76604734, Int.negSucc 726722916, Int.negSucc 97992270,
    Int.negSucc 709512618, Int.negSucc 134303444, Int.negSucc 432366904, Int.negSucc 85324699, Int.negSucc 157391406, Int.negSucc 27906186, Int.negSucc 27056242, Int.negSucc 3096221,
    Int.negSucc 1410163, Int.negSucc 56166, Int.negSucc 5558, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 574329155, Int.ofNat 1847523050, Int.ofNat 1153110973, Int.ofNat 1847444881, Int.ofNat 1160494428, Int.ofNat 1826220756, Int.ofNat 1154193358, Int.ofNat 1745484854,
    Int.ofNat 1111144132, Int.ofNat 1559403449, Int.ofNat 1009279797, Int.ofNat 1233062477, Int.ofNat 837546943, Int.ofNat 767951174, Int.ofNat 605511192, Int.ofNat 224378421,
    Int.ofNat 347145475, Int.negSucc 278559466, Int.ofNat 113349055, Int.negSucc 603390602, Int.negSucc 47538552, Int.negSucc 668857556, Int.negSucc 113261596, Int.negSucc 511728735,
    Int.negSucc 100323838, Int.negSucc 271898903, Int.negSucc 53591180, Int.negSucc 91247120, Int.negSucc 15975564, Int.negSucc 15331488, Int.negSucc 1767988, Int.negSucc 822716,
    Int.negSucc 33700, Int.negSucc 3436, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_4_r3_e0_M : List (List Int) := bx_LHA_4_r3_e0_p0 ++ bx_LHA_4_r3_e0_p1 ++ bx_LHA_4_r3_e0_p2 ++ bx_LHA_4_r3_e0_p3 ++ bx_LHA_4_r3_e0_p4 ++ bx_LHA_4_r3_e0_p5 ++ bx_LHA_4_r3_e0_p6
private def bx_LHA_4_r3_e0 : List (List Int) × Nat := (bx_LHA_4_r3_e0_M, 5047526493405877)
private def bx_LHA_4_r3 : List (List (List Int) × Nat) := [bx_LHA_4_r3_e0]

private def bx_LHA_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x44caad5e6f7a6b71da 0xd2ee99aa3f491d83262 true 0xce710f913bd3938aef1b26eb134aaa9f296082e87c9612877a29d3c24ea6bf3c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8a97c7bba5237b5e1ab39b5e51d155e76e2303bd992a7f9f7089920e3b332400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008699849e5ab63a08a740bef54967d1c231a0b2b0f58de88ff97e60ee7a238772f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec2754398a292e0b39c1c5ca2e554c3e20fb92397bf971baa33ccc551c202ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001950dca3d3ac8058fce9ed3d432d38f6ce2444bc9f6d5d9403379fc069604614d880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa4a065af1648e697d7d7381909b89b06300d345e1c49a064d10e7ca0fdc34c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022cd458133170cad656661082a2fa9eb285a7255340dfbef259d325a7730a9c642000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040f734b95ebe164abad9d043aa04c9a5c1b44c499500fb75e9dd3a36f26915d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab41a0892b0e7a8bec7dc7e14437a4cbf101548bd50d626f4f63aa395ba49ced000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004476fe562ca73d5a7bbd5a189bd75039f3c9d27568011018b251076705ca6d94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccbd5dc9807289e8edbd89ba5a4fe20736552014e35516b27913592c1e2da99c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4e6661d9348ed48d08742855fba18a968a9cccdba213c52adf2ed22cb24c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ccef96e3261abe8ef639fde8eb7dc9863aff586a3761c32a0daf46ea7e70c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011736b7f0dc34a5350a0b78ff7683f7d58654b8fe0831b176abed9eb94e534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee3dd5984bbe5108676eb1c5ba92300e1b24997771e5c69952caf60066921400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2fffbde64b39d733efcda502a8b0d0e6ccb2653f527191b8ae340ca421f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274cbd304398e49e37ded702b7873918d53f11e170f466ca757062d76f702000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb1d4020debb6e9bbf4efb81c639624405472ea6b4048f1917e5f50b7eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8d92df2801d68f41be3453c4e035ffffbbc5291cc62cc68e9c77c27e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000253425d448db23de6c0b526bbeb6c6ab584ec038de8f10e48864d3194c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074960356a21a0ecb9ec1cb9f9a70304c0ff1fffcf6428c4f4950ce88ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000427e04bbd616c4e736b57a6d1631fef3d2d8f8effab5ecb496c9742bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000875ad30582dd3a42b4bdd66f0654d9e79b7d65b6bca2a59ab957931a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afe22c4ae8db02dba5071d4a7b1b9fb98d2bf1d6b7a7dbdabd13a240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8acee5e348e9fd9c93332a3780f73ea14cbdd0e805f85016fb7c740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606122a527c2dee63e04f29630167e7ef3fad7ea8a20c091f4c0530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057105d02f1c1214c3434af0098b0643eb6a6fe80fe0b5397169c8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f903010cc1c575dc85ff6704385ce447db1a1fa5c1b02a656d3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b5d6014fdf09e1338a1fe1a5ab474fb69c23885be887202de880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000335e47452323b79c39a8819427dfee927a20b37cdc3c16f82ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157a2f43c3c41872c92cac3e76e545907cfc463eef804beaf2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f11ac5932ecc6cd68ccef132611c09c0dfa88429f32d6fb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007736d7f4b16c0e898a763d859fa641057018ec044ff52e92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a36fe4cd26e261ac2085a7641ae1ae55c5f127c48747f60800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206a9bed8c2808801465b38fd93ffface137a66ae36518a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d50bd1889dbf4d5ff715487217d139ac786469115b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006de99b70769a615e66cadccadbdf62b8c41bf73e71940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba27b2cf6bb2432e2891894757866946ec7d3a07d7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205ad4672e9e9e34d8ea3d8fd635ff3c21e54056140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020bdf47fa0479f1675a699b19ba0ce306fd9f266ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024469f380f7eb8915169340bf8d42148847fa2c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043d609deac06aa06a8f4a9b74e353e16363afbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000376b852204322b30b451d8e2d0d5a80f25bf880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643b50969896b113293aa430afcc21fc5f986000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f17b489e463d05a42587e9dffef54c542b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000650feff031f87b6c1adb13654e7aef5a170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033801f3f50229a9d40a71bafe96a0c5580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004153206dfa8904044975c25aba019bd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bddbf0165a43181323ffcb25e87fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189afed8ced8a355acce147bfd404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ad99134a246560f649114c9f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004836258fa84a1af3ccfebe536c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133b5f65ebb9cbf80ef0178d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e588f59a55bcae2ae4350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001342c0deffaf4bd2c071 0x19bb0cbbf5bdb1297d88ab5324dca53e01458fb76b03c93f3ca1c860055f6bcbc2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334872d1f4fddaaf58f9b4e569e7f4cdae90e1bae6482273805317ca0009486673400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017551db1adc3ef4d53ff24af225160f509f4d520e2c02d918eb98f58b691e76e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001065fff7b6e27e361931765aa96b7007716a3bacf09e7e462a84bc1117862a99c5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe26d6d989adb198ff77766a3a64438ee5c93239a89a663976514e2fd939bccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203b826864b0af6df74296e8a6b3e435e518ce49a78d0f8a7f50f523233a30cc31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031ecce5832cb95aa8c01b7c6abfcb57a5f281f76e8bcabfff25e6cded4cf0bdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002084be27a2e11e2e1f91bc1920fd298e45537d0d777bff33e99c611bee2301e9fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047b0f0a34030f5e0a294e5710b5e25e7fd92f158f5b8ccbbe4c2786132bd297a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013815b49d771173ca38f36f5f2c3e0656ea91aebf7ca65f45d88b4fcd2777552e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003975e17cc17708cf5ff16591541d2fe5a258862c624c0e9a6316deb76fbb52800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007997ad4cfa6ca506553e13a100d92525b58f2d5dd0192c68b6329ea58afc83ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc1c1a9583cdb9196c65e40501e86199b6a1ae2f9216d543dc586ed8423eac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a010af767e11d01120cd3d26176819f14ea3eb1ac054654ad3e1c23023ca680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a5f9bfa8e8a39365e81aa27cc05ca792f6f9d57b48db41cd6752d497b1a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647c061fe736f3a392c02c367f986652e41670138dd1ad1a0dc05bacef56fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002471c232cfad9c9633f45e81d9b9279bfa78884ffdcac84cd172ddc0badec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4b44bdea54c0b16b1508b650337fb33d48660414bad1d47b85e41fdb962000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643f27ce2e21d84556580ab1a38b0c0e409313354843680b4f21932c39c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189215725185561d91f5f791760974ac06203f333ccccf9873ea420f02160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cddf6ecb11acd532fa3b28d6d323544674b1b75c5d5722694430c9a2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002069e538f21dbe36160d5b8bfa3fdd58cee085f4e6ca36d44dadcdbb6d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014171f4fc0e61c87f78463a3e12477fd84e3e05d1664e0a2f46209170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002132ce2f8bf636dc17963dca24fb613a6339c4dd2f4f2a9e78da99db58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001829428451f4635f9f93172b3f58ee9289654eaa4326a7712e0cf2c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9c0ea51ba4079611a859027bcf936a5d35831f5f8869ffca27d888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016940cde95f7000edda66075b8ec46c90c65a5528b76850bede3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c5b7925488677162cb802f12143b34367f08ea207b75520b5f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107acd18b5b18792c0a2503aceeb8e34952b57df3500361ce4fd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000854b1a07e11574ae5e23e5828eb6323756821a930fe17ec62e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009696e06a1a40176bcef2157d0855d7a48e44ef4689c670ffb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000342659da28bd82dc9512590d3f6baffe50a63f4e2e2c8e7fd700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004331bce200dfe6af3045fa663d68382947cd39f08a2305e4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001006e0aacc1a836be1d628e1f2b2746187fca677bf5ed731800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174ee9de451595a84232fe8923cd924eab08d7f165ea9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d9b24fdc0a3189c2b228d094aaf76e5c8a39133c39a220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063aba63e9bf0837e58e7c03e2d58a07bc6136453ae5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7eb70e1ab62eaaa1aa30856364b50c3da421589b840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143f26d37946719d2d44fa880e4d330d7ce6e10c110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a720b6cdbe891dd98c0c88dd1070950d65adc3101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310d9bad0b443568a4c7ffb02a0be4c943f5a038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e73439e05c66a368ddbc7d5a5cad8ac8d5221a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056399abab4a2490a64a877f39db2c5707ac4e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d73e118e0d9714c151464dd9a3b447d10eca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069ed4a06ecd613d5fc96d6b240055a06ddb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba4dadf5e62f738a9b00ae6f928b6788c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005651561fe00e1a359d69584bdec0171d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002829ea3a201bbd275e828a7099d36b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3d8b8b943f0fe8cff3f6afc79eea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010dd65595309d097bd83313260caa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbd6d780392b12f56abb0f45bf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa88005175d19e97c06bfb450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d45279deebeeb7625dd48c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045421683f72f2000bdf01e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001162b0ed4e1ec63e31e5 0xd6f7550a1b40ebb6efe809f330b675591fce179a727e24d77c26b838b57049e9f363dd9f7479f6542e3cfcbc231240d01fb936751 0x1d00329b8f48097b17b9bdd1fda302a87d7dff4b477f091a049ca8a23133a8b797b66630d29e11416c33c6749a8674d4dbb1bfc7c3,
  BSMonomPM.mk 56 0x104ddc3c06a26caeda 0xc5bc06118760d35648b true 0xdc562577871a71c8d614e993908138c7df7fbbea325acf239424cbd002752591d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf3079ce9f08e65ff09be2cf5da89dbf8b0105e489253477650c0cefb509b6b9c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004870360b407b2ef9320006fa51f121550a0710a3fe102a3f143479845f1240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091bda27456920fabc023a1ede9b3aab1c7c0cdf828166c431c0fe234e57af2991c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b698d736f66e4c1bc4c2e2697fc1256becc751901722d3e1b4ff863ef196a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001243afb3980f4cdc4984ac4bc7416a80576ee600920beeca98452ed9a34bc16ab700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047dc7af1d260fa887cd57ab4e4e6032f9ce91ed031caffdf870baf68a2c9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d0a3fc44c4dd565fefb84d81f7ed61ddf61700c1d63cfb3155d49889b1df7b59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa59a594cc255c2aa5767eb1f17ca6897e4d2cef82fe2b0f7c6f0c866d9e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b88eaa63c02ee2f54f6fe939f4afbbf7881d0dfdf0bdd2425d908a90d30a6e1ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0021f9e2617679be32efbc74cbb55bbdb7a6177de0398f5c5b148e2867b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499177a31c06832003923a580ea28c8386f9bb0ddc04bd97de48c9d8aa2568d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f5e5a765abcbafddf178512acd42cde1668832a61054437081ad2e36a8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143792d5b972bb058ecd3eb38b51bd50c1e72eb7ada5254c100a106cf01a5fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040b9b44e696dfd2bcecccb1e3580c97c041031b7f9ebe917a41f537bdc2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd7f0d0dc0a7bfe2c07633d2c9d0bdd3ec73600871137bec1e24a1bf987e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ed4f0bdbb9d340e874704bb79bd1d8fef30a9dd0a38b392fd1732280f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000952740a1830c1faef498bef53f7b6980e56dfb4eff3a511e4e345219b5b1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045c96024bb65e778437e44dc34c0d72398ee170c1c6b5589c068b71412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077922cf1c2e905b868a5240bd73aab9ce4796eebfc61514997fe248ccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b30b37a7336477d1efe5de21f3d24cefd474e82952a07ee1b15f095f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016599ab7e067d0c9226d4c786538fc0f97dc79bae805390a3eaaa48075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157edbfce6de33457514c5eef4fe817eec0a0607d1278144dae0d3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179435a4b1ba10db60c3b6a9151f0e11569b1a13ef576037a02d044a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f67c6d6e0a1933a28fd85584306102f09d8cba4fb93e0d81c5d09e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137d282ba34011cf48d347078592234e72e1fbd42157a1641a595bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002347e8bb62b758c7ca9caddaf95caff1857b074abeee6b5ed55ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cae0cb18f9235453a51069bbdbe16eb2a48b1295857c72f1dcc6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eaf5bcf6bab2630e407986ad829722c9e1698003e9bdf347658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068176c985c8b0d22828277917562b5d6dfdc138124381ef04ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ba410ac0464440d7454b188a47db310bad03bb63cdc45f2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a13469126ad9d0dd3e7ec863d7d03ea12711e37db83ed026c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adeee2a1da7c2194c73f201d5943fcc375e360d0f4aaa95c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d595d07771ddd37b1890edef6b2a4d38dc6414a7d94fc520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468ba3865556c6aeae5ad44616c4df6cbadf858ae6bf46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d744f612f5756dc079c9dcffea7b3235e1ae0cb8f6d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f3a96b29b03c7b7274a2ced163cfae85bd334511770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a194f2bfac4c9dc6bb3a580092b9b3be5d5a2f3a5b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052cbcdcdd1e011a57bb19fc6529a73b332e541bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179135b8efa337ae71e5637b84b3ee727ca2ff8e630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e83f2f06e8e3e5d83d15c556e65eeeb9869d021c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295a1d2bb44adfefa76d2471580b1f70f1cf9de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d80e9be4deb3a74241d2424582e57a3631170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035967af658e1ec2e73b3592d7d6e912e312680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e8037514dc7f47ca354c9a1a1a96df1f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003214eafa8d1161b28599feaba71fcf1335000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002787b4a6a35a4e7e950243ea59a8924cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002067457e70e091de2470b0412740c260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016fe3e4ca5ad6b83affe4ca5a322558000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5088a2f195db8f01b207a2c384c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074e3732293d00a80b8afca45cec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e11381a2fa582dfe8e728dbec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f972286aed51c51fc968c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003563ef50aa8b5af975e8ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113ab873aa62734a1081 0x6f7b968bf8c8d6ba5ff879927d234707196dea76d7a73e46963a9f01f8f83127a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0cc2de59ad2dea072d8fa6d9423c6673b3d2a8c10c5d1122b06a4e7dae48a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290376201ff06825c03899df496d03df4873e68174bfe2653957049c316b2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e338841417899f2f7c4763737df25b49e9bb7b57c2e3b05b49b66c37b1689bced800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000215388c9d71f354994caa47d4be31666d8f8c6ad432638fd6eef17ad005bb18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ecbc9a537054a1116a48bbcbbb3fd8711b70b71f005133371402bcec5df81a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a1a694d079ce1baefa572d952623045a2e6e0d78ddc8425e3684e9d602f4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9e4171ede841eb0135843d16a59c610997303aa215f641b0341edf83a08bbf9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8bf53e6b0e8cc5f62414e00d20834e0cf963c9209c0e2b73532ea462a9c9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a73ce5ae9fea4252fba5828a84f311a6bcbe2090b54e5dba418f8333d84e2b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b599907033da370ca0937d80b5686c4278d3c0ee5f532e88ec1423bc08e0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002849027e2415e10ec3a0e50ecd5019549ae9f11a0aec8126490f03d82c3c50e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006560774606e9031f6612b9fccb7700c3a635e2b9b200313abbc5e69a80998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009577d9ed1056d4367cc53fea8ed39a85fd7a5b47829f087b7663e3c06512140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025903e278b750385f2b015dab96d98a5f17ed3607c36a4de38d1e5ea5953000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194b3f2566da2f213f6d7dcbb512b0384678048f5d46245d94f6dfb3561df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b565f6a65bd554ced8eedbf5c6252bf78058e0848f616250129eddd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003343a77d6cea39e1006fc7a768d1a7ffe6ee9c65da2080aa502a26ac25c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d025f7b35f90649cdaa8d4cfbccd9d62d3df6ba06e2c0fe3039e074380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3e0cb39c02457904d7fd41949d5d340d970d6544bc647dcf9bb119c580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040405f74abc702c783175695122e8ac82c00439f22e4d3f006ccc8dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eb562b765a15f9a6d52fed1842a1519d94a587e6919e7f1d8e39a34800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b7622d8fde20f7b4308d52096c7e5bf1fa67648fefb50c42a445f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000585ebb00d2d759f49f4d13027e6d45082f94e19909f0c9766a21bb98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008985a88f3c54274919762f3195a6a000c706cc07609dfcd01ed688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c7141c09a14085d590795416537386890dfb78bebeb8f6d23c78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087d9f1cea241b75053e23d95ea9d0dd5ad02245274b7e7c03d45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256cb16b467b9caddc762b20fd025e9207f6c88931619272c10c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000681c0d93e08aab551f9b529eae0bc727650bcb03187adeb63280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110c5b374366db094999059cc5bc3d5903e59e0e5145b788f6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dfba8e79b0d0789e149643fa679c161fbded2ec5fdc0a49c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061bed028793775c9f5496e4c7024331ad197e62e6a4857524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9bb887c847bd825f58e59f88f147aa20cb77c0b0db2d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6972fe62c39f0bd0d6b0d65254a5c76c9cec56001455400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d1cba6ca833cba487a9954d8579a187be54cda0de9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7f960754e956002f2145cee253cd355be97095ed9780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2ea5e06872217788ad3139ee3d37e36f10d687a5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8a7d94db4135b81041133a5ef8d781edf18eb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901a59184247512ee1be191116e1e50418a25bae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020625afb4421d837daae640fb06038dbf46738f2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001596629be10e6109dfc3ac9b47030d708321b0980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f43fe112d5228a69efdf06b5fd52d59c6922000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e00e4b8df72ff03e24982a8e69eed52c7c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003611deb13f89ddae331f69848c3c4898ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b01a8456505fa87e3f9285527f0dc5f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5762133183ab8dd5301fcd87f74fe3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002037f2b9f8fc248367884a831bc33a3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162b919f21c5207adf425b635b058e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e21b6292d34ac7b6be6e883d2fc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d5230b6a565b3d3119ce8cc87c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030fb3d49d619f2b37e0067442000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef93d8b14f6291bdb2f1c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ee3c4e6ba06f9c99a74a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b04c22be5bd0dd620f 0xf8dc1073c5fe476d9b108ae89e5a54d5e891950a149ddd0973f57e782756bf0ad95adb1972627fa61673cadca4ecc14ea4f0da49d 0x742aaa69a2879443fa990dc4685009c3c68522d25264f74beb99984173c5b6e495ad96d80ae9cf9570036d079b1ef2f09462be859,
  BSMonomPM.mk 56 0x133bdadf1c1734d6ed 0xa85f4dff0b53ee54c8c true 0xa2a79cf7157a34c35f291f88d1d82fcafce12cdc4e6fdf66f7394048531c3f97d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014645106a98907af0f996713a94e500a2c53339e10dbfb681813644a83f468cfe3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000473d5c43f273521e13e83654eb241202a3e046a7b45eb17caee791f5b92da1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000690395169987a88d9c6684982f46597153acf954b3b1ad8795b6ddd9675a30be9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003261ebc6680d3ea2283b18eb8f73e2d8a8c7113afca523213e44f189de47760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfcb797d70227ccbcc6662d8e011f3ac095125bdfcedf4a041954eb476377318c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a46f4b229cab0b163604c2e160945264963083ccd7044c5f0e270827984a248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d311d0d6e5f04b7f6a1833b09bfb855a31cf07a27924a707a4832cf7940e9471080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5189f29b1b6616ab5605b54763ac5d0450d6917535f8b5c495c3db023b9e920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7c3429cf4f4ec92e958a593b5944fb4f066ade7407be1c048ba930d5bbcaf7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbd3d1c24d909cffad63139c2c692f1a07622f745081e2dc5bed6004bbeabe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003205cbbffc2bf8e96393a32c3d6cb445d6d6065d277b3315036a8c76881403bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069cc82421f0594aa807f24679fc71ef04fc42640bd677519d9867430b6e4d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d84e665af61d10ef857ea5266e46b6527eb942ab330a4492f140dcddac7da4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ccf6bf1a3a8cec2509670a8bbf1ba49136af7c808e13499c66930b6df0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f243f18ebe8c25479c6d91bda451527f2a7605c655598d36aa25dabd0ef100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900c0b81535fcf0bc67571f741a52779131589c848342d5355f42d538950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060310cb299ac7cd2b562be9413751c72b0c7cabb02a9f19eb127ea98e61900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a67a7a830d54895925d67c9a1fc3e08ecd85104c733b13e10d8dd39bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a69fd8b8b0ab7a855e8bddd53bc5f2adc66cdfce50642a8b27bb48f340e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003688f64b496e09756c4a9e4b25d3c3466a73402f41a2184514af7012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd8c498dea495133ee11e711f70227a9fc0aea283daa45cd245fa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000581b6e665ce0deda1367abcdea5e2f50566a1772982e91aa131d6620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4c099ecda3887fa9dc36d82b2d59c310eef059c98b6c115b739c29c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d94afbea244ed3161de714059144d978fa55a3263c2e01be19b8360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8e2dfb71fbe597067ba203df84ba34c98f9cab8aa96854b0902fd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069d7af8fda06d34c757e5d6ee73df3e723014e6181ab5574082ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000758cfa25b737fbb0e34a2e8d77c560630f499ab0248301f6c7cb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fce46dfa125fc01568ca02c168a9465d5b8d0bf7e1f039596c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aec9a60af889366aeb12c741382676d5f447620bb0336db1d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0fa54abf11d130fad0857a957efb9b2a96ca5c37930cefd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017482ff54440d35a962b847eaae753c7d90a780da59fd005d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ac892351cd921ad3e9160acce6daf61a5245dd9b1ed44400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073bd57dd9288e8779b54db67c3bd59a64c86fc7e621464400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c235984a05c2259f23250617c6e2d2e9ce4633d99310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c280dacdf5f426e880b6e23ae68630fb66bfaf753ac4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223f1097fba68b8221fc1de65f1bb0ebf15cd1d10714000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055513abb98b984d74b9a8cc3c4626e659450aa0bf7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072ffd9f199961005410ca7191b8c4c52a30995c28c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7df3a239cad7e94c3760c359c9d76ad9ab53ad4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012077b3a4da8effde57604318f3ed4f993d72e5f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001670fd9b5d6315c20dac932df7b0022af066a8e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f2a6aa5a4ac9400e8a38099945b743c71cfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8be9ba6e69729cd4c8a8d61e356893759d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6782bb93774f82bbbdc9fd633a2f1c74780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec4b4cd87d117dd9b0799124e9421605d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b465bfd36f3acf4b32f1a3cfaf6196c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ca3d6784d8cd41c3e35eac588f7b62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014046a33f82e8bc4fadb1eee6652d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c8050d3ae715755782e2da13ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062df5696289f462cce9e5cbeb2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024604ee61f90e5d11acff8e28800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d96574badb6f11602306fc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf239995c7dc8b6f42520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0b7b7e661b1f448089 0x51d2ec9ea160e4fa156e5dd05ce45b8bb615bca0c15c7ccf804eb5d6afd7a6690e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088674cbe61327d4cd387c1fb5509e400032c43df9e6584042e0626420936cfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b227f46733576ba0082fe31a7604f676c15a2b04d92b0bfefd5622889e9ed9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126e73e8b0550228a873c26a460795d6c213b92d173fe4d3cf6f1c63f155879600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2a8c54229f66d996f93d681010550cca9a781c9e39067ec9657f7f9d510b88e9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006647b8e3f7dcafb567132cf832747b40864752233476971a8d218a8b6c58500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e11e95649e338ae694de4528dac6dc575973f23fe97ff34a47722c673cf09f8ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da02d0925a1b3651a79b221652f330d499122222e5da00600e031977aae8358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adeccd4c86a403a09568fe5473166122f148756e99300ed3a622d67a4642a848c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee6f8d08d58353306f25bfcc728db6b4d36f316b28d1d8548dfa1168f3f5eec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053ee1ca937579dc9e8e4b481b76aedc5c42ea36d1e1c6325251ee10792d027aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009af75568b21b1460fe2df50e27110a5dc416bf9ac3398cbdaf5142f655236e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2ade6548ab3dafad43a135e8e586ad7ed63f7865a51dd52694f3ee31285c6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000415ffbde7dad53aa17929469d5d562f2512e1ab01ff89a51ff988cc1689c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063158ea0f7b395554d28171b4fb6cd9967a86d891d7aa62e03e2001ad4fb68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f995398aad1689ea7303b849065416885b0338d1d410c6b83a8c39fe54d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107782e754d091c89721537ab405c1916894792a3cf39bd9338dfe88585fb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2322b50add6a3de4be068e8ab6c1327c716549d4a751ac8448edf61fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020be465d778913f534b0dd342e0d8e176baccf4e3288e9e06eaf87ac573600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009afb90d3318729b1df5425f1b641bf51be4193562fab3decea51301fa2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000319b82764c3e2b5b8b9dc474cc5ece5ed2f22d05c44fbf8e01a3282d998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eb0464d56831c0a61e954d19d8bd1301aaafbfafab442a7dca0a488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a0dec9c475b312a70d9caa73ce07245b993e4caa25896f9ec18878a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195d789cb0b3f631913d00e768756e6f919d07f4fcdfb37770622dc180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fdd9a2ade0bf6ff4b83e8a1902f5d15414b968ba84b6b8074e179400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc6f01f0d69a96637de490cbc8a35c722552f64de02078d46438d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f86f770f465c9e232ab77a5dc06d71ebe733c19b3174f22fc73a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b1cbf238b16310051deea5e4378009a0ef6760bf6aea3e379b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156ee9eba6092352bf76cf1617fccb53b397687d6104d6af080d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcc9a9d76d1a59fb9fb60ff8407664f339242a477ec44beaa480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098a4c9ad9dac8dc9c3a84eee2a81ef92fb5cac4765032fd11c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083c9871801ea94d26d2152198ae303f495d156362217ea17300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003581647ea049a3f76ed32cd014469238f0f4f05ca0f67bf5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358dceb83536cf1eb6f786037e9517c2f0251e233b5a68e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb83520073a38494dc1d021d45129d47055d66fa201eb6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010da09343f487254717583f38a145ffbccb7a6f788c0c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329778381d27069472b034613158868af3abec22b37080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100c72a85136a6af95d62116922f40146c7762e2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086eab690394380f6e726ab8c73bef6d14bef7f6678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd295fb5f358432344689e256a82af72ead4d7472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115194b10cd1e95829ff54eac61d9176cf7eff490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019679403f4c0a492efe0b51842d0a1da381d6e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b228e416a9d6fa7718a3cb0ecf8671f41988600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002726f2850b7aec1d80fcc0afa010505e77b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe81bda08f28e967d2f2684266482873d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299a3627592583aead537f72a0e0d53815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b30e61baea551252d6c9a2862d4c4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cde1535eb9a0ee05beb617ec891637e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9a3ff3e39075faacc33c253e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0f446d93c0fa0b109b928cdd3a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000537e76ed465d91562ce4684beb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a6d06d023cf10746ed62f14400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c207dad90710cd09da4103f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b746988fa83936a92d62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea01a1016ff080fa9fe 0xb7760c9fb1ecab8d3c28b82d163c8c1882f5619abe96606248fe3f0a02a949884d116ab9792fd941345d0672e78b9acdc125bee89 0x5538e303ecac3e36733eb58fad34fdad052cee4ba084eb7411a5b9841257528a3a93cdbdaae1a4eba34f446a367253a54919fef90,
  BSMonomPM.mk 56 0x401beb0241e225ae29 0x9392675abaf4fc24f98 true 0x21d7866d9a1d5f55f31d37718c9e9183400340972384aee8496c53015bc2860122800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000442b9ab57c7a10589933922d531970dd8f0fc4be1b33e833b3b40f207d2948e8dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c67ed8492e46b2431ca1562a65aa93229810bf4c47953a4132a34b91e1d4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001609ca0c8a22f6e9b88757557c2d3914f548e37b501dee7782c5f6505f9525d26a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d18e9edc7dbf677af012c42c389b3c687d596651f3bb645a1cb160dfebfd9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcf08c86cbc2b8847fc463a782b8274b9c97d067c055273f23c68d1d4c30c889280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298b209ae784498b2edb7d2d6abaaf9678a89532799ca91ab526d97e06973a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb6a068701baa4725dbc9e5923597a8ab3d82f5f34904fc004a84d6265468ad878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054bf38e3fec7bb8c3fae07de00775898b8f22707998209c27e67bd44fc63d9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b248507cd854d2595b9110b5ee62492a2f6b72fe3c4d8008da5e5f56e7c9796dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058a7d20bc4460e710cdc8a5dd5d59dac16aeb74a2e1078fac8c292c192ce170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab4d15692941fc488c5d86e0f348ad9b1aa8ca72648c69070bbcd27003cf9e240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003713e7a2ab406cddc46f07ef8b9bb3ab37af4644e23a4d14bde3eb81d5521c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8d0f258c20babbe302254a1ea920978e4590a1accb22c856320a29b80158e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163197241d47c0e97b13bd8515c9e35c61a14fdc7c9938e23b33df34dfb980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009144b73c6026f0295f6daad95ed8c9eda075fd34128fcff37fd347e7288b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000625c9230c1277b31470c850b23da05cef4e86152d16dfbe696998b135c5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f2396aad3922f16c63829dac6d6a250def1714dc58f9565640989f3f0cf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001380a17df7b5578e429882800c937a826986c22cd76fe1f19f7bea530be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002482f3e996a196921462c5928c37aedd5d63486805e9f0a121ca8c41361800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d970652918adb66052da8cfb51dbcb8a84228a207003bfadc464a68c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dd1500e912c3961eaf3a0fa7018f75cb4ef29aaf1e707d6e3716c7da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503434d549ec197856dab9bc8d496cd46939d03e44d52d0d133612880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ca60023e40479712755f0c9b90161e63b271ef14300b3afcd7ce6ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bcea102b6e36f264d5842da7ef9018de7cd66466e711e7b7004f6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029539706e586b95d3cc3bcd32216fc19160d9f113b1d3f6e03599cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fe1e3b9cf3b3a4269617f1d990127e3b7b8a30a3293dfe686ea6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a71b73cf6a35d20d98459f2be2b0603d8388ec9462f33536a2ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a3abbe9c9e31c2012756d67aeed99f6787a537fd592339265f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d54375defa7ff6e231b2759347beed55f68de5676624f4288e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b58f9c26f087d6700beb7ab1a19831e9a1127477812667d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054901c8966fe067bbe4d4c493822faa7eb260afa46623fe60a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc254aceaa80b2530b2e2cffc2f8261c6af27a0265dee07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a435725f07c1e387abffef1e0282ba8edfbef9d136171fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a89a43b634c51c21b8d5b40c39e155a3c4169be9747ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000656f1444d3d19d82102974b2119a7563d382037e4cf70c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003138a7fb5ab91c719088fe6356242f40a5036dd5760980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d020f3ce9d32f5f031852ae499fc4986a10c09851b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7ad82771935d56ba633cd1c41479ef3f22be9be4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3846101b836b015a73d7f96736e6f5799ccebe150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc4b7d44dcdb90f7c7c8d34548b7dd78f96cc83c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000462d28cbd5b89dc8e3c41d9d99bf54a803faff280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ebea84953a953f776c87ee0d7ca1660fbca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000542a89b83a747bff5792cb711008415d0f7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e4302a39d51d78755ed011d49f558d4b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004696f367c0714652ffde6db3fc2e6da98d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7055ff78250c243a3585dd52a739dec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027d5ba5059f2a8afbbdb981b70aa135200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002130d809dc1abd24800c9e947ab0090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d4892a3765679cc2c99f5ad50100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000925178341610e51716d0cc635900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac4ec40e400f2971550071088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ffb4516ad75661cda9cffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f5184c9376c330f275aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db57b6146bb72193c2d 0x110f4e89e54c162e431b95cc5e52b6b1b7f1bc97d910c46e2596871dc4bc10cb3ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3e5c115d4ce31d783fd51dc52f67c377cc6fb0cd02291f39a6350b5a8315ea98c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee0d381843d639392ba5973490ccca25af418a6c0c52fa62d3b5345836f15a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022369e97d4c7790e8195dc6f6cdf1fdfd35bf95d346a9e9fa7d16c18d0b6721270c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ea0f9592420ca382d5ab47fd74f4b6f06402229de6e59aef7ccf50fc3c79b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f92f712a833841550a49635eb35fb8c37e52aec7c1f72562dac009879abd91a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004157dcb148d035821a8cc8b8c8f03ab41363d4f4257264811dde50a2921443a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024efaa44412021397ea2aae96b40b05ab642eff0fb3bf574e04052552aef108bda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d301d3d2fa68a79d385de0e36e4de3ec4de6982b818cc60c6fb318feaa1a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ea770ffcbfaa638e19db8218d81b8b23210d0383367cc34727c73bbaeb4cb1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a1a72214cb6753a2169f21e9646dba4b38582c86bf6938dad5551aefb56fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d4988a73230a8d67b52964b132621b11f7a08bb45a9ce573cf78fdd3cb76f1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c0fff6bf71bd15991c325422ebed1047352cd6e09dfea879745b71cdb8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015626e063e02ff72bb7b4245595d215de532f7752e47f193b606cac8c54c4a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c34c37bc4f7962a9ee24af9f00835af61f75edc32f4c041a8723a2fb616500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039329b58d13f83ac563411b1dddc7f10c1336cde4b0f347289823bacb34698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d93316917336ca15e7d2ea518ac2956303f34e22da359e98b4cf7f11be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000726f4a0a937f39c3d0f77568f137c56213c67c04b2bfe9f907965cebd05a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bbad49c51d20c1588fed0cd326180e1d015b1b058f6b702d09ce2a2b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7c59807b4aa38ab1976c0e4bf530635516be828a4ebf8d5b6ead9f04800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa5b6f468b008a5aa49c63099d48aed652b03e1bf9860c2132106fae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd8ca710b410e92c833c3537c72a2d44ad7ab07ba627d8aa93d3096d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018062060fb38b50e2a799bf2e089fe29a57f9f8d6ad82234377a3452800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bce32f400b4d28a85d9304958a391ad78cb900ef9c891e784968499800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c58445778c4e757d027d96f5c5fb9fe827ffc467e311bbdbbe4ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000883dc2a13646b42f8614040086211902f663639fefa78524d2465c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019ea9062ae6b269e6415e9f03390ead9352290eca0bc5a2ece03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d5f346ef4c4852255bc64a41c428e855a4ebefa05e20a877da7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001272c666175213aec4dbad09194e3788d91e8896f8ced0f84bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229a15ce77c435f412b09455435578fa275c50293a911b904b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c54cfc83f47b025a9f7f7bf88ccf17ecb116ce754160baa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26d7ed82ebc00d3453cc83ccad00c217364a2877a1105d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046a6ae3f0fe5174f732cb5d1aab0f1c4dbb339f911744ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354c72174c0888b68856490d07f3a5b23c0e8c0194a6a520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178d109e2b53313fd5c1dd5bddb89cbc2017b1d9786f5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4bf07ba7191e7d7a631d3a0710e7473e75010b8f9d780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006613e279bdf97098f0dc0e645f5ff9b78246658400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d38164387c8db385c0527bf8ca22ca59a3d64a61b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012680684f49fe5e9bcdf02eef9be8f7a43db6600de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000389945a9ea07c90cebccff2d7d33e8c9562a254840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000297aa37311fb0389165423c33b0644c76c254b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503366348fdd795024e9d1c000f9c1966c05be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000426bb6b2c8aa5ac37f8470410b9b86639df640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c779b3c713ba64ab52e7bb60b7d11f1df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004803d8f6f0afee8f458c7571e5288d2a290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037e2746054c42488fe05a073ee6143090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000313dd745f43682cd7f369634913212fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001956f0381f5d71ce0d26906637efe78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001314632c8a1a1cf348e1d9c5506bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cce50c818e95d19d8aee50868400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c29a1b0ea28ebaeeb4ecb48800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3cb80f43ec4b27c4057f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384963c7a6c4b68f75c0de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbe010914798ff38e67 0x263076233c6391635dd82edda65a46a98b7d4cdf89149a1c45325fc8c674e766b1bcb737c5ebab9232d79e4b1ca8e5e74950ba5a27 0x11c55ad097b8d4bd2219cdf8935dbe5c96b431a87649bc2f480a7ebad140d766a6d9b562ddace75c28c308ba2e1f06521040100b05
]

private theorem bx_LHA_4_hne :
    (bsSlice 16 4 raw_sep_bH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LHA_4_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 16 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_4_r0) = true := by decide +kernel

private theorem bx_LHA_4_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_4_r1) = true := by decide +kernel

private theorem bx_LHA_4_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_4_r2) = true := by decide +kernel

private theorem bx_LHA_4_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_4_r3) = true := by decide +kernel

private theorem bx_LHA_4_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 16 4 raw_sep_bH_cH_2a_uvs) bx_LHA_4_pms = true := by decide +kernel

private theorem bx_LHA_4_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 4676076414982688 = true := by decide +kernel

private theorem bx_LHA_4_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 575227437652178 = true := by decide +kernel

private theorem bx_LHA_4_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 241885454624 = true := by decide +kernel

private theorem bx_LHA_4_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 9302127175 = true := by decide +kernel

private theorem bx_LHA_4_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 1335786546 = true := by decide +kernel

private theorem bx_LHA_4_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 112340750 = true := by decide +kernel

private theorem bx_LHA_4_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 14369157 = true := by decide +kernel

private theorem bx_LHA_4_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 476809 = true := by decide +kernel

private theorem bx_LHA_4_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 993 = true := by decide +kernel

private theorem bx_LHA_4_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4.1 304 = true := by decide +kernel

private theorem bx_LHA_4_hj :
    bsCheckConv80JoinFast bx_LHA_4_pms ((bx_LHA_4_r0 ++ bx_LHA_4_r1) ++ (bx_LHA_4_r2 ++ bx_LHA_4_r3)) st_LHA_bxc4 (4676076414982688 + 575227437652178) (241885454624 + 9302127175) (1335786546 + 112340750) (14369157 + 476809) (993 + 304) = true := by decide +kernel

theorem cert_LHA_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc4 = true :=
  cert_fStageBCxChunk_v10 false 16 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs lit_pURev_bpL_cH_2a
    bx_LHA_4_r0 bx_LHA_4_r1 bx_LHA_4_r2 bx_LHA_4_r3 bx_LHA_4_pms st_LHA_bxc4 4676076414982688 575227437652178 241885454624 9302127175 1335786546 112340750 14369157 476809 993 304
    eq_pURev_bpL_cH_2a bx_LHA_4_hne bx_LHA_4_hp0 bx_LHA_4_hp1 bx_LHA_4_hp2 bx_LHA_4_hp3 bx_LHA_4_hpm bx_LHA_4_hs0 bx_LHA_4_hs1 bx_LHA_4_hs2 bx_LHA_4_hs3 bx_LHA_4_hs4 bx_LHA_4_hs5 bx_LHA_4_hs6 bx_LHA_4_hs7 bx_LHA_4_hs8 bx_LHA_4_hs9 bx_LHA_4_hj

end TruthMines.UnconditionalPrimeGaps
