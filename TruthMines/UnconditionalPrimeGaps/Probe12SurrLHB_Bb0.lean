import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 84287563412, Int.negSucc 146708166353, Int.ofNat 90503382920, Int.negSucc 23307464547, Int.negSucc 29304477875, Int.ofNat 51496839330, Int.negSucc 43030813272, Int.ofNat 16644281304,
    Int.ofNat 10453132020, Int.negSucc 25545945736, Int.ofNat 25124962695, Int.negSucc 13891686602, Int.ofNat 17466521, Int.ofNat 9857784772, Int.negSucc 13229066530, Int.ofNat 11371379840,
    Int.negSucc 7248641419, Int.ofNat 3425614980, Int.negSucc 1071549078, Int.ofNat 113485906, Int.ofNat 63648810, Int.negSucc 9331756, Int.negSucc 23548678, Int.ofNat 8683199,
    Int.ofNat 9517497, Int.negSucc 9238177, Int.negSucc 248436, Int.ofNat 4962576, Int.negSucc 2511173, Int.negSucc 1303710, Int.ofNat 2039307, Int.negSucc 289924,
    Int.negSucc 1134070, Int.ofNat 893607, Int.ofNat 198541, Int.negSucc 781642, Int.ofNat 478674, Int.ofNat 161161, Int.negSucc 446749, Int.ofNat 250628,
    Int.ofNat 66101, Int.negSucc 206146, Int.ofNat 94272, Int.ofNat 49066, Int.negSucc 58705, Int.negSucc 1267, Int.ofNat 54088, Int.negSucc 12945,
    Int.negSucc 63009, Int.ofNat 59714, Int.ofNat 5266, Int.negSucc 79356, Int.ofNat 69977, Int.ofNat 22863, Int.negSucc 86159, Int.ofNat 64375,
    Int.ofNat 46592, Int.negSucc 108326, Int.negSucc 6185, Int.ofNat 80047, Int.negSucc 3944, Int.negSucc 3452, Int.ofNat 9817, Int.negSucc 48751,
    Int.negSucc 22569, Int.ofNat 29416, Int.ofNat 8785, Int.ofNat 6848, Int.ofNat 12208, Int.negSucc 9127, Int.negSucc 3218, Int.negSucc 1218,
    Int.negSucc 3510, Int.ofNat 1520, Int.negSucc 704, Int.ofNat 635, Int.negSucc 7, Int.ofNat 112, Int.ofNat 15, Int.ofNat 11
],
  [
    Int.ofNat 56978529924, Int.negSucc 102473912058, Int.ofNat 72753353039, Int.negSucc 36563237049, Int.ofNat 6854511670, Int.ofNat 8218173000, Int.negSucc 8228496745, Int.negSucc 810393516,
    Int.ofNat 10653326120, Int.negSucc 15241303078, Int.ofNat 12991451909, Int.negSucc 6257947497, Int.negSucc 1032679307, Int.ofNat 5826293025, Int.negSucc 7156331186, Int.ofNat 5884482065,
    Int.negSucc 3609436752, Int.ofNat 1626325342, Int.negSucc 468757604, Int.ofNat 36086248, Int.ofNat 21300168, Int.ofNat 11430506, Int.negSucc 18293911, Int.ofNat 669685,
    Int.ofNat 11570076, Int.negSucc 8340381, Int.negSucc 1053831, Int.ofNat 5841703, Int.negSucc 4121508, Int.ofNat 188003, Int.ofNat 1956163, Int.negSucc 1690350,
    Int.ofNat 560182, Int.ofNat 158579, Int.negSucc 237635, Int.ofNat 156772, Int.negSucc 186662, Int.ofNat 287201, Int.negSucc 254353, Int.ofNat 11928,
    Int.ofNat 258205, Int.negSucc 390290, Int.ofNat 226579, Int.ofNat 87695, Int.negSucc 315349, Int.ofNat 315298, Int.negSucc 39959, Int.negSucc 217290,
    Int.ofNat 263020, Int.negSucc 100670, Int.negSucc 150276, Int.ofNat 191009, Int.negSucc 44292, Int.negSucc 73811, Int.ofNat 93622, Int.negSucc 13973,
    Int.negSucc 12112, Int.negSucc 7742, Int.negSucc 86086, Int.ofNat 48883, Int.ofNat 125654, Int.negSucc 17768, Int.negSucc 66236, Int.negSucc 31760,
    Int.negSucc 35744, Int.ofNat 10938, Int.ofNat 49394, Int.ofNat 16320, Int.ofNat 3159, Int.ofNat 139, Int.negSucc 13478, Int.negSucc 4325,
    Int.negSucc 1794, Int.negSucc 1645, Int.ofNat 1578, Int.negSucc 249, Int.ofNat 636, Int.negSucc 16, Int.ofNat 108, Int.negSucc 0
],
  [
    Int.negSucc 139451088071, Int.ofNat 237786057844, Int.negSucc 132457246911, Int.ofNat 7603932166, Int.ofNat 88065572302, Int.negSucc 124837420757, Int.ofNat 103068289042, Int.negSucc 47849096022,
    Int.negSucc 7567541882, Int.ofNat 38995970764, Int.negSucc 40143714393, Int.ofNat 20401868750, Int.ofNat 4438714507, Int.negSucc 21763518387, Int.ofNat 26963136276, Int.negSucc 22583248179,
    Int.ofNat 14253876464, Int.negSucc 6742546774, Int.ofNat 2146114535, Int.negSucc 249121044, Int.negSucc 136872972, Int.ofNat 51130826, Int.ofNat 22699777, Int.negSucc 16611155,
    Int.negSucc 4354501, Int.ofNat 5325785, Int.ofNat 2864965, Int.negSucc 4287792, Int.negSucc 855339, Int.ofNat 3997316, Int.negSucc 1896670, Int.negSucc 1703563,
    Int.ofNat 2550617, Int.negSucc 523362, Int.negSucc 1428393, Int.ofNat 1433153, Int.ofNat 2242, Int.negSucc 1084386, Int.ofNat 848040, Int.ofNat 87020,
    Int.negSucc 713751, Int.ofNat 523786, Int.ofNat 69433, Int.negSucc 390480, Int.ofNat 239833, Int.ofNat 78133, Int.negSucc 162633, Int.ofNat 23724,
    Int.ofNat 122950, Int.negSucc 54194, Int.negSucc 155483, Int.ofNat 131494, Int.ofNat 64447, Int.negSucc 161278, Int.ofNat 102693, Int.ofNat 83199,
    Int.negSucc 153107, Int.ofNat 24249, Int.ofNat 38497, Int.negSucc 80672, Int.ofNat 114067, Int.ofNat 94897, Int.negSucc 138855, Int.negSucc 62372,
    Int.ofNat 36015, Int.negSucc 20954, Int.ofNat 30671, Int.ofNat 50942, Int.negSucc 16961, Int.negSucc 510, Int.negSucc 3406, Int.negSucc 13531,
    Int.ofNat 2996, Int.negSucc 2727, Int.ofNat 1102, Int.ofNat 490, Int.ofNat 114, Int.ofNat 249, Int.negSucc 5, Int.ofNat 40
],
  [
    Int.negSucc 156118451057, Int.ofNat 285861886605, Int.negSucc 215552712603, Int.ofNat 123915758556, Int.negSucc 37793404535, Int.negSucc 22229933662, Int.ofNat 48372950326, Int.negSucc 45830218595,
    Int.ofNat 27586904519, Int.negSucc 7294483612, Int.negSucc 6147408161, Int.ofNat 10338662312, Int.negSucc 7774057031, Int.ofNat 2724585685, Int.ofNat 1417158619, Int.negSucc 3265651070,
    Int.ofNat 3135012762, Int.negSucc 2066785962, Int.ofNat 976004114, Int.negSucc 287987359, Int.ofNat 7628396, Int.ofNat 39455734, Int.negSucc 13804579, Int.negSucc 6981742,
    Int.ofNat 9570189, Int.negSucc 4112327, Int.negSucc 738821, Int.ofNat 2631262, Int.negSucc 2412251, Int.ofNat 1161387, Int.ofNat 208273, Int.negSucc 988101,
    Int.ofNat 942136, Int.negSucc 347928, Int.negSucc 147793, Int.ofNat 275099, Int.negSucc 115080, Int.negSucc 10786, Int.negSucc 45937, Int.ofNat 131230,
    Int.negSucc 114331, Int.negSucc 62374, Int.ofNat 195385, Int.negSucc 157915, Int.negSucc 14648, Int.ofNat 175320, Int.negSucc 125462, Int.negSucc 21201,
    Int.ofNat 124071, Int.negSucc 92213, Int.negSucc 66973, Int.ofNat 95695, Int.negSucc 569, Int.negSucc 51712, Int.ofNat 43675, Int.ofNat 25565,
    Int.negSucc 25824, Int.negSucc 31466, Int.negSucc 43594, Int.ofNat 34290, Int.ofNat 105695, Int.ofNat 8978, Int.negSucc 78335, Int.negSucc 46245,
    Int.negSucc 14766, Int.ofNat 9024, Int.ofNat 40590, Int.ofNat 24824, Int.negSucc 381, Int.negSucc 3173, Int.negSucc 9365, Int.negSucc 6593,
    Int.negSucc 1171, Int.negSucc 962, Int.ofNat 790, Int.ofNat 347, Int.ofNat 287, Int.ofNat 136, Int.ofNat 42, Int.ofNat 20
],
  [
    Int.ofNat 20616560868, Int.negSucc 16039096259, Int.negSucc 46207215188, Int.ofNat 112944669748, Int.negSucc 150233409887, Int.ofNat 140439708199, Int.negSucc 89845359107, Int.ofNat 22891974575,
    Int.ofNat 32225410308, Int.negSucc 57603819025, Int.ofNat 51900455344, Int.negSucc 27057414921, Int.negSucc 667831433, Int.ofNat 19299251093, Int.negSucc 25058781579, Int.ofNat 21042233171,
    Int.negSucc 13087760433, Int.ofNat 5966154194, Int.negSucc 1715392562, Int.ofNat 73459824, Int.ofNat 163279737, Int.negSucc 20689561, Int.negSucc 50456947, Int.ofNat 20561369,
    Int.ofNat 16957461, Int.negSucc 18047947, Int.ofNat 210643, Int.ofNat 9252905, Int.negSucc 4947409, Int.negSucc 2491844, Int.ofNat 4356540, Int.negSucc 1239807,
    Int.negSucc 1758730, Int.ofNat 1875198, Int.negSucc 210048, Int.negSucc 896315, Int.ofNat 645385, Int.ofNat 184763, Int.negSucc 514622, Int.ofNat 146006,
    Int.ofNat 303781, Int.negSucc 380017, Int.ofNat 28199, Int.ofNat 294661, Int.negSucc 256568, Int.ofNat 14654, Int.ofNat 210609, Int.negSucc 176737,
    Int.negSucc 31426, Int.ofNat 141272, Int.negSucc 100363, Int.negSucc 57918, Int.ofNat 134082, Int.negSucc 28743, Int.negSucc 97196, Int.ofNat 120969,
    Int.ofNat 35976, Int.negSucc 172162, Int.negSucc 1871, Int.ofNat 131967, Int.ofNat 12442, Int.negSucc 7331, Int.negSucc 6181, Int.negSucc 86004,
    Int.negSucc 33177, Int.ofNat 51510, Int.ofNat 21799, Int.ofNat 14862, Int.ofNat 17764, Int.negSucc 16030, Int.negSucc 6837, Int.negSucc 3051,
    Int.negSucc 5525, Int.ofNat 2348, Int.negSucc 922, Int.ofNat 1070, Int.ofNat 35, Int.ofNat 195, Int.ofNat 28, Int.ofNat 19
],
  [
    Int.ofNat 169684879186, Int.negSucc 295807366290, Int.ofNat 183149556208, Int.negSucc 46464053878, Int.negSucc 64098424117, Int.ofNat 116050679036, Int.negSucc 106313853538, Int.ofNat 57274150267,
    Int.negSucc 1496570986, Int.negSucc 35167989473, Int.ofNat 43267599322, Int.negSucc 29071551899, Int.ofNat 6595876120, Int.ofNat 11549406492, Int.negSucc 19498609095, Int.ofNat 18236263851,
    Int.negSucc 12311691980, Int.ofNat 6160982245, Int.negSucc 2100508487, Int.ofNat 311713632, Int.ofNat 94466027, Int.negSucc 30839208, Int.negSucc 33643979, Int.ofNat 18110476,
    Int.ofNat 12922490, Int.negSucc 16719867, Int.ofNat 2115785, Int.ofNat 7991286, Int.negSucc 6344782, Int.ofNat 200846, Int.ofNat 2741996, Int.negSucc 1624209,
    Int.negSucc 199622, Int.ofNat 513250, Int.ofNat 241808, Int.negSucc 614778, Int.ofNat 144864, Int.ofNat 558625, Int.negSucc 730833, Int.ofNat 268394,
    Int.ofNat 314042, Int.negSucc 576667, Int.ofNat 341707, Int.ofNat 75400, Int.negSucc 321430, Int.ofNat 313335, Int.negSucc 55947, Int.negSucc 163185,
    Int.ofNat 194286, Int.negSucc 101087, Int.negSucc 69049, Int.ofNat 119780, Int.negSucc 44341, Int.negSucc 11692, Int.ofNat 28424, Int.negSucc 6156,
    Int.ofNat 41406, Int.negSucc 73545, Int.negSucc 84785, Int.ofNat 122343, Int.ofNat 87900, Int.negSucc 56817, Int.negSucc 32504, Int.negSucc 37440,
    Int.negSucc 47893, Int.ofNat 36237, Int.ofNat 45834, Int.ofNat 4414, Int.ofNat 10863, Int.negSucc 5661, Int.negSucc 13984, Int.negSucc 1049,
    Int.negSucc 3841, Int.ofNat 77, Int.ofNat 956, Int.negSucc 36, Int.ofNat 558, Int.negSucc 31, Int.ofNat 105, Int.negSucc 7
],
  [
    Int.ofNat 133373483399, Int.negSucc 265000596017, Int.ofNat 255542188600, Int.negSucc 229244589319, Int.ofNat 180118655507, Int.negSucc 112072375991, Int.ofNat 39474545681, Int.ofNat 19088197222,
    Int.negSucc 49911523130, Int.ofNat 50510232878, Int.negSucc 29690028059, Int.ofNat 1981859227, Int.ofNat 19727793645, Int.negSucc 29165306769, Int.ofNat 27235900070, Int.negSucc 19083773609,
    Int.ofNat 10201672267, Int.negSucc 3872988515, Int.ofNat 735106001, Int.ofNat 187553171, Int.negSucc 169488250, Int.ofNat 15575114, Int.ofNat 27624552, Int.negSucc 4270467,
    Int.negSucc 9687149, Int.ofNat 844971, Int.ofNat 8396130, Int.negSucc 5269280, Int.negSucc 3376327, Int.ofNat 6623019, Int.negSucc 2811068, Int.negSucc 2181664,
    Int.ofNat 3408481, Int.negSucc 1143185, Int.negSucc 1145502, Int.ofNat 1375351, Int.negSucc 95120, Int.negSucc 873383, Int.ofNat 587762, Int.ofNat 286126,
    Int.negSucc 742731, Int.ofNat 359070, Int.ofNat 322811, Int.negSucc 554034, Int.ofNat 202131, Int.ofNat 283875, Int.negSucc 359658, Int.ofNat 49430,
    Int.ofNat 262099, Int.negSucc 228230, Int.negSucc 103833, Int.ofNat 237877, Int.negSucc 65121, Int.negSucc 131558, Int.ofNat 172682, Int.ofNat 2983,
    Int.negSucc 142428, Int.ofNat 59741, Int.ofNat 1254, Int.negSucc 51113, Int.ofNat 137461, Int.ofNat 41871, Int.negSucc 144238, Int.negSucc 34161,
    Int.ofNat 28487, Int.negSucc 16599, Int.ofNat 42992, Int.ofNat 38680, Int.negSucc 20756, Int.ofNat 3525, Int.negSucc 8180, Int.negSucc 10791,
    Int.ofNat 4017, Int.negSucc 3834, Int.ofNat 2468, Int.negSucc 387, Int.ofNat 530, Int.ofNat 27, Int.ofNat 60, Int.ofNat 9
],
  [
    Int.negSucc 58118464154, Int.ofNat 76249537304, Int.ofNat 24544892320, Int.negSucc 138807870925, Int.ofNat 215586321958, Int.negSucc 225211250544, Int.ofNat 171117287295, Int.negSucc 83664596750,
    Int.ofNat 1593866288, Int.ofNat 47260123923, Int.negSucc 55926913170, Int.ofNat 35865091243, Int.negSucc 6397910673, Int.negSucc 16431826124, Int.ofNat 25798022280, Int.negSucc 23532594838,
    Int.ofNat 15655759963, Int.negSucc 7752024821, Int.ofNat 2611586805, Int.negSucc 358614110, Int.negSucc 159211206, Int.ofNat 80527801, Int.ofNat 15118756, Int.negSucc 19125100,
    Int.negSucc 2962684, Int.ofNat 5841012, Int.ofNat 3107175, Int.negSucc 5396926, Int.negSucc 786320, Int.ofNat 5736340, Int.negSucc 4010529, Int.negSucc 1056345,
    Int.ofNat 3787260, Int.negSucc 2435608, Int.negSucc 323809, Int.ofNat 1628300, Int.negSucc 957964, Int.negSucc 232701, Int.ofNat 546355, Int.negSucc 60609,
    Int.negSucc 396803, Int.ofNat 235486, Int.ofNat 270544, Int.negSucc 471440, Int.ofNat 141682, Int.ofNat 340011, Int.negSucc 408892, Int.ofNat 59927,
    Int.ofNat 322471, Int.negSucc 332883, Int.negSucc 59730, Int.ofNat 304127, Int.negSucc 163496, Int.negSucc 94106, Int.ofNat 221755, Int.negSucc 82187,
    Int.negSucc 111970, Int.ofNat 108954, Int.negSucc 63956, Int.negSucc 34647, Int.ofNat 183791, Int.negSucc 9089, Int.negSucc 153025, Int.ofNat 2956,
    Int.ofNat 12492, Int.negSucc 20893, Int.ofNat 59659, Int.ofNat 26682, Int.negSucc 22148, Int.ofNat 8274, Int.negSucc 12717, Int.negSucc 8338,
    Int.ofNat 4017, Int.negSucc 4243, Int.ofNat 3004, Int.negSucc 716, Int.ofNat 664, Int.negSucc 37, Int.ofNat 74, Int.ofNat 3
]
]

private def st_LHB_bxc4_p1 : List (List Int) := [
  [
    Int.negSucc 177766362989, Int.ofNat 330540126460, Int.negSucc 261743743894, Int.ofNat 165830222292, Int.negSucc 65006261162, Int.negSucc 19508225724, Int.ofNat 73363581240, Int.negSucc 92380980963,
    Int.ofNat 82260246081, Int.negSucc 55079858221, Int.ofNat 24220033667, Int.ofNat 167074541, Int.negSucc 13505028822, Int.ofNat 16507869722, Int.negSucc 13027569019, Int.ofNat 7436249297,
    Int.negSucc 2774979935, Int.ofNat 185511260, Int.ofNat 620435107, Int.negSucc 494833487, Int.ofNat 166438110, Int.ofNat 24815520, Int.negSucc 53923989, Int.ofNat 16743526,
    Int.ofNat 11059286, Int.negSucc 12375016, Int.ofNat 2633019, Int.ofNat 3094830, Int.negSucc 2335605, Int.negSucc 244006, Int.ofNat 1056611, Int.negSucc 188359,
    Int.negSucc 628633, Int.ofNat 570726, Int.negSucc 1733, Int.negSucc 332557, Int.ofNat 255807, Int.negSucc 19326, Int.negSucc 96628, Int.ofNat 29172,
    Int.ofNat 16451, Int.negSucc 10632, Int.negSucc 49710, Int.ofNat 64017, Int.ofNat 19542, Int.negSucc 55277, Int.ofNat 57268, Int.negSucc 2453,
    Int.negSucc 61088, Int.ofNat 39176, Int.negSucc 15962, Int.negSucc 34439, Int.ofNat 73061, Int.negSucc 15141, Int.negSucc 52690, Int.ofNat 87240,
    Int.negSucc 4531, Int.negSucc 134924, Int.ofNat 23658, Int.ofNat 118146, Int.ofNat 18290, Int.negSucc 22281, Int.negSucc 38943, Int.negSucc 68000,
    Int.negSucc 6796, Int.ofNat 46271, Int.ofNat 23596, Int.ofNat 14814, Int.ofNat 5940, Int.negSucc 14371, Int.negSucc 6051, Int.negSucc 3818,
    Int.negSucc 2888, Int.ofNat 1629, Int.negSucc 377, Int.ofNat 877, Int.ofNat 8, Int.ofNat 171, Int.ofNat 6, Int.ofNat 18
],
  [
    Int.negSucc 104612566519, Int.ofNat 228744819352, Int.negSucc 272844899306, Int.ofNat 306996122848, Int.negSucc 297579184621, Int.ofNat 232000871688, Int.negSucc 125996161941, Int.ofNat 14642981866,
    Int.ofNat 66406343455, Int.negSucc 97940973162, Int.ofNat 83437942095, Int.negSucc 43018786753, Int.ofNat 708687962, Int.ofNat 26925471558, Int.negSucc 35365251938, Int.ofNat 29647901593,
    Int.negSucc 18342494791, Int.ofNat 8261764906, Int.negSucc 2267169690, Int.negSucc 27762463, Int.ofNat 325028169, Int.negSucc 78044789, Int.negSucc 62742810, Int.ofNat 42147900,
    Int.ofNat 9774785, Int.negSucc 21116549, Int.ofNat 4465484, Int.ofNat 7491011, Int.negSucc 5193793, Int.negSucc 1419910, Int.ofNat 3246594, Int.negSucc 621779,
    Int.negSucc 1555114, Int.ofNat 1060738, Int.ofNat 558786, Int.negSucc 1099690, Int.ofNat 257835, Int.ofNat 725660, Int.negSucc 794949, Int.ofNat 76622,
    Int.ofNat 542725, Int.negSucc 561720, Int.ofNat 78834, Int.ofNat 326484, Int.negSucc 303624, Int.ofNat 77476, Int.ofNat 138541, Int.negSucc 143483,
    Int.ofNat 2366, Int.ofNat 31480, Int.negSucc 16935, Int.negSucc 8759, Int.ofNat 27156, Int.ofNat 25259, Int.negSucc 61690, Int.ofNat 42179,
    Int.ofNat 62373, Int.negSucc 156024, Int.negSucc 28568, Int.ofNat 195006, Int.ofNat 14119, Int.negSucc 93728, Int.ofNat 697, Int.negSucc 47009,
    Int.negSucc 41663, Int.ofNat 67858, Int.ofNat 32524, Int.negSucc 7799, Int.ofNat 17157, Int.negSucc 15825, Int.negSucc 10981, Int.ofNat 2153,
    Int.negSucc 5992, Int.ofNat 3036, Int.negSucc 579, Int.ofNat 717, Int.ofNat 148, Int.ofNat 67, Int.ofNat 44, Int.ofNat 0
],
  [
    Int.ofNat 55386770428, Int.negSucc 77433800766, Int.negSucc 8687158035, Int.ofNat 112384451238, Int.negSucc 193238677746, Int.ofNat 223103743557, Int.negSucc 196540738733, Int.ofNat 129992819024,
    Int.negSucc 51541824104, Int.negSucc 12539902294, Int.ofNat 47688339904, Int.negSucc 53644801084, Int.ofNat 40328087868, Int.negSucc 20645984084, Int.ofNat 4395621412, Int.ofNat 4341149441,
    Int.negSucc 6351429868, Int.ofNat 4691984114, Int.negSucc 2257675467, Int.ofNat 591607494, Int.ofNat 65566048, Int.negSucc 120852377, Int.ofNat 17242208, Int.ofNat 32845245,
    Int.negSucc 17482066, Int.negSucc 8563182, Int.ofNat 13921192, Int.negSucc 3910647, Int.negSucc 4988138, Int.ofNat 5603833, Int.negSucc 1485670, Int.negSucc 1580631,
    Int.ofNat 1675227, Int.negSucc 336557, Int.negSucc 410185, Int.ofNat 167076, Int.ofNat 332912, Int.negSucc 366677, Int.negSucc 86374, Int.ofNat 462752,
    Int.negSucc 435207, Int.ofNat 18481, Int.ofNat 361763, Int.negSucc 366642, Int.ofNat 85701, Int.ofNat 238292, Int.negSucc 273487, Int.ofNat 50497,
    Int.ofNat 156230, Int.negSucc 186305, Int.negSucc 2267, Int.ofNat 138365, Int.negSucc 69519, Int.negSucc 42040, Int.ofNat 84243, Int.ofNat 5588,
    Int.negSucc 70932, Int.negSucc 35672, Int.ofNat 25150, Int.ofNat 70676, Int.ofNat 51209, Int.negSucc 34983, Int.negSucc 78650, Int.negSucc 35426,
    Int.ofNat 13212, Int.ofNat 28669, Int.ofNat 32444, Int.ofNat 14350, Int.negSucc 8432, Int.negSucc 6086, Int.negSucc 8485, Int.negSucc 4392,
    Int.ofNat 786, Int.negSucc 1037, Int.ofNat 1536, Int.negSucc 196, Int.ofNat 450, Int.negSucc 42, Int.ofNat 67, Int.negSucc 6
],
  [
    Int.ofNat 139510256839, Int.negSucc 275508611264, Int.ofNat 259175431014, Int.negSucc 217838574404, Int.ofNat 144696220124, Int.negSucc 47881923612, Int.negSucc 49493756073, Int.ofNat 119468073053,
    Int.negSucc 143218034953, Int.ofNat 120222288173, Int.negSucc 67389820151, Int.ofNat 9489250021, Int.ofNat 32824789101, Int.negSucc 50680876632, Int.ofNat 47317732791, Int.negSucc 32740336332,
    Int.ofNat 17017170709, Int.negSucc 6003027359, Int.ofNat 744813002, Int.ofNat 593257262, Int.negSucc 351328817, Int.negSucc 15303602, Int.ofNat 94762949, Int.negSucc 18664055,
    Int.negSucc 32693370, Int.ofNat 19124958, Int.ofNat 10162628, Int.negSucc 15725952, Int.ofNat 1583515, Int.ofNat 9728288, Int.negSucc 7807555, Int.negSucc 727562,
    Int.ofNat 5633292, Int.negSucc 3855590, Int.negSucc 353838, Int.ofNat 2385213, Int.negSucc 1416296, Int.negSucc 380052, Int.ofNat 869482, Int.negSucc 130474,
    Int.negSucc 589724, Int.ofNat 413957, Int.ofNat 338565, Int.negSucc 680547, Int.ofNat 249947, Int.ofNat 441430, Int.negSucc 609395, Int.ofNat 132601,
    Int.ofNat 439456, Int.negSucc 507536, Int.negSucc 15236, Int.ofNat 438321, Int.negSucc 301643, Int.negSucc 100281, Int.ofNat 347563, Int.negSucc 177602,
    Int.negSucc 176237, Int.ofNat 211968, Int.negSucc 50855, Int.negSucc 67354, Int.ofNat 202396, Int.negSucc 48224, Int.negSucc 190398, Int.ofNat 49931,
    Int.ofNat 37617, Int.negSucc 33036, Int.ofNat 67748, Int.ofNat 18603, Int.negSucc 37381, Int.ofNat 15283, Int.negSucc 14884, Int.negSucc 7256,
    Int.ofNat 7448, Int.negSucc 6166, Int.ofNat 4585, Int.negSucc 1653, Int.ofNat 988, Int.negSucc 235, Int.ofNat 114, Int.negSucc 20
],
  [
    Int.ofNat 74092049547, Int.negSucc 173818411807, Int.ofNat 234408590851, Int.negSucc 290493102854, Int.ofNat 302118155097, Int.negSucc 251094335241, Int.ofNat 150124996763, Int.negSucc 34637041959,
    Int.negSucc 56483641691, Int.ofNat 99457097016, Int.negSucc 93731125918, Int.ofNat 57306435001, Int.negSucc 14335565314, Int.negSucc 16892728518, Int.ofNat 29688424647, Int.negSucc 27464090171,
    Int.ofNat 18147825546, Int.negSucc 8747736015, Int.ofNat 2701455813, Int.negSucc 151985553, Int.negSucc 323111641, Int.ofNat 127696863, Int.ofNat 29758264, Int.negSucc 34450944,
    Int.negSucc 6209630, Int.ofNat 16420998, Int.negSucc 844266, Int.negSucc 10265388, Int.ofNat 6320738, Int.ofNat 2667867, Int.negSucc 5832324, Int.ofNat 2524053,
    Int.ofNat 1616262, Int.negSucc 2506816, Int.ofNat 829898, Int.ofNat 757894, Int.negSucc 829460, Int.negSucc 27321, Int.ofNat 497022, Int.negSucc 214073,
    Int.negSucc 335976, Int.ofNat 451434, Int.negSucc 44972, Int.negSucc 363573, Int.ofNat 379645, Int.negSucc 424, Int.negSucc 311495, Int.ofNat 255744,
    Int.ofNat 33218, Int.negSucc 253198, Int.ofNat 132116, Int.ofNat 108005, Int.negSucc 142709, Int.ofNat 24566, Int.ofNat 103852, Int.negSucc 67383,
    Int.negSucc 66700, Int.ofNat 21724, Int.ofNat 16508, Int.ofNat 54440, Int.ofNat 62191, Int.negSucc 61347, Int.negSucc 96715, Int.negSucc 2310,
    Int.ofNat 27050, Int.ofNat 17735, Int.ofNat 36060, Int.ofNat 10457, Int.negSucc 17461, Int.negSucc 2002, Int.negSucc 8371, Int.negSucc 4533,
    Int.ofNat 2826, Int.negSucc 1891, Int.ofNat 1979, Int.negSucc 394, Int.ofNat 425, Int.negSucc 47, Int.ofNat 46, Int.negSucc 3
],
  [
    Int.negSucc 53078270039, Int.ofNat 87103508130, Int.negSucc 35512628581, Int.negSucc 33524354725, Int.ofNat 99884406036, Int.negSucc 144661015288, Int.ofNat 156250307087, Int.negSucc 134014409315,
    Int.ofNat 87908002542, Int.negSucc 34097411600, Int.negSucc 11510370844, Int.ofNat 38901577392, Int.negSucc 46364739035, Int.ofNat 39081833407, Int.negSucc 25250346373, Int.ofNat 12045301574,
    Int.negSucc 3290714192, Int.negSucc 622838741, Int.ofNat 1315018233, Int.negSucc 733778457, Int.ofNat 130467010, Int.ofNat 103533807, Int.negSucc 81308380, Int.ofNat 9412282,
    Int.ofNat 15595345, Int.negSucc 4290790, Int.negSucc 6129726, Int.ofNat 2583386, Int.ofNat 5136780, Int.negSucc 6382378, Int.ofNat 1404936, Int.ofNat 3322228,
    Int.negSucc 3665965, Int.ofNat 976994, Int.ofNat 1260947, Int.negSucc 1340247, Int.ofNat 151155, Int.ofNat 587731, Int.negSucc 288472, Int.negSucc 392756,
    Int.ofNat 521467, Int.negSucc 19605, Int.negSucc 509284, Int.ofNat 495892, Int.ofNat 43278, Int.negSucc 441618, Int.ofNat 357220, Int.ofNat 49731,
    Int.negSucc 361364, Int.ofNat 216166, Int.ofNat 102190, Int.negSucc 223016, Int.ofNat 126874, Int.ofNat 77300, Int.negSucc 162043, Int.ofNat 86642,
    Int.ofNat 43100, Int.negSucc 186475, Int.ofNat 78708, Int.ofNat 195926, Int.negSucc 81643, Int.negSucc 96959, Int.ofNat 16714, Int.negSucc 45993,
    Int.negSucc 4706, Int.ofNat 79491, Int.ofNat 9258, Int.negSucc 12101, Int.ofNat 14223, Int.negSucc 22961, Int.negSucc 4108, Int.ofNat 2882,
    Int.negSucc 6020, Int.ofNat 5114, Int.negSucc 2083, Int.ofNat 1501, Int.negSucc 378, Int.ofNat 219, Int.negSucc 42, Int.ofNat 19
],
  [
    Int.negSucc 104548444906, Int.ofNat 217057314041, Int.negSucc 230726960394, Int.ofNat 226643037234, Int.negSucc 184766834567, Int.ofNat 103500936068, Int.negSucc 3207793003, Int.negSucc 83804983835,
    Int.ofNat 130166603943, Int.negSucc 126751773782, Int.ofNat 85146990586, Int.negSucc 29289985358, Int.negSucc 17471043885, Int.ofNat 42208886322, Int.negSucc 44803117998, Int.ofNat 33662240685,
    Int.negSucc 18942410393, Int.ofNat 7493358416, Int.negSucc 1416258527, Int.negSucc 502196784, Int.ofNat 465332458, Int.negSucc 69490045, Int.negSucc 91884026, Int.ofNat 54510290,
    Int.ofNat 5996177, Int.negSucc 16061352, Int.negSucc 620442, Int.ofNat 7975543, Int.negSucc 922090, Int.negSucc 6238202, Int.ofNat 4942217, Int.ofNat 981517,
    Int.negSucc 4111273, Int.ofNat 2392431, Int.ofNat 812320, Int.negSucc 1986691, Int.ofNat 784617, Int.ofNat 758110, Int.negSucc 995119, Int.ofNat 86117,
    Int.ofNat 689137, Int.negSucc 601224, Int.negSucc 79111, Int.ofNat 541800, Int.negSucc 320223, Int.negSucc 125650, Int.ofNat 317846, Int.negSucc 140596,
    Int.negSucc 182547, Int.ofNat 183889, Int.ofNat 44892, Int.negSucc 152594, Int.ofNat 93349, Int.ofNat 64267, Int.negSucc 143248, Int.ofNat 80499,
    Int.ofNat 44458, Int.negSucc 198184, Int.ofNat 100914, Int.ofNat 216862, Int.negSucc 129314, Int.negSucc 108232, Int.ofNat 51274, Int.negSucc 52093,
    Int.negSucc 7301, Int.ofNat 93717, Int.negSucc 1470, Int.negSucc 16969, Int.ofNat 17391, Int.negSucc 24851, Int.negSucc 3330, Int.ofNat 3975,
    Int.negSucc 5945, Int.ofNat 4823, Int.negSucc 1639, Int.ofNat 1076, Int.negSucc 160, Int.ofNat 93, Int.ofNat 3, Int.ofNat 0
],
  [
    Int.negSucc 49274098040, Int.ofNat 119730626455, Int.negSucc 171827011552, Int.ofNat 226451031904, Int.negSucc 252852527548, Int.ofNat 233111590350, Int.negSucc 170022063994, Int.ofNat 84233486624,
    Int.negSucc 3238347379, Int.negSucc 51264687088, Int.ofNat 71226351357, Int.negSucc 62455707052, Int.ofNat 38736017655, Int.negSucc 14088005581, Int.negSucc 2730306714, Int.ofNat 9636157183,
    Int.negSucc 9264417408, Int.ofNat 5767650743, Int.negSucc 2346831135, Int.ofNat 360381499, Int.ofNat 277382569, Int.negSucc 223469473, Int.ofNat 36984319, Int.ofNat 48755630,
    Int.negSucc 38262374, Int.ofNat 4706388, Int.ofNat 10275510, Int.negSucc 7442025, Int.ofNat 1492896, Int.ofNat 366149, Int.ofNat 112082, Int.ofNat 265339,
    Int.negSucc 1584989, Int.ofNat 2118481, Int.negSucc 1026412, Int.negSucc 697168, Int.ofNat 1651110, Int.negSucc 1364750, Int.ofNat 334240, Int.ofNat 517559,
    Int.negSucc 847686, Int.ofNat 687270, Int.negSucc 237564, Int.negSucc 190091, Int.ofNat 512764, Int.negSucc 516456, Int.ofNat 169298, Int.ofNat 237594,
    Int.negSucc 454499, Int.ofNat 289425, Int.ofNat 72921, Int.negSucc 292401, Int.ofNat 257917, Int.negSucc 23985, Int.negSucc 162586, Int.ofNat 196594,
    Int.negSucc 120171, Int.negSucc 143227, Int.ofNat 260022, Int.ofNat 43185, Int.negSucc 156404, Int.ofNat 24993, Int.negSucc 28412, Int.negSucc 76047,
    Int.ofNat 78896, Int.ofNat 53298, Int.negSucc 25069, Int.ofNat 17122, Int.negSucc 3123, Int.negSucc 26346, Int.ofNat 8541, Int.negSucc 4444,
    Int.negSucc 2221, Int.ofNat 5009, Int.negSucc 3109, Int.ofNat 2326, Int.negSucc 954, Int.ofNat 457, Int.negSucc 148, Int.ofNat 51
]
]

private def st_LHB_bxc4_p2 : List (List Int) := [
  [
    Int.ofNat 55631600930, Int.negSucc 111772582321, Int.ofNat 106998551093, Int.negSucc 83441201383, Int.ofNat 32602337701, Int.ofNat 39116831169, Int.negSucc 110335986184, Int.ofNat 154995299129,
    Int.negSucc 156418962489, Int.ofNat 116184486062, Int.negSucc 52636414367, Int.negSucc 9277409174, Int.ofNat 50146675812, Int.negSucc 63344589538, Int.ofNat 54535041978, Int.negSucc 35531493761,
    Int.ofNat 17188393052, Int.negSucc 5218355375, Int.ofNat 24755229, Int.ofNat 904967424, Int.negSucc 335539157, Int.negSucc 150780469, Int.ofNat 201666275, Int.negSucc 54335998,
    Int.negSucc 44510628, Int.ofNat 42233812, Int.negSucc 4691710, Int.negSucc 10773370, Int.ofNat 1251314, Int.ofNat 9111270, Int.negSucc 6539695, Int.negSucc 3193235,
    Int.ofNat 8755907, Int.negSucc 6131469, Int.negSucc 56050, Int.ofNat 3843006, Int.negSucc 3558962, Int.ofNat 1276022, Int.ofNat 283788, Int.negSucc 586850,
    Int.ofNat 598122, Int.negSucc 890248, Int.ofNat 1103307, Int.negSucc 469429, Int.negSucc 808823, Int.ofNat 1578164, Int.negSucc 1010427, Int.negSucc 441219,
    Int.ofNat 1428343, Int.negSucc 1095628, Int.negSucc 219794, Int.ofNat 1181958, Int.negSucc 858427, Int.negSucc 185622, Int.ofNat 869802, Int.negSucc 621559,
    Int.negSucc 255715, Int.ofNat 662206, Int.negSucc 243955, Int.negSucc 207106, Int.ofNat 377764, Int.negSucc 189391, Int.negSucc 253873, Int.ofNat 240183,
    Int.ofNat 20475, Int.negSucc 99879, Int.ofNat 123020, Int.negSucc 15801, Int.negSucc 70575, Int.ofNat 55306, Int.negSucc 33367, Int.negSucc 2380,
    Int.ofNat 17134, Int.negSucc 16422, Int.ofNat 12167, Int.negSucc 6274, Int.ofNat 3023, Int.negSucc 1154, Int.ofNat 414, Int.negSucc 125
],
  [
    Int.ofNat 64211277148, Int.negSucc 139911229220, Int.ofNat 165857645667, Int.negSucc 185635458735, Int.ofNat 178411714198, Int.negSucc 135104428386, Int.ofNat 63684866156, Int.ofNat 14771311767,
    Int.negSucc 76523231754, Int.ofNat 106016874664, Int.negSucc 101535953136, Int.ofNat 73576487293, Int.negSucc 38017486176, Int.ofNat 8457894655, Int.ofNat 8428684683, Int.negSucc 13137809655,
    Int.ofNat 10384184289, Int.negSucc 5408596510, Int.ofNat 1557925259, Int.ofNat 207512780, Int.negSucc 464120315, Int.ofNat 167966368, Int.ofNat 66454687, Int.negSucc 93861500,
    Int.ofNat 22020919, Int.ofNat 28266347, Int.negSucc 23688025, Int.negSucc 4764808, Int.ofNat 21319816, Int.negSucc 16289775, Int.ofNat 1178644, Int.ofNat 9750423,
    Int.negSucc 11075135, Int.ofNat 5849524, Int.ofNat 180576, Int.negSucc 3435336, Int.ofNat 3777552, Int.negSucc 2694364, Int.ofNat 1338318, Int.ofNat 13745,
    Int.negSucc 1531569, Int.ofNat 2571887, Int.negSucc 2147591, Int.ofNat 250333, Int.ofNat 1996145, Int.negSucc 2692657, Int.ofNat 1156144, Int.ofNat 1144895,
    Int.negSucc 2286050, Int.ofNat 1365724, Int.ofNat 626729, Int.negSucc 1697377, Int.ofNat 1064910, Int.ofNat 348695, Int.negSucc 1116366, Int.ofNat 733864,
    Int.ofNat 147413, Int.negSucc 768867, Int.ofNat 612051, Int.ofNat 257904, Int.negSucc 637431, Int.ofNat 167694, Int.ofNat 211098, Int.negSucc 305310,
    Int.ofNat 119796, Int.ofNat 179109, Int.negSucc 160308, Int.ofNat 33524, Int.ofNat 54898, Int.negSucc 93338, Int.ofNat 46209, Int.negSucc 4807,
    Int.negSucc 18207, Int.ofNat 23096, Int.negSucc 16236, Int.ofNat 9584, Int.negSucc 4427, Int.ofNat 1837, Int.negSucc 646, Int.ofNat 206
],
  [
    Int.ofNat 36341834258, Int.negSucc 75966006041, Int.ofNat 85614929567, Int.negSucc 100271112984, Int.ofNat 116006777404, Int.negSucc 126145530814, Int.ofNat 123431677910, Int.negSucc 103754162149,
    Int.ofNat 69097907640, Int.negSucc 27553891727, Int.negSucc 9971932010, Int.ofNat 34561747272, Int.negSucc 42879220886, Int.ofNat 37707862059, Int.negSucc 25550202804, Int.ofNat 13045971439,
    Int.negSucc 4284575822, Int.ofNat 119860372, Int.ofNat 792556099, Int.negSucc 360728791, Int.negSucc 108567682, Int.ofNat 200965509, Int.negSucc 61585868, Int.negSucc 64085663,
    Int.ofNat 76970888, Int.negSucc 21179394, Int.negSucc 27027744, Int.ofNat 35346414, Int.negSucc 17688281, Int.negSucc 712809, Int.ofNat 8505241, Int.negSucc 8128054,
    Int.ofNat 5676835, Int.negSucc 3489138, Int.ofNat 1111011, Int.ofNat 1529666, Int.negSucc 3655244, Int.ofNat 3971734, Int.negSucc 2357231, Int.negSucc 268705,
    Int.ofNat 2645676, Int.negSucc 3340878, Int.ofNat 1963346, Int.ofNat 580405, Int.negSucc 2599967, Int.ofNat 2604026, Int.negSucc 643819, Int.negSucc 1564762,
    Int.ofNat 2240688, Int.negSucc 1103925, Int.negSucc 771459, Int.ofNat 1754761, Int.negSucc 1023276, Int.negSucc 427561, Int.ofNat 1191846, Int.negSucc 825398,
    Int.negSucc 264651, Int.ofNat 918867, Int.negSucc 466226, Int.negSucc 244151, Int.ofNat 541275, Int.negSucc 339002, Int.negSucc 252340, Int.ofNat 392295,
    Int.negSucc 61871, Int.negSucc 133468, Int.ofNat 185209, Int.negSucc 62799, Int.negSucc 75412, Int.ofNat 85459, Int.negSucc 55170, Int.ofNat 7128,
    Int.ofNat 19484, Int.negSucc 22479, Int.ofNat 17326, Int.negSucc 9604, Int.ofNat 4620, Int.negSucc 1845, Int.ofNat 658, Int.negSucc 204
],
  [
    Int.negSucc 19673034325, Int.ofNat 34646949223, Int.negSucc 19604208391, Int.negSucc 6918780470, Int.ofNat 42663647666, Int.negSucc 79819812003, Int.ofNat 106754463476, Int.negSucc 113194788813,
    Int.ofNat 95737213444, Int.negSucc 60088018722, Int.ofNat 18519477945, Int.ofNat 15922663487, Int.negSucc 35042981918, Int.ofNat 37983836939, Int.negSucc 29812392939, Int.ofNat 17745162452,
    Int.negSucc 7494766211, Int.ofNat 1515701067, Int.ofNat 607191083, Int.negSucc 609368593, Int.ofNat 81163524, Int.ofNat 199191835, Int.negSucc 163763390, Int.ofNat 27182334,
    Int.ofNat 47798235, Int.negSucc 42019560, Int.ofNat 10956861, Int.ofNat 3092583, Int.ofNat 1643686, Int.negSucc 7157097, Int.ofNat 3333493, Int.ofNat 5302031,
    Int.negSucc 9887780, Int.ofNat 7074017, Int.negSucc 735643, Int.negSucc 3837502, Int.ofNat 4675142, Int.negSucc 3007663, Int.ofNat 936566, Int.ofNat 662159,
    Int.negSucc 1924941, Int.ofNat 2458228, Int.negSucc 1660526, Int.negSucc 280911, Int.ofNat 2244669, Int.negSucc 2462717, Int.ofNat 588247, Int.ofNat 1599038,
    Int.negSucc 2311362, Int.ofNat 977246, Int.ofNat 1158401, Int.negSucc 1911219, Int.ofNat 781437, Int.ofNat 799732, Int.negSucc 1341322, Int.ofNat 571977,
    Int.ofNat 509790, Int.negSucc 930399, Int.ofNat 491749, Int.ofNat 467848, Int.negSucc 783414, Int.ofNat 84134, Int.ofNat 406369, Int.negSucc 341370,
    Int.ofNat 44145, Int.ofNat 254515, Int.negSucc 190727, Int.negSucc 2572, Int.ofNat 95938, Int.negSucc 109409, Int.ofNat 45150, Int.ofNat 6566,
    Int.negSucc 27326, Int.ofNat 27828, Int.negSucc 17965, Int.ofNat 9681, Int.negSucc 4223, Int.ofNat 1627, Int.negSucc 540, Int.ofNat 160
],
  [
    Int.negSucc 74485468350, Int.ofNat 176366926645, Int.negSucc 237676447753, Int.ofNat 283486747765, Int.negSucc 267021864270, Int.ofNat 173482398828, Int.negSucc 29603451045, Int.negSucc 111322807083,
    Int.ofNat 198419989214, Int.negSucc 208281138366, Int.ofNat 152595999771, Int.negSucc 66814896775, Int.negSucc 10696552933, Int.ofNat 56110917166, Int.negSucc 66050837825, Int.ofNat 52124642091,
    Int.negSucc 30324746580, Int.ofNat 12341412823, Int.negSucc 2437241539, Int.negSucc 780387959, Int.ofNat 716391834, Int.negSucc 27542598, Int.negSucc 235827317, Int.ofNat 125217461,
    Int.ofNat 25085846, Int.negSucc 56217551, Int.ofNat 9862767, Int.ofNat 25757611, Int.negSucc 19826485, Int.negSucc 4068518, Int.ofNat 16528885, Int.negSucc 11285086,
    Int.ofNat 70507, Int.ofNat 5775860, Int.negSucc 4490931, Int.ofNat 932592, Int.ofNat 569701, Int.negSucc 10308, Int.negSucc 485807, Int.negSucc 398167,
    Int.ofNat 1738585, Int.negSucc 1647663, Int.negSucc 57136, Int.ofNat 1898386, Int.negSucc 2091881, Int.ofNat 352566, Int.ofNat 1558108, Int.negSucc 1905389,
    Int.ofNat 552131, Int.ofNat 1086077, Int.negSucc 1480881, Int.ofNat 516148, Int.ofNat 693547, Int.negSucc 999957, Int.ofNat 369900, Int.ofNat 344958,
    Int.negSucc 652056, Int.ofNat 378964, Int.ofNat 326443, Int.negSucc 497688, Int.ofNat 55035, Int.ofNat 177458, Int.negSucc 231941, Int.ofNat 79134,
    Int.ofNat 162579, Int.negSucc 107217, Int.ofNat 8013, Int.ofNat 44419, Int.negSucc 65158, Int.ofNat 18257, Int.ofNat 6805, Int.negSucc 15793,
    Int.ofNat 13908, Int.negSucc 6392, Int.ofNat 2493, Int.negSucc 261, Int.negSucc 200, Int.ofNat 220, Int.negSucc 116, Int.ofNat 48
],
  [
    Int.negSucc 23593706303, Int.ofNat 34094097489, Int.negSucc 10125624817, Int.ofNat 8879485313, Int.negSucc 54499992942, Int.ofNat 139355857581, Int.negSucc 223942226473, Int.ofNat 259561678475,
    Int.negSucc 218196031000, Int.ofNat 109587724641, Int.ofNat 24757257451, Int.negSucc 135140581656, Int.ofNat 188885832135, Int.negSucc 182534552624, Int.ofNat 136688493651, Int.negSucc 80210135294,
    Int.ofNat 35009624934, Int.negSucc 9262929423, Int.negSucc 229396294, Int.ofNat 1197265230, Int.negSucc 17428388, Int.negSucc 500568361, Int.ofNat 234797167, Int.ofNat 103593157,
    Int.negSucc 145794824, Int.ofNat 5853444, Int.ofNat 83759849, Int.negSucc 48928264, Int.negSucc 30553367, Int.ofNat 62924209, Int.negSucc 33786228, Int.negSucc 11616112,
    Int.ofNat 31347957, Int.negSucc 20684586, Int.ofNat 997078, Int.ofNat 8539165, Int.negSucc 6040301, Int.ofNat 663587, Int.ofNat 177285, Int.ofNat 2502504,
    Int.negSucc 3117973, Int.negSucc 460167, Int.ofNat 4900022, Int.negSucc 5235434, Int.ofNat 593129, Int.ofNat 4495052, Int.negSucc 5192636, Int.ofNat 1164412,
    Int.ofNat 3406293, Int.negSucc 4204756, Int.ofNat 1029615, Int.ofNat 2496259, Int.negSucc 2964621, Int.ofNat 601603, Int.ofNat 1761374, Int.negSucc 2006432,
    Int.ofNat 222239, Int.ofNat 1480224, Int.negSucc 1137798, Int.negSucc 282986, Int.ofNat 896591, Int.negSucc 521827, Int.negSucc 293915, Int.ofNat 586717,
    Int.negSucc 137509, Int.negSucc 220053, Int.ofNat 261759, Int.negSucc 90322, Int.negSucc 104937, Int.ofNat 135388, Int.negSucc 80767, Int.ofNat 11501,
    Int.ofNat 29071, Int.negSucc 34932, Int.ofNat 26456, Int.negSucc 15081, Int.ofNat 7209, Int.negSucc 2937, Int.ofNat 1050, Int.negSucc 331
],
  [
    Int.ofNat 49068645776, Int.negSucc 107576298294, Int.ofNat 128726267645, Int.negSucc 143730301166, Int.ofNat 133247697184, Int.negSucc 86796336725, Int.ofNat 9128348489, Int.ofNat 80660427087,
    Int.negSucc 157001096188, Int.ofNat 198825281666, Int.negSucc 198156072235, Int.ofNat 162211303744, Int.negSucc 108520757485, Int.ofNat 56238648527, Int.negSucc 18420562516, Int.negSucc 1224521792,
    Int.ofNat 6601288706, Int.negSucc 4719015838, Int.ofNat 1468425605, Int.ofNat 332378229, Int.negSucc 530817987, Int.ofNat 99672453, Int.ofNat 170353321, Int.negSucc 113087841,
    Int.negSucc 51939226, Int.ofNat 113202625, Int.negSucc 46730939, Int.negSucc 46413117, Int.ofNat 79324591, Int.negSucc 45976241, Int.negSucc 5725586, Int.ofNat 32615779,
    Int.negSucc 27365172, Int.ofNat 8514437, Int.ofNat 4291906, Int.negSucc 5686315, Int.ofNat 2296758, Int.negSucc 1444563, Int.ofNat 3933459, Int.negSucc 5152638,
    Int.ofNat 1570207, Int.ofNat 4602243, Int.negSucc 7614807, Int.ofNat 4299090, Int.ofNat 2674566, Int.negSucc 6972393, Int.ofNat 4815999, Int.ofNat 1171222,
    Int.negSucc 5295882, Int.ofNat 4165284, Int.ofNat 560921, Int.negSucc 3859014, Int.ofNat 2907122, Int.ofNat 444141, Int.negSucc 2615432, Int.ofNat 1834327,
    Int.ofNat 482456, Int.negSucc 1695945, Int.ofNat 1062508, Int.ofNat 448641, Int.negSucc 1230192, Int.ofNat 434595, Int.ofNat 532799, Int.negSucc 588636,
    Int.ofNat 144611, Int.ofNat 307317, Int.negSucc 323855, Int.ofNat 51957, Int.ofNat 128858, Int.negSucc 164661, Int.ofNat 87647, Int.negSucc 3461,
    Int.negSucc 36883, Int.ofNat 42284, Int.negSucc 29939, Int.ofNat 16750, Int.negSucc 7750, Int.ofNat 3093, Int.negSucc 1078, Int.ofNat 333
],
  [
    Int.ofNat 30996523139, Int.negSucc 59960155715, Int.ofNat 57444626572, Int.negSucc 62315886154, Int.ofNat 80148422349, Int.negSucc 108661160313, Int.ofNat 137224196277, Int.negSucc 152009505831,
    Int.ofNat 143561388651, Int.negSucc 112051347697, Int.ofNat 67136497087, Int.negSucc 22849012194, Int.negSucc 9153122617, Int.ofNat 24122987414, Int.negSucc 24567985828, Int.ofNat 17129097941,
    Int.negSucc 8459668050, Int.ofNat 2474986413, Int.ofNat 90119518, Int.negSucc 432633950, Int.ofNat 66673037, Int.ofNat 142699279, Int.negSucc 70403480, Int.negSucc 67071705,
    Int.ofNat 99064134, Int.negSucc 28616996, Int.negSucc 49908893, Int.ofNat 70106513, Int.negSucc 36885491, Int.negSucc 6338731, Int.ofNat 26701293, Int.negSucc 21453870,
    Int.ofNat 6847955, Int.ofNat 2403003, Int.negSucc 3148944, Int.ofNat 585621, Int.negSucc 452091, Int.ofNat 3187863, Int.negSucc 5168674, Int.ofNat 3240564,
    Int.ofNat 1999451, Int.negSucc 6077848, Int.ofNat 5328889, Int.negSucc 336360, Int.negSucc 4662953, Int.ofNat 5294756, Int.negSucc 1433240, Int.negSucc 3026277,
    Int.ofNat 4208587, Int.negSucc 1579064, Int.negSucc 1898880, Int.ofNat 2982057, Int.negSucc 1193779, Int.negSucc 1198401, Int.ofNat 1885172, Int.negSucc 810990,
    Int.negSucc 678718, Int.ofNat 1341548, Int.negSucc 498284, Int.negSucc 702446, Int.ofNat 737798, Int.negSucc 114223, Int.negSucc 396104, Int.ofNat 431568,
    Int.ofNat 13616, Int.negSucc 253057, Int.ofNat 176428, Int.negSucc 15175, Int.negSucc 111621, Int.ofNat 103496, Int.negSucc 43272, Int.negSucc 6287,
    Int.ofNat 28382, Int.negSucc 26244, Int.ofNat 17243, Int.negSucc 8843, Int.ofNat 3823, Int.negSucc 1414, Int.ofNat 456, Int.negSucc 129
]
]

private def st_LHB_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 29957749818, Int.ofNat 58959873076, Int.negSucc 56582848772, Int.ofNat 53975904446, Int.negSucc 52335105907, Int.ofNat 52104929741, Int.negSucc 52585342412, Int.ofNat 52169205767,
    Int.negSucc 49139737714, Int.ofNat 42617055537, Int.negSucc 33114895528, Int.ofNat 22374867022, Int.negSucc 12570202682, Int.ofNat 5345707508, Int.negSucc 1226193036, Int.negSucc 342092211,
    Int.ofNat 457546895, Int.negSucc 131351504, Int.negSucc 83006964, Int.ofNat 88542867, Int.negSucc 13360637, Int.negSucc 23355806, Int.ofNat 5285124, Int.ofNat 18671226,
    Int.negSucc 10904231, Int.negSucc 20657076, Int.ofNat 43049500, Int.negSucc 35541738, Int.ofNat 6410915, Int.ofNat 20406509, Int.negSucc 27637902, Int.ofNat 16392174,
    Int.negSucc 313782, Int.negSucc 8531072, Int.ofNat 7574649, Int.negSucc 2712735, Int.ofNat 132490, Int.negSucc 824506, Int.ofNat 1732783, Int.ofNat 53059,
    Int.negSucc 3345016, Int.ofNat 4531653, Int.negSucc 1869968, Int.negSucc 2645201, Int.ofNat 4876919, Int.negSucc 2776956, Int.negSucc 1503690, Int.ofNat 3955892,
    Int.negSucc 2680070, Int.negSucc 707361, Int.ofNat 2935450, Int.negSucc 2104787, Int.negSucc 449531, Int.ofNat 1990543, Int.negSucc 1461445, Int.negSucc 295570,
    Int.ofNat 1498113, Int.negSucc 861730, Int.negSucc 470213, Int.ofNat 876374, Int.negSucc 414068, Int.negSucc 367722, Int.ofNat 578029, Int.negSucc 75460,
    Int.negSucc 253546, Int.ofNat 241622, Int.negSucc 51619, Int.negSucc 122395, Int.ofNat 118000, Int.negSucc 49529, Int.negSucc 10240, Int.ofNat 33803,
    Int.negSucc 27378, Int.ofNat 15295, Int.negSucc 5814, Int.ofNat 1400, Int.ofNat 44, Int.negSucc 253, Int.ofNat 163, Int.negSucc 72
],
  [
    Int.ofNat 33605356235, Int.negSucc 57991344147, Int.ofNat 37834362440, Int.negSucc 23863845211, Int.ofNat 30484457391, Int.negSucc 58720920829, Int.ofNat 94560711459, Int.negSucc 117250261295,
    Int.ofNat 111778718579, Int.negSucc 77398297892, Int.ofNat 27253388811, Int.ofNat 19709064642, Int.negSucc 48805285792, Int.ofNat 55644936726, Int.negSucc 45623307869, Int.ofNat 28696239642,
    Int.negSucc 13502247337, Int.ofNat 4128441285, Int.negSucc 314672749, Int.negSucc 312507892, Int.ofNat 1161081, Int.ofNat 156242615, Int.negSucc 57546061, Int.negSucc 51694024,
    Int.ofNat 39965085, Int.ofNat 35698775, Int.negSucc 70875311, Int.ofNat 35463195, Int.ofNat 24275368, Int.negSucc 53308225, Int.ofNat 37915292, Int.negSucc 3668006,
    Int.negSucc 18904294, Int.ofNat 19326625, Int.negSucc 7597955, Int.negSucc 1535122, Int.ofNat 2590237, Int.ofNat 166536, Int.negSucc 429905, Int.negSucc 2921199,
    Int.ofNat 5493731, Int.negSucc 3394560, Int.negSucc 2161191, Int.ofNat 6209024, Int.negSucc 4875621, Int.negSucc 589415, Int.ofNat 4893903, Int.negSucc 4450019,
    Int.ofNat 307495, Int.ofNat 3484930, Int.negSucc 3442877, Int.ofNat 251741, Int.ofNat 2386735, Int.negSucc 2250853, Int.ofNat 96482, Int.ofNat 1655749,
    Int.negSucc 1352007, Int.negSucc 102765, Int.ofNat 1089646, Int.negSucc 849278, Int.negSucc 312982, Int.ofNat 790427, Int.negSucc 242993, Int.negSucc 264159,
    Int.ofNat 369769, Int.negSucc 105556, Int.negSucc 158658, Int.ofNat 160263, Int.negSucc 59851, Int.negSucc 32176, Int.ofNat 57963, Int.negSucc 36596,
    Int.ofNat 11569, Int.ofNat 3360, Int.negSucc 6854, Int.ofNat 5356, Int.negSucc 2981, Int.ofNat 1340, Int.negSucc 509, Int.ofNat 167
],
  [
    Int.negSucc 41021702450, Int.ofNat 83642831948, Int.negSucc 87188502841, Int.ofNat 89091355443, Int.negSucc 84235579065, Int.ofNat 67867858354, Int.negSucc 38260885488, Int.negSucc 1213005159,
    Int.ofNat 42224415232, Int.negSucc 74402695167, Int.ofNat 89772781892, Int.negSucc 86279597778, Int.ofNat 68377355895, Int.negSucc 44451556625, Int.ofNat 22732198241, Int.negSucc 8056688019,
    Int.ofNat 989845205, Int.ofNat 823684945, Int.negSucc 421132764, Int.negSucc 139581961, Int.ofNat 203484530, Int.ofNat 7415494, Int.negSucc 131620075, Int.ofNat 66150607,
    Int.ofNat 62494622, Int.negSucc 110812157, Int.ofNat 54590831, Int.ofNat 31485975, Int.negSucc 71170537, Int.ofNat 49552865, Int.negSucc 3721372, Int.negSucc 24779928,
    Int.ofNat 23472269, Int.negSucc 7104377, Int.negSucc 4450545, Int.ofNat 3993749, Int.ofNat 1904563, Int.negSucc 3915287, Int.negSucc 502381, Int.ofNat 6240338,
    Int.negSucc 6778845, Int.ofNat 1296722, Int.ofNat 5208331, Int.negSucc 7023800, Int.ofNat 2798981, Int.ofNat 3071723, Int.negSucc 5350378, Int.ofNat 2802509,
    Int.ofNat 1610568, Int.negSucc 3642257, Int.ofNat 1965494, Int.ofNat 972023, Int.negSucc 2232542, Int.ofNat 1155979, Int.ofNat 608753, Int.negSucc 1326199,
    Int.ofNat 743400, Int.ofNat 499913, Int.negSucc 997669, Int.ofNat 175456, Int.ofNat 492575, Int.negSucc 396931, Int.ofNat 28589, Int.ofNat 288594,
    Int.negSucc 189125, Int.negSucc 44062, Int.ofNat 110791, Int.negSucc 83219, Int.ofNat 5713, Int.ofNat 32358, Int.negSucc 28318, Int.ofNat 14176,
    Int.negSucc 1888, Int.negSucc 2230, Int.ofNat 2398, Int.negSucc 1362, Int.ofNat 563, Int.negSucc 174, Int.ofNat 38, Int.negSucc 3
],
  [
    Int.negSucc 16503606566, Int.ofNat 26914127852, Int.negSucc 15312714083, Int.ofNat 13132168343, Int.negSucc 31924484580, Int.ofNat 70073834273, Int.negSucc 111849201230, Int.ofNat 136032417806,
    Int.negSucc 128310764274, Int.ofNat 89388360727, Int.negSucc 34074502759, Int.negSucc 17298283653, Int.ofNat 49253571426, Int.negSucc 57280505768, Int.ofNat 47183555426, Int.negSucc 29573794314,
    Int.ofNat 13685700401, Int.negSucc 3937721917, Int.ofNat 96889269, Int.ofNat 378553041, Int.ofNat 67567379, Int.negSucc 243467516, Int.ofNat 69247531, Int.ofNat 125177517,
    Int.negSucc 140842592, Int.ofNat 27123236, Int.ofNat 71972048, Int.negSucc 80340685, Int.ofNat 24950326, Int.ofNat 27188071, Int.negSucc 37786509, Int.ofNat 15528915,
    Int.ofNat 9295650, Int.negSucc 16424508, Int.ofNat 7032507, Int.ofNat 5184212, Int.negSucc 9230620, Int.ofNat 4315349, Int.ofNat 3048928, Int.negSucc 6187587,
    Int.ofNat 3801227, Int.ofNat 795869, Int.negSucc 3607577, Int.ofNat 2984369, Int.negSucc 508885, Int.negSucc 1473372, Int.ofNat 1839787, Int.negSucc 863250,
    Int.negSucc 281680, Int.ofNat 841115, Int.negSucc 756656, Int.ofNat 237642, Int.ofNat 313982, Int.negSucc 579147, Int.ofNat 333371, Int.ofNat 196431,
    Int.negSucc 301260, Int.ofNat 184935, Int.negSucc 106255, Int.negSucc 243868, Int.ofNat 280386, Int.ofNat 35492, Int.negSucc 161938, Int.ofNat 168464,
    Int.ofNat 1943, Int.negSucc 151781, Int.ofNat 98230, Int.ofNat 3895, Int.negSucc 82476, Int.ofNat 85406, Int.negSucc 38611, Int.negSucc 4670,
    Int.ofNat 26803, Int.negSucc 27939, Int.ofNat 19978, Int.negSucc 11324, Int.ofNat 5388, Int.negSucc 2212, Int.ofNat 796, Int.negSucc 254
],
  [
    Int.ofNat 29994931599, Int.negSucc 72022946663, Int.ofNat 99714648495, Int.negSucc 122739921935, Int.ofNat 120644526705, Int.negSucc 84612178904, Int.ofNat 22536834737, Int.ofNat 45100445597,
    Int.negSucc 95674613446, Int.ofNat 115040010777, Int.negSucc 102771992139, Int.ofNat 70115443138, Int.negSucc 32911459887, Int.ofNat 3994988358, Int.ofNat 11113083496, Int.negSucc 14001276857,
    Int.ofNat 10067918444, Int.negSucc 4715397894, Int.ofNat 1056996303, Int.ofNat 324731802, Int.negSucc 301175232, Int.negSucc 63325553, Int.ofNat 206850919, Int.negSucc 101100342,
    Int.negSucc 54641432, Int.ofNat 113205315, Int.negSucc 67656262, Int.negSucc 8091315, Int.ofNat 49343330, Int.negSucc 42221160, Int.ofNat 10884079, Int.ofNat 14461523,
    Int.negSucc 20125159, Int.ofNat 10431651, Int.ofNat 2174952, Int.negSucc 8109960, Int.ofNat 6103583, Int.negSucc 536303, Int.negSucc 3238867, Int.ofNat 3161349,
    Int.negSucc 903508, Int.negSucc 1082465, Int.ofNat 1489895, Int.negSucc 779489, Int.ofNat 38067, Int.ofNat 335248, Int.negSucc 513037, Int.ofNat 549326,
    Int.negSucc 281198, Int.negSucc 183936, Int.ofNat 582861, Int.negSucc 580494, Int.ofNat 10579, Int.ofNat 506718, Int.negSucc 495686, Int.ofNat 203651,
    Int.ofNat 353204, Int.negSucc 609058, Int.ofNat 68883, Int.ofNat 359368, Int.negSucc 354017, Int.ofNat 74586, Int.ofNat 316664, Int.negSucc 252459,
    Int.negSucc 50252, Int.ofNat 191988, Int.negSucc 145856, Int.negSucc 22351, Int.ofNat 120187, Int.negSucc 106435, Int.ofNat 43183, Int.ofNat 13798,
    Int.negSucc 36924, Int.ofNat 35079, Int.negSucc 23532, Int.ofNat 12674, Int.negSucc 5754, Int.ofNat 2259, Int.negSucc 778, Int.ofNat 237
],
  [
    Int.ofNat 17763159728, Int.negSucc 15875985629, Int.negSucc 26980246971, Int.ofNat 56183058796, Int.negSucc 40343450661, Int.negSucc 23718430270, Int.ofNat 107212420323, Int.negSucc 166606219170,
    Int.ofNat 169718541422, Int.negSucc 113607250184, Int.ofNat 24008708580, Int.ofNat 61174323929, Int.negSucc 112416127509, Int.ofNat 120812983011, Int.negSucc 97015174339, Int.ofNat 60685676534,
    Int.negSucc 28757959333, Int.ofNat 9080603745, Int.negSucc 914653016, Int.negSucc 601660411, Int.ofNat 46450282, Int.ofNat 296743361, Int.negSucc 124442738, Int.negSucc 122735742,
    Int.ofNat 159833139, Int.negSucc 42477692, Int.negSucc 58211787, Int.ofNat 64769650, Int.negSucc 16236289, Int.negSucc 20982233, Int.ofNat 22325682, Int.negSucc 4891058,
    Int.negSucc 7467705, Int.ofNat 7525790, Int.negSucc 2101872, Int.negSucc 1363301, Int.ofNat 1548232, Int.negSucc 1026439, Int.ofNat 1455957, Int.negSucc 1711472,
    Int.ofNat 493685, Int.ofNat 1699979, Int.negSucc 3000932, Int.ofNat 1792933, Int.ofNat 959283, Int.negSucc 2761396, Int.ofNat 2195779, Int.ofNat 200376,
    Int.negSucc 2110884, Int.ofNat 1821998, Int.negSucc 60937, Int.negSucc 1344074, Int.ofNat 1264970, Int.negSucc 121942, Int.negSucc 825404, Int.ofNat 897172,
    Int.negSucc 20807, Int.negSucc 743224, Int.ofNat 352917, Int.ofNat 201768, Int.negSucc 277221, Int.ofNat 149319, Int.ofNat 115294, Int.negSucc 150156,
    Int.ofNat 28810, Int.ofNat 27416, Int.negSucc 60111, Int.ofNat 38647, Int.negSucc 9973, Int.negSucc 5085, Int.ofNat 13135, Int.negSucc 12183,
    Int.ofNat 8871, Int.negSucc 5156, Int.ofNat 2511, Int.negSucc 1024, Int.ofNat 346, Int.negSucc 93, Int.ofNat 17, Int.negSucc 0
],
  [
    Int.negSucc 11160797366, Int.ofNat 13966139210, Int.ofNat 4413953702, Int.negSucc 18085275167, Int.ofNat 16105112325, Int.negSucc 496585668, Int.negSucc 14316664103, Int.ofNat 11445227310,
    Int.ofNat 16469890748, Int.negSucc 61728782439, Int.ofNat 106012954258, Int.negSucc 131194329926, Int.ofNat 129043063969, Int.negSucc 104054755656, Int.ofNat 68888919288, Int.negSucc 36562977160,
    Int.ofNat 14570333012, Int.negSucc 3609917827, Int.ofNat 117885339, Int.ofNat 156836789, Int.ofNat 103193772, Int.negSucc 74064205, Int.negSucc 80981628, Int.ofNat 109828941,
    Int.negSucc 13379749, Int.negSucc 69213217, Int.ofNat 60860368, Int.ofNat 1201294, Int.negSucc 43304047, Int.ofNat 35704884, Int.negSucc 2488583, Int.negSucc 20274645,
    Int.ofNat 19265595, Int.negSucc 5601155, Int.negSucc 4562429, Int.ofNat 5839478, Int.negSucc 2721958, Int.ofNat 1186192, Int.negSucc 2060381, Int.ofNat 2020251,
    Int.ofNat 728906, Int.negSucc 4286408, Int.ofNat 4897944, Int.negSucc 1222459, Int.negSucc 3655032, Int.ofNat 5306032, Int.negSucc 2333880, Int.negSucc 2356910,
    Int.ofNat 4487660, Int.negSucc 2373203, Int.negSucc 1534726, Int.ofNat 3295297, Int.negSucc 1774664, Int.negSucc 1006297, Int.ofNat 2393882, Int.negSucc 1100593,
    Int.negSucc 1027262, Int.ofNat 1447657, Int.negSucc 420256, Int.negSucc 729817, Int.ofNat 876706, Int.negSucc 20094, Int.negSucc 509048, Int.ofNat 364614,
    Int.ofNat 19749, Int.negSucc 262662, Int.ofNat 186784, Int.negSucc 12164, Int.negSucc 90252, Int.ofNat 94740, Int.negSucc 46227, Int.ofNat 2710,
    Int.ofNat 17671, Int.negSucc 19416, Int.ofNat 13621, Int.negSucc 7486, Int.ofNat 3443, Int.negSucc 1367, Int.ofNat 477, Int.negSucc 147
],
  [
    Int.negSucc 34509390544, Int.ofNat 73190971961, Int.negSucc 83084002151, Int.ofNat 92665648082, Int.negSucc 96622659368, Int.ofNat 93709777871, Int.negSucc 86965853669, Int.ofNat 80901302238,
    Int.negSucc 77977221866, Int.ofNat 76991748607, Int.negSucc 74317570693, Int.ofNat 66763143384, Int.negSucc 53840761048, Int.ofNat 37978295365, Int.negSucc 22874761655, Int.ofNat 11408729953,
    Int.negSucc 4487050804, Int.ofNat 1267428092, Int.negSucc 195578436, Int.negSucc 24673601, Int.ofNat 49920886, Int.negSucc 47783796, Int.ofNat 15066387, Int.ofNat 32838318,
    Int.negSucc 51836987, Int.ofNat 25197460, Int.ofNat 18609784, Int.negSucc 40690172, Int.ofNat 28665482, Int.negSucc 678017, Int.negSucc 18415129, Int.ofNat 18928292,
    Int.negSucc 8140259, Int.negSucc 1635630, Int.ofNat 4797262, Int.negSucc 3676532, Int.ofNat 2725339, Int.negSucc 3236167, Int.ofNat 2982942, Int.negSucc 19191,
    Int.negSucc 4290442, Int.ofNat 6187464, Int.negSucc 3405125, Int.negSucc 2306367, Int.ofNat 6156651, Int.negSucc 4771564, Int.negSucc 370706, Int.ofNat 4706345,
    Int.negSucc 4556491, Int.ofNat 445668, Int.ofNat 3305440, Int.negSucc 3422237, Int.ofNat 527928, Int.ofNat 2241130, Int.negSucc 2271730, Int.ofNat 266483,
    Int.ofNat 1421337, Int.negSucc 1507189, Int.ofNat 14404, Int.ofNat 1125776, Int.negSucc 705290, Int.negSucc 181971, Int.ofNat 609012, Int.negSucc 347585,
    Int.negSucc 151198, Int.ofNat 310571, Int.negSucc 176374, Int.negSucc 26730, Int.ofNat 127909, Int.negSucc 107024, Int.ofNat 43222, Int.ofNat 7012,
    Int.negSucc 26370, Int.ofNat 24878, Int.negSucc 16297, Int.ofNat 8547, Int.negSucc 3783, Int.ofNat 1451, Int.negSucc 489, Int.ofNat 146
]
]

private def st_LHB_bxc4_p4 : List (List Int) := [
  [
    Int.ofNat 37038420629, Int.negSucc 83611647183, Int.ofNat 104655079695, Int.negSucc 119729089584, Int.ofNat 113423290794, Int.negSucc 82898606454, Int.ofNat 39928299374, Int.negSucc 3538264676,
    Int.negSucc 11399008398, Int.ofNat 2112966045, Int.ofNat 22030078714, Int.negSucc 46296870288, Int.ofNat 59053410847, Int.negSucc 56757516331, Int.ofNat 43490668940, Int.negSucc 26723054954,
    Int.ofNat 12721194242, Int.negSucc 4178898572, Int.ofNat 531516480, Int.ofNat 270890116, Int.negSucc 97020816, Int.negSucc 87915176, Int.ofNat 85714244, Int.negSucc 11996493,
    Int.negSucc 29734356, Int.ofNat 29203906, Int.negSucc 16475583, Int.ofNat 8515789, Int.negSucc 2994195, Int.negSucc 4501260, Int.ofNat 11200120, Int.negSucc 12057671,
    Int.ofNat 6700027, Int.ofNat 526861, Int.negSucc 5186058, Int.ofNat 6306644, Int.negSucc 5144882, Int.ofNat 2901848, Int.ofNat 194878, Int.negSucc 3763138,
    Int.ofNat 5827625, Int.negSucc 4475077, Int.negSucc 124064, Int.ofNat 4910320, Int.negSucc 5916684, Int.ofNat 2282731, Int.ofNat 2916692, Int.negSucc 5285946,
    Int.ofNat 2981592, Int.ofNat 1484781, Int.negSucc 3963790, Int.ofNat 2582336, Int.ofNat 756691, Int.negSucc 2669216, Int.ofNat 1955214, Int.ofNat 383864,
    Int.negSucc 2063607, Int.ofNat 1219038, Int.ofNat 611513, Int.negSucc 1249463, Int.ofNat 584168, Int.ofNat 485335, Int.negSucc 747962, Int.ofNat 208037,
    Int.ofNat 287783, Int.negSucc 377407, Int.ofNat 139297, Int.ofNat 102216, Int.negSucc 172079, Int.ofNat 115359, Int.negSucc 28796, Int.negSucc 24442,
    Int.ofNat 38208, Int.negSucc 30500, Int.ofNat 18151, Int.negSucc 8841, Int.ofNat 3668, Int.negSucc 1324, Int.ofNat 421, Int.negSucc 119
],
  [
    Int.negSucc 19143758547, Int.ofNat 43376440735, Int.negSucc 53661189092, Int.ofNat 58194158908, Int.negSucc 48974538796, Int.ofNat 27925258425, Int.negSucc 6593375994, Int.negSucc 1257647815,
    Int.negSucc 11196649939, Int.ofNat 39326271782, Int.negSucc 69946972241, Int.ofNat 89179684951, Int.negSucc 89836677629, Int.ofNat 73971915145, Int.negSucc 49987821617, Int.ofNat 27130268701,
    Int.negSucc 11094913940, Int.ofNat 2817349365, Int.negSucc 40896183, Int.negSucc 209459607, Int.negSucc 52520776, Int.ofNat 109186183, Int.negSucc 9852748, Int.negSucc 54515657,
    Int.ofNat 35904345, Int.ofNat 3273402, Int.negSucc 11707768, Int.negSucc 4109947, Int.ofNat 13274245, Int.negSucc 3505151, Int.negSucc 12196044, Int.ofNat 17277424,
    Int.negSucc 8771973, Int.negSucc 3714216, Int.ofNat 10314401, Int.negSucc 8936898, Int.ofNat 3613411, Int.ofNat 1113001, Int.negSucc 3727188, Int.ofNat 4639456,
    Int.negSucc 3998344, Int.ofNat 1453206, Int.ofNat 2290289, Int.negSucc 4922849, Int.ofNat 4158566, Int.negSucc 117595, Int.negSucc 3926555, Int.ofNat 4586202,
    Int.negSucc 1466741, Int.negSucc 2674151, Int.ofNat 4027242, Int.negSucc 1626999, Int.negSucc 1761027, Int.ofNat 3108643, Int.negSucc 1367477, Int.negSucc 1434792,
    Int.ofNat 2172538, Int.negSucc 756744, Int.negSucc 1040232, Int.ofNat 1498762, Int.negSucc 269320, Int.negSucc 843492, Int.ofNat 784105, Int.negSucc 60747,
    Int.negSucc 486889, Int.ofNat 422993, Int.negSucc 60487, Int.negSucc 194132, Int.ofNat 222329, Int.negSucc 114893, Int.ofNat 6125, Int.ofNat 47117,
    Int.negSucc 52267, Int.ofNat 36835, Int.negSucc 20216, Int.ofNat 9232, Int.negSucc 3620, Int.ofNat 1241, Int.negSucc 376, Int.ofNat 101
],
  [
    Int.ofNat 27204572898, Int.negSucc 44100726827, Int.ofNat 20242845233, Int.ofNat 278284430, Int.negSucc 1040410851, Int.negSucc 23945124393, Int.ofNat 66498693532, Int.negSucc 108704894829,
    Int.ofNat 132507779984, Int.negSucc 128691836116, Int.ofNat 100396693353, Int.negSucc 59982951851, Int.ofNat 21935635224, Int.ofNat 3797053353, Int.negSucc 14738719384, Int.ofNat 14549940784,
    Int.negSucc 9299756444, Int.ofNat 3961046472, Int.negSucc 806338586, Int.negSucc 218993323, Int.ofNat 169294435, Int.ofNat 45578260, Int.negSucc 84662384, Int.ofNat 11174415,
    Int.ofNat 34723694, Int.negSucc 14868711, Int.negSucc 21825078, Int.ofNat 27830789, Int.negSucc 3357263, Int.negSucc 21243611, Int.ofNat 24255416, Int.negSucc 9036453,
    Int.negSucc 7425815, Int.ofNat 13209853, Int.negSucc 8891685, Int.ofNat 1973223, Int.ofNat 2085871, Int.negSucc 3037368, Int.ofNat 3117813, Int.negSucc 3339431,
    Int.ofNat 2397277, Int.ofNat 502300, Int.negSucc 3859662, Int.ofNat 4895446, Int.negSucc 2026534, Int.negSucc 2583295, Int.ofNat 4960474, Int.negSucc 3172473,
    Int.negSucc 1234459, Int.ofNat 4174341, Int.negSucc 3050611, Int.negSucc 561383, Int.ofNat 3111421, Int.negSucc 2359259, Int.negSucc 355965, Int.ofNat 2077711,
    Int.negSucc 1720873, Int.negSucc 239782, Int.ofNat 1661155, Int.negSucc 977361, Int.negSucc 423554, Int.ofNat 989227, Int.negSucc 485016, Int.negSucc 310314,
    Int.ofNat 537003, Int.negSucc 256291, Int.negSucc 95793, Int.ofNat 240958, Int.negSucc 178716, Int.ofNat 55761, Int.ofNat 28464, Int.negSucc 54411,
    Int.ofNat 45752, Int.negSucc 28052, Int.ofNat 13982, Int.negSucc 5928, Int.ofNat 2192, Int.negSucc 718, Int.ofNat 210, Int.negSucc 55
],
  [
    Int.negSucc 34758805888, Int.ofNat 49527201377, Int.negSucc 4632302506, Int.negSucc 30418444777, Int.ofNat 25330139680, Int.ofNat 24638000253, Int.negSucc 94768251546, Int.ofNat 146156275134,
    Int.negSucc 149294096404, Int.ofNat 100509833973, Int.negSucc 21881806747, Int.negSucc 53286627689, Int.ofNat 98792550149, Int.negSucc 106571534379, Int.ofNat 85880700832, Int.negSucc 54006921137,
    Int.ofNat 25871895604, Int.negSucc 8410116696, Int.ofNat 1017044497, Int.ofNat 514455948, Int.negSucc 140640593, Int.negSucc 159212248, Int.ofNat 85564298, Int.ofNat 46070072,
    Int.negSucc 46141786, Int.negSucc 24014068, Int.ofNat 48376898, Int.negSucc 7023561, Int.negSucc 40320409, Int.ofNat 43959812, Int.negSucc 10593568, Int.negSucc 21388499,
    Int.ofNat 27124630, Int.negSucc 11803612, Int.negSucc 4256439, Int.ofNat 8816861, Int.negSucc 4581649, Int.ofNat 357718, Int.negSucc 829130, Int.ofNat 2833730,
    Int.negSucc 1699514, Int.negSucc 2633023, Int.ofNat 6080320, Int.negSucc 4384127, Int.negSucc 1492789, Int.ofNat 6039507, Int.negSucc 5220440, Int.negSucc 83601,
    Int.ofNat 4847421, Int.negSucc 4699620, Int.ofNat 374287, Int.ofNat 3513120, Int.negSucc 3434770, Int.ofNat 437691, Int.ofNat 2276687, Int.negSucc 2622570,
    Int.ofNat 260949, Int.ofNat 1964116, Int.negSucc 1543450, Int.negSucc 230739, Int.ofNat 1249363, Int.negSucc 752139, Int.negSucc 296587, Int.ofNat 653333,
    Int.negSucc 329986, Int.negSucc 105746, Int.ofNat 269550, Int.negSucc 177213, Int.ofNat 32977, Int.ofNat 46670, Int.negSucc 56225, Int.ofNat 35856,
    Int.negSucc 15598, Int.ofNat 4479, Int.negSucc 434, Int.negSucc 392, Int.ofNat 304, Int.negSucc 135, Int.ofNat 44, Int.negSucc 11
],
  [
    Int.ofNat 8133261137, Int.negSucc 394676611, Int.negSucc 34976293957, Int.ofNat 62110398620, Int.negSucc 58169689934, Int.ofNat 22152293837, Int.ofNat 23665683536, Int.negSucc 48399547561,
    Int.ofNat 32651922705, Int.ofNat 19675334205, Int.negSucc 84829893300, Int.ofNat 134128308892, Int.negSucc 149690402274, Int.ofNat 131517435442, Int.negSucc 93530658363, Int.ofNat 53372351221,
    Int.negSucc 23284446170, Int.ofNat 6718296761, Int.negSucc 550311060, Int.negSucc 412337809, Int.ofNat 24888039, Int.ofNat 150407638, Int.negSucc 47328264, Int.negSucc 37069261,
    Int.ofNat 11992624, Int.ofNat 27724266, Int.negSucc 9410874, Int.negSucc 38133819, Int.ofNat 52910132, Int.negSucc 19606051, Int.negSucc 24235590, Int.ofNat 39551362,
    Int.negSucc 22017245, Int.negSucc 4128283, Int.ofNat 15611197, Int.negSucc 10369525, Int.ofNat 711245, Int.ofNat 2396732, Int.ofNat 1013343, Int.negSucc 3172320,
    Int.negSucc 98673, Int.ofNat 5588093, Int.negSucc 6938904, Int.ofNat 1548118, Int.ofNat 5749918, Int.negSucc 7796455, Int.ofNat 2883327, Int.ofNat 4189060,
    Int.negSucc 6979416, Int.ofNat 3105686, Int.ofNat 3093792, Int.negSucc 5275731, Int.ofNat 2425880, Int.ofNat 1987433, Int.negSucc 4040594, Int.ofNat 1734779,
    Int.ofNat 1923625, Int.negSucc 2769947, Int.ofNat 685563, Int.ofNat 1594599, Int.negSucc 1598148, Int.negSucc 3338, Int.ofNat 991125, Int.negSucc 716245,
    Int.negSucc 57700, Int.ofNat 447040, Int.negSucc 316887, Int.ofNat 35338, Int.ofNat 120980, Int.negSucc 120363, Int.ofNat 56226, Int.negSucc 3972,
    Int.negSucc 16727, Int.ofNat 16894, Int.negSucc 10643, Int.ofNat 5188, Int.negSucc 2093, Int.ofNat 721, Int.negSucc 215, Int.ofNat 56
],
  [
    Int.ofNat 31684822170, Int.negSucc 68382514548, Int.ofNat 79330676157, Int.negSucc 87260070352, Int.ofNat 85654194987, Int.negSucc 75893255667, Int.ofNat 66542523808, Int.negSucc 67001827215,
    Int.ofNat 80361330103, Int.negSucc 100735987267, Int.ofNat 116816924104, Int.negSucc 118839030401, Int.ofNat 104075524946, Int.negSucc 77559215912, Int.ofNat 48338904302, Int.negSucc 24359557707,
    Int.ofNat 9224720738, Int.negSucc 2136514102, Int.ofNat 22167458, Int.ofNat 104845863, Int.ofNat 66644813, Int.negSucc 72270348, Int.ofNat 5714327, Int.ofNat 17790441,
    Int.negSucc 7917328, Int.ofNat 12891089, Int.negSucc 33909271, Int.ofNat 38556155, Int.negSucc 12355830, Int.negSucc 23140489, Int.ofNat 37273751, Int.negSucc 23065445,
    Int.negSucc 1791951, Int.ofNat 15566192, Int.negSucc 12334489, Int.ofNat 2403639, Int.ofNat 2659018, Int.negSucc 267220, Int.negSucc 3264124, Int.ofNat 1448122,
    Int.ofNat 4339078, Int.negSucc 7689842, Int.ofNat 4303237, Int.ofNat 3721413, Int.negSucc 8719914, Int.ofNat 5842792, Int.ofNat 1807584, Int.negSucc 7415981,
    Int.ofNat 6043030, Int.ofNat 775520, Int.negSucc 5838641, Int.ofNat 4778550, Int.ofNat 325653, Int.negSucc 4313542, Int.ofNat 3497704, Int.ofNat 420459,
    Int.negSucc 3176868, Int.ofNat 2343078, Int.ofNat 796803, Int.negSucc 2306301, Int.ofNat 1021977, Int.ofNat 798300, Int.negSucc 1239461, Int.ofNat 394563,
    Int.ofNat 435561, Int.negSucc 550007, Int.ofNat 208653, Int.ofNat 108242, Int.negSucc 194234, Int.ofNat 123761, Int.negSucc 30025, Int.negSucc 21780,
    Int.ofNat 32357, Int.negSucc 24024, Int.ofNat 13234, Int.negSucc 5954, Int.ofNat 2279, Int.negSucc 759, Int.ofNat 223, Int.negSucc 58
],
  [
    Int.negSucc 47292896360, Int.ofNat 91521155969, Int.negSucc 84304518396, Int.ofNat 77693419967, Int.negSucc 76371927102, Int.ofNat 82033235029, Int.negSucc 92083549165, Int.ofNat 100737844837,
    Int.negSucc 101927803701, Int.ofNat 92394574736, Int.negSucc 73271143135, Int.ofNat 49368599706, Int.negSucc 26731549294, Int.ofNat 9931804907, Int.negSucc 534606319, Int.negSucc 2710793025,
    Int.ofNat 2455697198, Int.negSucc 1164439893, Int.ofNat 215213986, Int.ofNat 104038605, Int.negSucc 67274423, Int.negSucc 17187348, Int.ofNat 36018340, Int.negSucc 21239490,
    Int.ofNat 19324024, Int.negSucc 28978847, Int.ofNat 24172526, Int.ofNat 1541547, Int.negSucc 28244198, Int.ofNat 33625528, Int.negSucc 16267695, Int.negSucc 5933364,
    Int.ofNat 15919316, Int.negSucc 10782126, Int.ofNat 857434, Int.ofNat 3114960, Int.negSucc 110519, Int.negSucc 3799600, Int.ofNat 2339575, Int.ofNat 3871911,
    Int.negSucc 8032490, Int.ofNat 5553728, Int.ofNat 2248130, Int.negSucc 8669985, Int.ofNat 7459893, Int.negSucc 41258, Int.negSucc 6810281, Int.ofNat 7398513,
    Int.negSucc 1443362, Int.negSucc 5060601, Int.ofNat 6030097, Int.negSucc 1442114, Int.negSucc 3493142, Int.ofNat 4248352, Int.negSucc 1288381, Int.negSucc 2378952,
    Int.ofNat 3307840, Int.negSucc 595739, Int.negSucc 2080526, Int.ofNat 1917117, Int.ofNat 44056, Int.negSucc 1326797, Int.ofNat 908584, Int.ofNat 127906,
    Int.negSucc 610797, Int.ofNat 413083, Int.negSucc 17071, Int.negSucc 189457, Int.ofNat 174193, Int.negSucc 74164, Int.negSucc 3206, Int.ofNat 31908,
    Int.negSucc 29881, Int.ofNat 18718, Int.negSucc 9296, Int.ofNat 3890, Int.negSucc 1415, Int.ofNat 456, Int.negSucc 132, Int.ofNat 34
],
  [
    Int.ofNat 33142801878, Int.negSucc 60899401850, Int.ofNat 48502562731, Int.negSucc 37748831092, Int.ofNat 36136682555, Int.negSucc 44747469161, Int.ofNat 57341495110, Int.negSucc 64290384030,
    Int.ofNat 58570628079, Int.negSucc 39870608104, Int.ofNat 14429692717, Int.ofNat 8828872611, Int.negSucc 23090084417, Int.ofNat 26478702950, Int.negSucc 21744981345, Int.ofNat 13723303156,
    Int.negSucc 6531371393, Int.ofNat 2080670108, Int.negSucc 230995744, Int.negSucc 123791279, Int.ofNat 11939739, Int.ofNat 67029858, Int.negSucc 48573914, Int.ofNat 13878856,
    Int.negSucc 4661555, Int.ofNat 3779501, Int.ofNat 9085991, Int.negSucc 26056670, Int.ofNat 28472014, Int.negSucc 11791747, Int.negSucc 8992228, Int.ofNat 17353049,
    Int.negSucc 10998646, Int.negSucc 80952, Int.ofNat 4402964, Int.negSucc 759672, Int.negSucc 3831393, Int.ofNat 3050181, Int.ofNat 3304129, Int.negSucc 8357365,
    Int.ofNat 6416852, Int.ofNat 1303144, Int.negSucc 8542643, Int.ofNat 8657030, Int.negSucc 1456551, Int.negSucc 6313636, Int.ofNat 8161535, Int.negSucc 3102418,
    Int.negSucc 4023749, Int.ofNat 6708747, Int.negSucc 2974469, Int.negSucc 2528351, Int.ofNat 4548475, Int.negSucc 2595135, Int.negSucc 1359416, Int.ofNat 3635712,
    Int.negSucc 1802384, Int.negSucc 1418932, Int.ofNat 2415299, Int.negSucc 772288, Int.negSucc 1120179, Int.ofNat 1268517, Int.negSucc 239571, Int.negSucc 547891,
    Int.ofNat 551434, Int.negSucc 147184, Int.negSucc 148320, Int.ofNat 191546, Int.negSucc 101669, Int.ofNat 13345, Int.ofNat 25826, Int.negSucc 28523,
    Int.ofNat 18558, Int.negSucc 9247, Int.ofNat 3834, Int.negSucc 1383, Int.ofNat 449, Int.negSucc 135, Int.ofNat 38, Int.negSucc 10
]
]

private def st_LHB_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 9538556052, Int.ofNat 14927901953, Int.negSucc 5441018315, Int.negSucc 2647239738, Int.ofNat 3694762035, Int.ofNat 2780727507, Int.negSucc 11709835297, Int.ofNat 15914004945,
    Int.negSucc 10859063793, Int.negSucc 2533727793, Int.ofNat 18681060237, Int.negSucc 30850728404, Int.ofNat 34871031839, Int.negSucc 30796812031, Int.ofNat 21962152776, Int.negSucc 12564919226,
    Int.ofNat 5510902807, Int.negSucc 1622478640, Int.ofNat 169272878, Int.ofNat 64632241, Int.ofNat 19058274, Int.negSucc 53594934, Int.ofNat 20715521, Int.ofNat 12116190,
    Int.negSucc 19718025, Int.ofNat 17530211, Int.negSucc 17516990, Int.ofNat 15467444, Int.negSucc 5620602, Int.negSucc 7864616, Int.ofNat 14137298, Int.negSucc 9856897,
    Int.ofNat 1069479, Int.ofNat 3497302, Int.negSucc 1020932, Int.negSucc 2860548, Int.ofNat 2422865, Int.ofNat 2920520, Int.negSucc 8005733, Int.ofNat 6724129,
    Int.ofNat 626027, Int.negSucc 8064177, Int.ofNat 9372593, Int.negSucc 2981617, Int.negSucc 5562766, Int.ofNat 8770151, Int.negSucc 4696109, Int.negSucc 2647157,
    Int.ofNat 7055975, Int.negSucc 4709034, Int.negSucc 1281623, Int.ofNat 4799202, Int.negSucc 3841607, Int.negSucc 262924, Int.ofNat 3621123, Int.negSucc 2892399,
    Int.negSucc 433792, Int.ofNat 2638964, Int.negSucc 1699670, Int.negSucc 671121, Int.ofNat 1577182, Int.negSucc 711420, Int.negSucc 414988, Int.ofNat 703410,
    Int.negSucc 306951, Int.negSucc 105650, Int.ofNat 222641, Int.negSucc 134606, Int.ofNat 23421, Int.ofNat 28880, Int.negSucc 32003, Int.ofNat 18507,
    Int.negSucc 7166, Int.ofNat 1727, Int.negSucc 42, Int.negSucc 199, Int.ofNat 119, Int.negSucc 44, Int.ofNat 12, Int.negSucc 2
],
  [
    Int.negSucc 5990502929, Int.ofNat 14166726127, Int.negSucc 19093329130, Int.ofNat 23075278589, Int.negSucc 23091702557, Int.ofNat 18992792359, Int.negSucc 13603715167, Int.ofNat 10716216684,
    Int.negSucc 12484511813, Int.ofNat 18050106644, Int.negSucc 24220335698, Int.ofNat 27538966310, Int.negSucc 26255876592, Int.ofNat 20997722271, Int.negSucc 13985540623, Int.ofNat 7582895504,
    Int.negSucc 3172303678, Int.ofNat 893158384, Int.negSucc 90708365, Int.negSucc 30542191, Int.negSucc 5946850, Int.ofNat 12286136, Int.ofNat 10286367, Int.negSucc 24605081,
    Int.ofNat 21229293, Int.negSucc 11557741, Int.ofNat 3490143, Int.ofNat 2203495, Int.negSucc 6703484, Int.ofNat 8387992, Int.negSucc 5770039, Int.ofNat 1591211,
    Int.ofNat 610969, Int.ofNat 605672, Int.negSucc 2366611, Int.ofNat 712996, Int.ofNat 3938332, Int.negSucc 7758678, Int.ofNat 6372806, Int.ofNat 671524,
    Int.negSucc 7847535, Int.ofNat 9472817, Int.negSucc 4039044, Int.negSucc 4621032, Int.ofNat 9073674, Int.negSucc 5992585, Int.negSucc 1217512, Int.ofNat 6831752,
    Int.negSucc 6192730, Int.ofNat 322454, Int.ofNat 4697952, Int.negSucc 4937216, Int.ofNat 920091, Int.ofNat 3150587, Int.negSucc 3638292, Int.ofNat 865196,
    Int.ofNat 2308711, Int.negSucc 2587939, Int.ofNat 193063, Int.ofNat 1637623, Int.negSucc 1317329, Int.negSucc 66336, Int.ofNat 812404, Int.negSucc 553357,
    Int.ofNat 5525, Int.ofNat 255857, Int.negSucc 200613, Int.ofNat 54040, Int.ofNat 32147, Int.negSucc 44464, Int.ofNat 25697, Int.negSucc 7900,
    Int.negSucc 365, Int.ofNat 2118, Int.negSucc 1542, Int.ofNat 754, Int.negSucc 291, Int.ofNat 93, Int.negSucc 25, Int.ofNat 5
],
  [
    Int.ofNat 10209577926, Int.negSucc 21256684485, Int.ofNat 23068144903, Int.negSucc 24278449633, Int.ofNat 23624045153, Int.negSucc 21090655262, Int.ofNat 17918481876, Int.negSucc 15699913917,
    Int.ofNat 15270854220, Int.negSucc 16185494810, Int.ofNat 17092782634, Int.negSucc 16660005656, Int.ofNat 14374045468, Int.negSucc 10724705278, Int.ofNat 6776464229, Int.negSucc 3514872465,
    Int.ofNat 1408929486, Int.negSucc 374270508, Int.ofNat 25787864, Int.ofNat 25246204, Int.negSucc 11864257, Int.ofNat 9343297, Int.negSucc 14821970, Int.ofNat 14056536,
    Int.negSucc 6407406, Int.negSucc 1390783, Int.ofNat 5450015, Int.negSucc 5620805, Int.ofNat 4197578, Int.negSucc 2447529, Int.ofNat 1480230, Int.negSucc 1964674,
    Int.ofNat 2645618, Int.negSucc 2116480, Int.negSucc 1111058, Int.ofNat 5729484, Int.negSucc 7901110, Int.ofNat 5385191, Int.ofNat 1528185, Int.negSucc 8210236,
    Int.ofNat 9274885, Int.negSucc 4015410, Int.negSucc 4198773, Int.ofNat 9129215, Int.negSucc 6714258, Int.negSucc 384492, Int.ofNat 6442891, Int.negSucc 6934674,
    Int.ofNat 1748052, Int.ofNat 4159640, Int.negSucc 5625528, Int.ofNat 1988882, Int.ofNat 2379205, Int.negSucc 3847300, Int.ofNat 2071720, Int.ofNat 1435558,
    Int.negSucc 3046224, Int.ofNat 1274220, Int.ofNat 1248344, Int.negSucc 1821964, Int.ofNat 509305, Int.ofNat 731918, Int.negSucc 813000, Int.ofNat 221238,
    Int.ofNat 231646, Int.negSucc 278115, Int.ofNat 117587, Int.ofNat 17105, Int.negSucc 56609, Int.ofNat 39643, Int.negSucc 14251, Int.ofNat 28,
    Int.ofNat 3829, Int.negSucc 3145, Int.ofNat 1694, Int.negSucc 717, Int.ofNat 253, Int.negSucc 76, Int.ofNat 20, Int.negSucc 4
],
  [
    Int.negSucc 8077381375, Int.ofNat 16368550334, Int.negSucc 16764632361, Int.ofNat 16797225428, Int.negSucc 16042383075, Int.ofNat 14524923229, Int.negSucc 12706217549, Int.ofNat 11154426265,
    Int.negSucc 10158267743, Int.ofNat 9564150274, Int.negSucc 8933176639, Int.ofNat 7870536802, Int.negSucc 6285228896, Int.ofNat 4416308658, Int.negSucc 2655519757, Int.ofNat 1315327446,
    Int.negSucc 499164993, Int.ofNat 117331061, Int.ofNat 4439802, Int.negSucc 19200525, Int.ofNat 11661819, Int.negSucc 7174215, Int.ofNat 5188291, Int.negSucc 1745969,
    Int.negSucc 2054139, Int.ofNat 4167840, Int.negSucc 4085188, Int.ofNat 2867516, Int.negSucc 2452145, Int.ofNat 2842775, Int.negSucc 3706258, Int.ofNat 3384908,
    Int.negSucc 701790, Int.negSucc 3518717, Int.ofNat 7581025, Int.negSucc 8100021, Int.ofNat 3879598, Int.ofNat 3079036, Int.negSucc 8946829, Int.ofNat 9166315,
    Int.negSucc 3391694, Int.negSucc 4379477, Int.ofNat 9040784, Int.negSucc 7006656, Int.ofNat 1823, Int.ofNat 6139082, Int.negSucc 7057760, Int.ofNat 2655030,
    Int.ofNat 3404367, Int.negSucc 5888381, Int.ofNat 2886255, Int.ofNat 1555033, Int.negSucc 3723156, Int.ofNat 2930603, Int.ofNat 389225, Int.negSucc 2995341,
    Int.ofNat 2222809, Int.ofNat 507863, Int.negSucc 2030302, Int.ofNat 1154438, Int.ofNat 427833, Int.negSucc 980650, Int.ofNat 499020, Int.ofNat 123827,
    Int.negSucc 330245, Int.ofNat 200465, Int.negSucc 21906, Int.negSucc 58849, Int.ofNat 54946, Int.negSucc 25131, Int.ofNat 3665, Int.ofNat 4201,
    Int.negSucc 4502, Int.ofNat 2742, Int.negSucc 1274, Int.ofNat 490, Int.negSucc 161, Int.ofNat 46, Int.negSucc 11, Int.ofNat 2
],
  [
    Int.ofNat 4631781185, Int.negSucc 9276204917, Int.ofNat 9243401937, Int.negSucc 9011215153, Int.ofNat 8467739796, Int.negSucc 7639176927, Int.ofNat 6680619453, Int.negSucc 5775189538,
    Int.ofNat 5019941591, Int.negSucc 4383872765, Int.ofNat 3759366793, Int.negSucc 3058548982, Int.ofNat 2281562667, Int.negSucc 1512768914, Int.ofNat 863351473, Int.negSucc 404906898,
    Int.ofNat 142287414, Int.negSucc 26496365, Int.negSucc 6711770, Int.ofNat 8167595, Int.negSucc 3634267, Int.ofNat 643039, Int.ofNat 815063, Int.negSucc 2098303,
    Int.ofNat 2731765, Int.negSucc 3191149, Int.ofNat 3267901, Int.negSucc 3638379, Int.ofNat 4096703, Int.negSucc 3586295, Int.ofNat 1769334, Int.ofNat 2013827,
    Int.negSucc 6013694, Int.ofNat 8180012, Int.negSucc 6786561, Int.ofNat 1281290, Int.ofNat 5298880, Int.negSucc 9435169, Int.ofNat 8326070, Int.negSucc 1935554,
    Int.negSucc 5385869, Int.ofNat 9035366, Int.negSucc 6773737, Int.negSucc 91365, Int.ofNat 6186220, Int.negSucc 7108252, Int.ofNat 3110043, Int.ofNat 2705000,
    Int.negSucc 5852697, Int.ofNat 3665014, Int.ofNat 772128, Int.negSucc 3547770, Int.ofNat 3490717, Int.negSucc 518805, Int.negSucc 2617913, Int.ofNat 2851492,
    Int.negSucc 368298, Int.negSucc 1909720, Int.ofNat 1720502, Int.negSucc 45380, Int.negSucc 1005496, Int.ofNat 783076, Int.negSucc 58445, Int.negSucc 337733,
    Int.ofNat 285790, Int.negSucc 80612, Int.negSucc 47995, Int.ofNat 67636, Int.negSucc 38420, Int.ofNat 10015, Int.ofNat 3104, Int.negSucc 5392,
    Int.ofNat 3767, Int.negSucc 1911, Int.ofNat 789, Int.negSucc 278, Int.ofNat 85, Int.negSucc 23, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.negSucc 2133108042, Int.ofNat 4243596166, Int.negSucc 4158920156, Int.ofNat 3978487379, Int.negSucc 3681542919, Int.ofNat 3285599048, Int.negSucc 2840428678, Int.ofNat 2403020574,
    Int.negSucc 2006488844, Int.ofNat 1652436485, Int.negSucc 1322566437, Int.ofNat 1004012223, Int.negSucc 702139214, Int.ofNat 438889280, Int.negSucc 236495886, Int.ofNat 103951395,
    Int.negSucc 32942413, Int.ofNat 3862439, Int.ofNat 3078830, Int.negSucc 2474184, Int.ofNat 431934, Int.ofNat 789861, Int.negSucc 1884062, Int.ofNat 2895802,
    Int.negSucc 3931875, Int.ofNat 4932894, Int.negSucc 5152034, Int.ofNat 4637311, Int.negSucc 2471706, Int.negSucc 909947, Int.ofNat 4816615, Int.negSucc 7844552,
    Int.ofNat 7887776, Int.negSucc 4647041, Int.negSucc 1256630, Int.ofNat 7055170, Int.negSucc 9337827, Int.ofNat 6868798, Int.negSucc 457436, Int.negSucc 6194059,
    Int.ofNat 8723757, Int.negSucc 5972542, Int.negSucc 388818, Int.ofNat 6141439, Int.negSucc 7017715, Int.ofNat 3141431, Int.ofNat 2274070, Int.negSucc 5663536,
    Int.ofNat 4295433, Int.ofNat 72670, Int.negSucc 3460027, Int.ofNat 3889596, Int.negSucc 1152179, Int.negSucc 2138459, Int.ofNat 3126611, Int.negSucc 1190215,
    Int.negSucc 1514676, Int.ofNat 2112898, Int.negSucc 613667, Int.negSucc 874141, Int.ofNat 1030725, Int.negSucc 297707, Int.negSucc 293008, Int.ofNat 362090,
    Int.negSucc 154203, Int.negSucc 23558, Int.ofNat 75890, Int.negSucc 52891, Int.ofNat 18590, Int.ofNat 642, Int.negSucc 5807, Int.ofNat 4747,
    Int.negSucc 2615, Int.ofNat 1149, Int.negSucc 427, Int.ofNat 138, Int.negSucc 39, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 824454016, Int.negSucc 1632765905, Int.ofNat 1581541048, Int.negSucc 1490291271, Int.ofNat 1358436691, Int.negSucc 1194759080, Int.ofNat 1015374577, Int.negSucc 837796164,
    Int.ofNat 673496308, Int.negSucc 526754695, Int.ofNat 396361230, Int.negSucc 281808513, Int.ofNat 184323049, Int.negSucc 107742097, Int.ofNat 53658579, Int.negSucc 21149603,
    Int.ofNat 5045730, Int.ofNat 468120, Int.negSucc 908848, Int.negSucc 437899, Int.ofNat 2200340, Int.negSucc 3691877, Int.ofNat 5163639, Int.negSucc 5964389,
    Int.ofNat 6146475, Int.negSucc 5062059, Int.ofNat 2657738, Int.ofNat 728598, Int.negSucc 4654433, Int.ofNat 7510185, Int.negSucc 8363099, Int.ofNat 6199281,
    Int.negSucc 1291295, Int.negSucc 4348025, Int.ofNat 8598334, Int.negSucc 8885583, Int.ofNat 4787047, Int.ofNat 1562357, Int.negSucc 7244996, Int.ofNat 8612715,
    Int.negSucc 4964114, Int.negSucc 1153804, Int.ofNat 6378459, Int.negSucc 7092948, Int.ofNat 3044449, Int.ofNat 2274986, Int.negSucc 5615986, Int.ofNat 4693179,
    Int.negSucc 438856, Int.negSucc 3460536, Int.ofNat 4207146, Int.negSucc 1508624, Int.negSucc 1727972, Int.ofNat 3113588, Int.negSucc 1825454, Int.negSucc 947354,
    Int.ofNat 2285139, Int.negSucc 1196509, Int.negSucc 597656, Int.ofNat 1207728, Int.negSucc 571973, Int.negSucc 193434, Int.ofNat 419588, Int.negSucc 238024,
    Int.ofNat 14800, Int.ofNat 78196, Int.negSucc 67723, Int.ofNat 29227, Int.negSucc 3227, Int.negSucc 5714, Int.ofNat 5685, Int.negSucc 3401,
    Int.ofNat 1579, Int.negSucc 614, Int.ofNat 207, Int.negSucc 61, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 272561286, Int.ofNat 537792465, Int.negSucc 516005364, Int.ofNat 479512661, Int.negSucc 430214861, Int.ofNat 371448841, Int.negSucc 308751239, Int.ofNat 247101557,
    Int.negSucc 190633934, Int.ofNat 141142807, Int.negSucc 99401021, Int.ofNat 65413143, Int.negSucc 39218084, Int.ofNat 20769961, Int.negSucc 9271390, Int.ofNat 3674537,
    Int.negSucc 1939099, Int.ofNat 2710757, Int.negSucc 4267527, Int.ofNat 6062072, Int.negSucc 7296509, Int.ofNat 7757473, Int.negSucc 7193237, Int.ofNat 5278870,
    Int.negSucc 2379802, Int.negSucc 1511137, Int.ofNat 5280898, Int.negSucc 8181555, Int.ofNat 9116375, Int.negSucc 7278746, Int.ofNat 3181446, Int.ofNat 2457062,
    Int.negSucc 7293323, Int.ofNat 9387961, Int.negSucc 7744105, Int.ofNat 2442605, Int.ofNat 3718766, Int.negSucc 7993774, Int.ofNat 8157879, Int.negSucc 3781413,
    Int.negSucc 2201613, Int.ofNat 6528752, Int.negSucc 6787751, Int.ofNat 2674765, Int.ofNat 2617185, Int.negSucc 5570611, Int.ofNat 4589223, Int.negSucc 615711,
    Int.negSucc 3487120, Int.ofNat 4434942, Int.negSucc 1664228, Int.negSucc 1464273, Int.ofNat 2937177, Int.negSucc 2222954, Int.negSucc 333209, Int.ofNat 2248059,
    Int.negSucc 1719160, Int.negSucc 213985, Int.ofNat 1293289, Int.negSucc 853884, Int.negSucc 43766, Int.ofNat 450031, Int.negSucc 325907, Int.ofNat 66404,
    Int.ofNat 73046, Int.negSucc 81853, Int.ofNat 41699, Int.negSucc 8626, Int.negSucc 4995, Int.ofNat 6544, Int.negSucc 4274, Int.ofNat 2093,
    Int.negSucc 847, Int.ofNat 295, Int.negSucc 91, Int.ofNat 25, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 77360039, Int.negSucc 152119170, Int.ofNat 144736801, Int.negSucc 132674752, Int.ofNat 117105362, Int.negSucc 99043894, Int.ofNat 80419424, Int.negSucc 62451661,
    Int.ofNat 46620731, Int.negSucc 33285908, Int.ofNat 22971952, Int.negSucc 15373847, Int.ofNat 10474943, Int.negSucc 7747137, Int.ofNat 6754497, Int.negSucc 6900160,
    Int.ofNat 7447152, Int.negSucc 8044044, Int.ofNat 7958591, Int.negSucc 7258963, Int.ofNat 5428129, Int.negSucc 2855961, Int.negSucc 483357, Int.ofNat 4009548,
    Int.negSucc 7005143, Int.ofNat 8965157, Int.negSucc 8826908, Int.ofNat 6733679, Int.negSucc 2531511, Int.negSucc 2589497, Int.ofNat 7076208, Int.negSucc 9600714,
    Int.ofNat 8534472, Int.negSucc 4449764, Int.negSucc 1512255, Int.ofNat 6930814, Int.negSucc 8956183, Int.ofNat 7047767, Int.negSucc 1693381, Int.negSucc 4338068,
    Int.ofNat 7449933, Int.negSucc 6525551, Int.ofNat 1983140, Int.ofNat 3483529, Int.negSucc 5952237, Int.ofNat 4461296, Int.negSucc 571733, Int.negSucc 3510447,
    Int.ofNat 4520327, Int.negSucc 1712188, Int.negSucc 1338122, Int.ofNat 2732007, Int.negSucc 2413797, Int.ofNat 213413, Int.ofNat 2066080, Int.negSucc 2131776,
    Int.ofNat 218747, Int.ofNat 1287520, Int.negSucc 1116224, Int.ofNat 142573, Int.ofNat 449478, Int.negSucc 410823, Int.ofNat 128739, Int.ofNat 59632,
    Int.negSucc 94071, Int.ofNat 55510, Int.negSucc 15564, Int.negSucc 3525, Int.ofNat 7247, Int.negSucc 5215, Int.ofNat 2694, Int.negSucc 1133,
    Int.ofNat 408, Int.negSucc 129, Int.ofNat 36, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20228912, Int.ofNat 39739965, Int.negSucc 37756637, Int.ofNat 34573534, Int.negSucc 30639097, Int.ofNat 26197485, Int.negSucc 21893336, Int.ofNat 17876030,
    Int.negSucc 14715915, Int.ofNat 12191485, Int.negSucc 10693084, Int.ofNat 9641788, Int.negSucc 9331274, Int.ofNat 8986239, Int.negSucc 8858647, Int.ofNat 8194162,
    Int.negSucc 7211985, Int.ofNat 5470330, Int.negSucc 3131858, Int.ofNat 341294, Int.ofNat 2830952, Int.negSucc 5565741, Int.ofNat 7901141, Int.negSucc 8698056,
    Int.ofNat 8164677, Int.negSucc 5744652, Int.ofNat 1940802, Int.ofNat 2360099, Int.negSucc 6464242, Int.ofNat 8509725, Int.negSucc 8304338, Int.ofNat 5207518,
    Int.negSucc 233680, Int.negSucc 4598072, Int.ofNat 7936521, Int.negSucc 7636218, Int.ofNat 4154048, Int.ofNat 965704, Int.negSucc 5704357, Int.ofNat 7046854,
    Int.negSucc 4769253, Int.ofNat 292384, Int.ofNat 4308569, Int.negSucc 5778628, Int.ofNat 3585622, Int.ofNat 170264, Int.negSucc 3586556, Int.ofNat 4370701,
    Int.negSucc 1712191, Int.negSucc 1303923, Int.ofNat 2602200, Int.negSucc 2476693, Int.ofNat 612337, Int.ofNat 1834296, Int.negSucc 2417839, Int.ofNat 635852,
    Int.ofNat 1211670, Int.negSucc 1338185, Int.ofNat 345752, Int.ofNat 419915, Int.negSucc 486492, Int.ofNat 197647, Int.ofNat 38322, Int.negSucc 103360,
    Int.ofNat 69954, Int.negSucc 23876, Int.negSucc 1238, Int.ofNat 7716, Int.negSucc 6186, Int.ofNat 3375, Int.negSucc 1475, Int.ofNat 548,
    Int.negSucc 178, Int.ofNat 51, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8476161, Int.negSucc 16915614, Int.ofNat 16342687, Int.negSucc 15757145, Int.ofNat 14763931, Int.negSucc 13901941, Int.ofNat 12813739, Int.negSucc 11956519,
    Int.ofNat 10974140, Int.negSucc 10149700, Int.ofNat 9166131, Int.negSucc 8099256, Int.ofNat 6789257, Int.negSucc 5116491, Int.ofNat 3217698, Int.negSucc 826001,
    Int.negSucc 1536575, Int.ofNat 4192601, Int.negSucc 6294638, Int.ofNat 8106559, Int.negSucc 8760557, Int.ofNat 8398488, Int.negSucc 6671563, Int.ofNat 3674456,
    Int.negSucc 56247, Int.negSucc 3978620, Int.ofNat 6972727, Int.negSucc 8660230, Int.ofNat 8014689, Int.negSucc 5153363, Int.ofNat 901152, Int.ofNat 3924591,
    Int.negSucc 7140085, Int.ofNat 7980751, Int.negSucc 5800067, Int.ofNat 1215563, Int.ofNat 3443335, Int.negSucc 6610384, Int.ofNat 6563395, Int.negSucc 3213124,
    Int.negSucc 1185577, Int.ofNat 4798059, Int.negSucc 5593615, Int.ofNat 2935340, Int.ofNat 788856, Int.negSucc 3540601, Int.ofNat 4189156, Int.negSucc 1747886,
    Int.negSucc 1338121, Int.ofNat 2602200, Int.negSucc 2487437, Int.ofNat 820181, Int.ofNat 1648479, Int.negSucc 2588071, Int.ofNat 978606, Int.ofNat 1101785,
    Int.negSucc 1508537, Int.ofNat 543136, Int.ofNat 369066, Int.negSucc 548614, Int.ofNat 267960, Int.ofNat 10749, Int.negSucc 109154, Int.ofNat 84235,
    Int.negSucc 33215, Int.ofNat 1841, Int.ofNat 7891, Int.negSucc 7144, Int.ofNat 4119, Int.negSucc 1869, Int.ofNat 715, Int.negSucc 238,
    Int.ofNat 70, Int.negSucc 18, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5088978, Int.ofNat 10172900, Int.negSucc 9824799, Int.ofNat 9481664, Int.negSucc 8786688, Int.ofNat 8131543, Int.negSucc 7093844, Int.ofNat 6127804,
    Int.negSucc 4722131, Int.ofNat 3410956, Int.negSucc 1617436, Int.negSucc 34111, Int.ofNat 2105089, Int.negSucc 3908668, Int.ofNat 5866421, Int.negSucc 7332782,
    Int.ofNat 8466000, Int.negSucc 8859666, Int.ofNat 8365950, Int.negSucc 7066109, Int.ofNat 4628896, Int.negSucc 1770035, Int.negSucc 1742136, Int.ofNat 4762842,
    Int.negSucc 7180764, Int.ofNat 8135306, Int.negSucc 7289467, Int.ofNat 4954908, Int.negSucc 1092698, Int.negSucc 2734950, Int.ofNat 5945471, Int.negSucc 7212438,
    Int.ofNat 5958240, Int.negSucc 2944614, Int.negSucc 1342440, Int.ofNat 4726376, Int.negSucc 5989336, Int.ofNat 4852201, Int.negSucc 1276994, Int.negSucc 2392474,
    Int.ofNat 4587113, Int.negSucc 4551985, Int.ofNat 1769942, Int.ofNat 1533456, Int.negSucc 3444027, Int.ofNat 3641382, Int.negSucc 1375157, Int.negSucc 1523661,
    Int.ofNat 2732010, Int.negSucc 2476694, Int.ofNat 820181, Int.ofNat 1578126, Int.negSucc 2664828, Int.ofNat 1202340, Int.ofNat 998694, Int.negSucc 1625186,
    Int.ofNat 712877, Int.ofNat 308834, Int.negSucc 595411, Int.ofNat 334232, Int.negSucc 20356, Int.negSucc 111463, Int.ofNat 97585, Int.negSucc 43092,
    Int.ofNat 5583, Int.ofNat 7744, Int.negSucc 8046, Int.ofNat 4902, Int.negSucc 2307, Int.ofNat 908, Int.negSucc 310, Int.ofNat 94,
    Int.negSucc 25, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1161692, Int.ofNat 2528909, Int.negSucc 2693625, Int.ofNat 3253144, Int.negSucc 3759578, Int.ofNat 4607799, Int.negSucc 5376515, Int.ofNat 6383454,
    Int.negSucc 7263671, Int.ofNat 8205940, Int.negSucc 8943530, Int.ofNat 9479424, Int.negSucc 9704801, Int.ofNat 9405293, Int.negSucc 8705033, Int.ofNat 7210212,
    Int.negSucc 5341715, Int.ofNat 2667131, Int.ofNat 107174, Int.negSucc 3232716, Int.ofNat 5893932, Int.negSucc 7990450, Int.ofNat 8984959, Int.negSucc 8500928,
    Int.ofNat 6741477, Int.negSucc 3456249, Int.negSucc 288085, Int.ofNat 4185262, Int.negSucc 6978290, Int.ofNat 7956326, Int.negSucc 6935573, Int.ofNat 3709193,
    Int.ofNat 322276, Int.negSucc 4237059, Int.ofNat 6545418, Int.negSucc 6202024, Int.ofNat 3755221, Int.ofNat 210287, Int.negSucc 3765531, Int.ofNat 5227612,
    Int.negSucc 4412411, Int.ofNat 1426264, Int.ofNat 1987324, Int.negSucc 3768484, Int.ofNat 3570594, Int.negSucc 1381030, Int.negSucc 1537495, Int.ofNat 2942139,
    Int.negSucc 2413800, Int.ofNat 612338, Int.ofNat 1648479, Int.negSucc 2664828, Int.ofNat 1279920, Int.ofNat 937205, Int.negSucc 1691836, Int.ofNat 836754,
    Int.ofNat 252804, Int.negSucc 627437, Int.ofNat 391399, Int.negSucc 51532, Int.negSucc 110880, Int.ofNat 109357, Int.negSucc 52913, Int.ofNat 9757,
    Int.ofNat 7294, Int.negSucc 8852, Int.ofNat 5694, Int.negSucc 2776, Int.ofNat 1124, Int.negSucc 393, Int.ofNat 121, Int.negSucc 33,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4339234, Int.negSucc 8761311, Int.ofNat 8693743, Int.negSucc 8779999, Int.ofNat 8670722, Int.negSucc 8679631, Int.ofNat 8408449, Int.negSucc 8197476,
    Int.ofNat 7598656, Int.negSucc 6988123, Int.ofNat 5895029, Int.negSucc 4728963, Int.ofNat 3063812, Int.negSucc 1322772, Int.negSucc 768188, Int.ofNat 2819400,
    Int.negSucc 4839571, Int.ofNat 6557914, Int.negSucc 7677964, Int.ofNat 8168378, Int.negSucc 7559809, Int.ofNat 6168853, Int.negSucc 3682330, Int.ofNat 745452,
    Int.ofNat 2451445, Int.negSucc 5218792, Int.ofNat 6879925, Int.negSucc 7223997, Int.ofNat 5716412, Int.negSucc 2983513, Int.negSucc 577334, Int.ofNat 3914390,
    Int.negSucc 5855560, Int.ofNat 6061256, Int.negSucc 4061772, Int.ofNat 786579, Int.ofNat 2519470, Int.negSucc 4838328, Int.ofNat 4810437, Int.negSucc 2831628,
    Int.negSucc 163140, Int.ofNat 3057968, Int.negSucc 3981743, Int.ofNat 2870602, Int.negSucc 564536, Int.negSucc 2119797, Int.ofNat 3173518, Int.negSucc 2150592,
    Int.ofNat 213413, Int.ofNat 1834296, Int.negSucc 2588071, Int.ofNat 1202340, Int.ofNat 937205, Int.negSucc 1713344, Int.ofNat 901964, Int.ofNat 213382,
    Int.negSucc 646730, Int.ofNat 435272, Int.negSucc 79083, Int.negSucc 108454, Int.ofNat 119081, Int.negSucc 62048, Int.ofNat 14050, Int.ofNat 6603,
    Int.negSucc 9537, Int.ofNat 6464, Int.negSucc 3259, Int.ofNat 1354, Int.negSucc 485, Int.ofNat 153, Int.negSucc 43, Int.ofNat 11,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1126823, Int.ofNat 2113355, Int.negSucc 1967387, Int.ofNat 1542922, Int.negSucc 1096823, Int.ofNat 384956, Int.ofNat 371597, Int.negSucc 1351681,
    Int.ofNat 2388343, Int.negSucc 3548636, Int.ofNat 4740086, Int.negSucc 5870460, Int.ofNat 6943877, Int.negSucc 7683827, Int.ofNat 8212856, Int.negSucc 8105885,
    Int.ofNat 7619232, Int.negSucc 6311892, Int.ofNat 4566708, Int.negSucc 2148318, Int.negSucc 494751, Int.ofNat 3187205, Int.negSucc 5563698, Int.ofNat 7054158,
    Int.negSucc 7601530, Int.ofNat 6637551, Int.negSucc 4580978, Int.ofNat 1475239, Int.ofNat 1926001, Int.negSucc 4767082, Int.ofNat 6531248, Int.negSucc 6326740,
    Int.ofNat 4478849, Int.negSucc 1284840, Int.negSucc 2269446, Int.ofNat 4735831, Int.negSucc 5596608, Int.ofNat 4200542, Int.negSucc 1240605, Int.negSucc 1872996,
    Int.ofNat 4152411, Int.negSucc 4272991, Int.ofNat 2365164, Int.ofNat 315153, Int.negSucc 2747658, Int.ofNat 3397305, Int.negSucc 1982877, Int.negSucc 236390,
    Int.ofNat 2066082, Int.negSucc 2417839, Int.ofNat 978606, Int.ofNat 998694, Int.negSucc 1691836, Int.ofNat 901964, Int.ofNat 199210, Int.negSucc 655623,
    Int.ofNat 462807, Int.negSucc 99625, Int.negSucc 105455, Int.ofNat 126479, Int.negSucc 69888, Int.ofNat 18101, Int.ofNat 5772, Int.negSucc 10086,
    Int.ofNat 7179, Int.negSucc 3733, Int.ofNat 1591, Int.negSucc 582, Int.ofNat 187, Int.negSucc 54, Int.ofNat 14, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2547636, Int.ofNat 5185863, Int.negSucc 5215157, Int.ofNat 5418644, Int.negSucc 5535993, Int.ofNat 5803697, Int.negSucc 5934281, Int.ofNat 6167532,
    Int.negSucc 6187962, Int.ofNat 6233824, Int.negSucc 5978601, Int.ofNat 5647540, Int.negSucc 4947652, Int.ofNat 4075902, Int.negSucc 2847567, Int.ofNat 1416431,
    Int.ofNat 207119, Int.negSucc 1925209, Int.ofNat 3485130, Int.negSucc 4860458, Int.ofNat 5626317, Int.negSucc 5854892, Int.ofNat 5184586, Int.negSucc 3817956,
    Int.ofNat 1773165, Int.ofNat 630166, Int.negSucc 2869903, Int.ofNat 4645191, Int.negSucc 5293153, Int.ofNat 4785694, Int.negSucc 3050081, Int.ofNat 486059,
    Int.ofNat 2079210, Int.negSucc 4078717, Int.ofNat 4641095, Int.negSucc 3648639, Int.ofNat 1476921, Int.ofNat 1270286, Int.negSucc 3273718, Int.ofNat 3875302,
    Int.negSucc 2868576, Int.ofNat 513215, Int.ofNat 1790667, Int.negSucc 3070559, Int.ofNat 2835547, Int.negSucc 995402, Int.negSucc 1129448, Int.ofNat 2293580,
    Int.negSucc 2131778, Int.ofNat 635853, Int.ofNat 1101785, Int.negSucc 1625186, Int.ofNat 836754, Int.ofNat 213382, Int.negSucc 655623, Int.ofNat 472186,
    Int.negSucc 110588, Int.negSucc 103081, Int.ofNat 131428, Int.negSucc 75902, Int.ofNat 21540, Int.ofNat 4930, Int.negSucc 10499, Int.ofNat 7809,
    Int.negSucc 4177, Int.ofNat 1822, Int.negSucc 680, Int.ofNat 223, Int.negSucc 65, Int.ofNat 17, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p7 : List (List Int) := [
  [
    Int.ofNat 2146616, Int.negSucc 4223663, Int.ofNat 4155986, Int.negSucc 3946629, Int.ofNat 3716436, Int.negSucc 3340034, Int.ofNat 2901898, Int.negSucc 2320931,
    Int.ofNat 1630815, Int.negSucc 826694, Int.negSucc 118443, Int.ofNat 1100079, Int.negSucc 2206742, Int.ofNat 3204462, Int.negSucc 4231199, Int.ofNat 4941976,
    Int.negSucc 5500185, Int.ofNat 5535603, Int.negSucc 5209834, Int.ofNat 4286950, Int.negSucc 2908802, Int.ofNat 1150675, Int.ofNat 871582, Int.negSucc 2717527,
    Int.ofNat 4312700, Int.negSucc 5077729, Int.ofNat 5033266, Int.negSucc 3947637, Int.ofNat 2007655, Int.ofNat 304391, Int.negSucc 2662229, Int.ofNat 4181145,
    Int.negSucc 4631162, Int.ofNat 3715421, Int.negSucc 1611402, Int.negSucc 816535, Int.ofNat 3023658, Int.negSucc 3976067, Int.ofNat 3368258, Int.negSucc 1580200,
    Int.negSucc 904456, Int.ofNat 2749715, Int.negSucc 3206605, Int.ofNat 2264288, Int.negSucc 171347, Int.negSucc 1719546, Int.ofNat 2416093, Int.negSucc 1808899,
    Int.ofNat 218747, Int.ofNat 1211670, Int.negSucc 1508537, Int.ofNat 712877, Int.ofNat 252804, Int.negSucc 646730, Int.ofNat 462807, Int.negSucc 110588,
    Int.negSucc 102187, Int.ofNat 133900, Int.negSucc 79681, Int.ofNat 24042, Int.ofNat 4208, Int.negSucc 10787, Int.ofNat 8326, Int.negSucc 4566,
    Int.ofNat 2034, Int.negSucc 775, Int.ofNat 259, Int.negSucc 77, Int.ofNat 20, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 356038, Int.negSucc 793109, Int.ofNat 847586, Int.negSucc 1062846, Int.ofNat 1246427, Int.negSucc 1583856, Int.ofNat 1876291, Int.negSucc 2301212,
    Int.ofNat 2654611, Int.negSucc 3092463, Int.ofNat 3415239, Int.negSucc 3737965, Int.ofNat 3888717, Int.negSucc 3922353, Int.ofNat 3733661, Int.negSucc 3310335,
    Int.ofNat 2662517, Int.negSucc 1729580, Int.ofNat 671581, Int.ofNat 572541, Int.negSucc 1714697, Int.ofNat 2762341, Int.negSucc 3417601, Int.ofNat 3624687,
    Int.negSucc 3274351, Int.ofNat 2323312, Int.negSucc 1001623, Int.negSucc 600907, Int.ofNat 2013877, Int.negSucc 2999385, Int.ofNat 3256672, Int.negSucc 2617407,
    Int.ofNat 1341106, Int.ofNat 374439, Int.negSucc 1899124, Int.ofNat 2744408, Int.negSucc 2692191, Int.ofNat 1578932, Int.ofNat 19992, Int.negSucc 1536356,
    Int.ofNat 2407816, Int.negSucc 2078354, Int.ofNat 896617, Int.ofNat 613925, Int.negSucc 1810332, Int.ofNat 1872239, Int.negSucc 987358, Int.negSucc 265868,
    Int.ofNat 1287522, Int.negSucc 1338186, Int.ofNat 543136, Int.ofNat 308834, Int.negSucc 627437, Int.ofNat 435272, Int.negSucc 99625, Int.negSucc 103081,
    Int.ofNat 133900, Int.negSucc 80970, Int.ofNat 25358, Int.ofNat 3721, Int.negSucc 10966, Int.ofNat 8711, Int.negSucc 4880, Int.ofNat 2216,
    Int.negSucc 859, Int.ofNat 292, Int.negSucc 88, Int.ofNat 24, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1467354, Int.ofNat 2916675, Int.negSucc 2922514, Int.ofNat 2890489, Int.negSucc 2865643, Int.ofNat 2798057, Int.negSucc 2704791, Int.ofNat 2562924,
    Int.negSucc 2349533, Int.ofNat 2085801, Int.negSucc 1701316, Int.ofNat 1278465, Int.negSucc 702025, Int.ofNat 126384, Int.ofNat 589735, Int.negSucc 1227423,
    Int.ofNat 1918138, Int.negSucc 2419590, Int.ofNat 2811033, Int.negSucc 2909904, Int.ofNat 2719283, Int.negSucc 2222444, Int.ofNat 1368417, Int.negSucc 370652,
    Int.negSucc 807123, Int.ofNat 1793630, Int.negSucc 2549729, Int.ofNat 2795408, Int.negSucc 2449514, Int.ofNat 1610204, Int.negSucc 294126, Int.negSucc 1015178,
    Int.ofNat 2116007, Int.negSucc 2597560, Int.ofNat 2250774, Int.negSucc 1278448, Int.negSucc 193976, Int.ofNat 1503717, Int.negSucc 2215798, Int.ofNat 2107058,
    Int.negSucc 1062352, Int.negSucc 320354, Int.ofNat 1486387, Int.negSucc 1978756, Int.ofNat 1426108, Int.negSucc 312115, Int.negSucc 803255, Int.ofNat 1397714,
    Int.negSucc 1116226, Int.ofNat 345752, Int.ofNat 369066, Int.negSucc 595411, Int.ofNat 391399, Int.negSucc 79083, Int.negSucc 105455, Int.ofNat 131428,
    Int.negSucc 79681, Int.ofNat 25358, Int.ofNat 3550, Int.negSucc 11051, Int.ofNat 8948, Int.negSucc 5100, Int.ofNat 2355, Int.negSucc 928,
    Int.ofNat 321, Int.negSucc 99, Int.ofNat 27, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 767907, Int.negSucc 1473098, Int.ofNat 1452264, Int.negSucc 1305104, Int.ofNat 1192702, Int.negSucc 953437, Int.ofNat 736517, Int.negSucc 399060,
    Int.ofNat 70609, Int.ofNat 354538, Int.negSucc 777450, Int.ofNat 1243184, Int.negSucc 1697249, Int.ofNat 2102466, Int.negSucc 2463320, Int.ofNat 2655049,
    Int.negSucc 2751294, Int.ofNat 2569537, Int.negSucc 2249723, Int.ofNat 1627426, Int.negSucc 881815, Int.negSucc 31027, Int.ofNat 951499, Int.negSucc 1740243,
    Int.ofNat 2337399, Int.negSucc 2486386, Int.ofNat 2285433, Int.negSucc 1577458, Int.ofNat 587668, Int.ofNat 526092, Int.negSucc 1563333, Int.ofNat 2120316,
    Int.negSucc 2202421, Int.ofNat 1604393, Int.negSucc 552569, Int.negSucc 587746, Int.ofNat 1601491, Int.negSucc 1917061, Int.ofNat 1577181, Int.negSucc 673320,
    Int.negSucc 548940, Int.ofNat 1350397, Int.negSucc 1571702, Int.ofNat 1103049, Int.negSucc 42818, Int.negSucc 776573, Int.ofNat 1139050, Int.negSucc 909110,
    Int.ofNat 142573, Int.ofNat 419915, Int.negSucc 548614, Int.ofNat 334232, Int.negSucc 51532, Int.negSucc 108454, Int.ofNat 126479, Int.negSucc 75902,
    Int.ofNat 24042, Int.ofNat 3721, Int.negSucc 11051, Int.ofNat 9027, Int.negSucc 5213, Int.ofNat 2442, Int.negSucc 978, Int.ofNat 343,
    Int.negSucc 107, Int.ofNat 30, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 213909, Int.negSucc 450691, Int.ofNat 470838, Int.negSucc 536901, Int.ofNat 595908, Int.negSucc 700418, Int.ofNat 788221, Int.negSucc 917882,
    Int.ofNat 1014518, Int.negSucc 1142444, Int.ofNat 1214195, Int.negSucc 1296748, Int.ofNat 1296726, Int.negSucc 1278065, Int.ofNat 1157459, Int.negSucc 988755,
    Int.ofNat 723474, Int.negSucc 399125, Int.ofNat 27397, Int.ofNat 374277, Int.negSucc 726382, Int.ofNat 1033185, Int.negSucc 1179031, Int.ofNat 1191684,
    Int.negSucc 994018, Int.ofNat 638688, Int.negSucc 163512, Int.negSucc 362449, Int.ofNat 790212, Int.negSucc 1066829, Int.ofNat 1063839, Int.negSucc 795521,
    Int.ofNat 317904, Int.ofNat 266708, Int.negSucc 739487, Int.ofNat 982415, Int.negSucc 887361, Int.ofNat 462102, Int.ofNat 97809, Int.negSucc 618332,
    Int.ofNat 864496, Int.negSucc 705789, Int.ofNat 266821, Int.ofNat 293459, Int.negSucc 693640, Int.ofNat 697137, Int.negSucc 387241, Int.negSucc 78276,
    Int.ofNat 449479, Int.negSucc 486493, Int.ofNat 267960, Int.negSucc 20356, Int.negSucc 110880, Int.ofNat 119081, Int.negSucc 69888, Int.ofNat 21540,
    Int.ofNat 4208, Int.negSucc 10966, Int.ofNat 8948, Int.negSucc 5213, Int.ofNat 2472, Int.negSucc 1003, Int.ofNat 357, Int.negSucc 113,
    Int.ofNat 32, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 514248, Int.ofNat 1004138, Int.negSucc 1012722, Int.ofNat 972462, Int.negSucc 958540, Int.ofNat 895994, Int.negSucc 846672, Int.ofNat 751207,
    Int.negSucc 650299, Int.ofNat 511435, Int.negSucc 346080, Int.ofNat 161406, Int.ofNat 66454, Int.negSucc 280117, Int.ofNat 539103, Int.negSucc 735355,
    Int.ofNat 954488, Int.negSucc 1057691, Int.ofNat 1135549, Int.negSucc 1065380, Int.ofNat 914407, Int.negSucc 640728, Int.ofNat 264778, Int.ofNat 128170,
    Int.negSucc 567610, Int.ofNat 867833, Int.negSucc 1084424, Int.ofNat 1058642, Int.negSucc 835578, Int.ofNat 442909, Int.ofNat 103444, Int.negSucc 568136,
    Int.ofNat 949273, Int.negSucc 1032926, Int.ofNat 812824, Int.negSucc 388534, Int.negSucc 225191, Int.ofNat 682926, Int.negSucc 915196, Int.ofNat 814394,
    Int.negSucc 334741, Int.negSucc 191655, Int.ofNat 644704, Int.negSucc 818886, Int.ofNat 544322, Int.negSucc 144844, Int.negSucc 284219, Int.ofNat 530372,
    Int.negSucc 410823, Int.ofNat 197647, Int.ofNat 10749, Int.negSucc 111463, Int.ofNat 109357, Int.negSucc 62048, Int.ofNat 18101, Int.ofNat 4930,
    Int.negSucc 10787, Int.ofNat 8711, Int.negSucc 5100, Int.ofNat 2442, Int.negSucc 1003, Int.ofNat 362, Int.negSucc 117, Int.ofNat 34,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 287406, Int.negSucc 543681, Int.ofNat 542762, Int.negSucc 479365, Int.ofNat 443335, Int.negSucc 345099, Int.ofNat 269002, Int.negSucc 134223,
    Int.ofNat 15163, Int.ofNat 151335, Int.negSucc 307487, Int.ofNat 486963, Int.negSucc 657277, Int.ofNat 810859, Int.negSucc 949540, Int.ofNat 1019458,
    Int.negSucc 1062328, Int.ofNat 988998, Int.negSucc 877291, Int.ofNat 636540, Int.negSucc 361453, Int.ofNat 10274, Int.ofNat 341270, Int.negSucc 647155,
    Int.ofNat 891842, Int.negSucc 957635, Int.ofNat 908440, Int.negSucc 647005, Int.ofNat 283915, Int.ofNat 144456, Int.negSucc 563202, Int.ofNat 798726,
    Int.negSucc 880213, Int.ofNat 679092, Int.negSucc 298543, Int.negSucc 139313, Int.ofNat 575572, Int.negSucc 737400, Int.ofNat 672374, Int.negSucc 360223,
    Int.negSucc 125199, Int.ofNat 460670, Int.negSucc 624877, Int.ofNat 512301, Int.negSucc 118104, Int.negSucc 185916, Int.ofNat 391331, Int.negSucc 383962,
    Int.ofNat 128738, Int.ofNat 38323, Int.negSucc 109154, Int.ofNat 97585, Int.negSucc 52913, Int.ofNat 14050, Int.ofNat 5772, Int.negSucc 10499,
    Int.ofNat 8326, Int.negSucc 4880, Int.ofNat 2355, Int.negSucc 978, Int.ofNat 357, Int.negSucc 117, Int.ofNat 34, Int.negSucc 9,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10277, Int.ofNat 8959, Int.negSucc 4347, Int.negSucc 23654, Int.ofNat 44008, Int.negSucc 87953, Int.ofNat 122615, Int.negSucc 179902,
    Int.ofNat 224802, Int.negSucc 288410, Int.ofNat 334680, Int.negSucc 390970, Int.ofNat 423522, Int.negSucc 452009, Int.ofNat 450998, Int.negSucc 428919,
    Int.ofNat 376649, Int.negSucc 290498, Int.ofNat 184392, Int.negSucc 46472, Int.negSucc 86788, Int.ofNat 226913, Int.negSucc 328853, Int.ofNat 395476,
    Int.negSucc 400115, Int.ofNat 336833, Int.negSucc 222302, Int.ofNat 53734, Int.ofNat 112732, Int.negSucc 262482, Int.ofNat 346431, Int.negSucc 338098,
    Int.ofNat 251485, Int.negSucc 82511, Int.negSucc 97301, Int.ofNat 242966, Int.negSucc 313341, Int.ofNat 255328, Int.negSucc 122794, Int.negSucc 57585,
    Int.ofNat 212808, Int.negSucc 249460, Int.ofNat 192459, Int.negSucc 45131, Int.negSucc 125873, Int.ofNat 191251, Int.negSucc 175396, Int.ofNat 75103,
    Int.ofNat 59633, Int.negSucc 103360, Int.ofNat 84235, Int.negSucc 43092, Int.ofNat 9757, Int.ofNat 6603, Int.negSucc 10086, Int.ofNat 7809,
    Int.negSucc 4566, Int.ofNat 2216, Int.negSucc 928, Int.ofNat 343, Int.negSucc 113, Int.ofNat 34, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p8 : List (List Int) := [
  [
    Int.negSucc 100284, Int.ofNat 195126, Int.negSucc 199229, Int.ofNat 192572, Int.negSucc 193805, Int.ofNat 184750, Int.negSucc 180201, Int.ofNat 166506,
    Int.negSucc 152241, Int.ofNat 131209, Int.negSucc 103363, Int.ofNat 73133, Int.negSucc 30123, Int.negSucc 8194, Int.ofNat 62392, Int.negSucc 102201,
    Int.ofNat 154962, Int.negSucc 182976, Int.ofNat 213160, Int.negSucc 212386, Int.ofNat 197752, Int.negSucc 157018, Int.ofNat 90334, Int.negSucc 18227,
    Int.negSucc 75148, Int.ofNat 142452, Int.negSucc 204111, Int.ofNat 216941, Int.negSucc 190578, Int.ofNat 126367, Int.negSucc 18028, Int.negSucc 79714,
    Int.ofNat 175849, Int.negSucc 214541, Int.ofNat 190776, Int.negSucc 120468, Int.negSucc 7331, Int.ofNat 112771, Int.negSucc 184795, Int.ofNat 190490,
    Int.negSucc 104736, Int.negSucc 2422, Int.ofNat 113911, Int.negSucc 179267, Int.ofNat 143923, Int.negSucc 74759, Int.negSucc 21289, Int.ofNat 96221,
    Int.negSucc 94071, Int.ofNat 69954, Int.negSucc 33215, Int.ofNat 5583, Int.ofNat 7294, Int.negSucc 9537, Int.ofNat 7179, Int.negSucc 4177,
    Int.ofNat 2034, Int.negSucc 859, Int.ofNat 321, Int.negSucc 107, Int.ofNat 32, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83130, Int.negSucc 156602, Int.ofNat 158742, Int.negSucc 141608, Int.ofNat 135180, Int.negSucc 109851, Int.ofNat 93082, Int.negSucc 58866,
    Int.ofNat 30197, Int.ofNat 12188, Int.negSucc 52393, Int.ofNat 98939, Int.negSucc 146058, Int.ofNat 187698, Int.negSucc 230779, Int.ofNat 253234,
    Int.negSucc 275179, Int.ofNat 262582, Int.negSucc 245278, Int.ofNat 189093, Int.negSucc 124867, Int.ofNat 35976, Int.ofNat 58350, Int.negSucc 142950,
    Int.ofNat 221103, Int.negSucc 249994, Int.ofNat 255684, Int.negSucc 198663, Int.ofNat 111641, Int.ofNat 346, Int.negSucc 123078, Int.ofNat 199636,
    Int.negSucc 245887, Int.ofNat 210624, Int.negSucc 120439, Int.ofNat 5084, Int.ofNat 130005, Int.negSucc 194044, Int.ofNat 203286, Int.negSucc 137407,
    Int.ofNat 4162, Int.ofNat 98574, Int.negSucc 171153, Int.ofNat 169226, Int.negSucc 72554, Int.negSucc 7702, Int.ofNat 83121, Int.negSucc 108654,
    Int.ofNat 55509, Int.negSucc 23876, Int.ofNat 1841, Int.ofNat 7744, Int.negSucc 8852, Int.ofNat 6464, Int.negSucc 3733, Int.ofNat 1822,
    Int.negSucc 775, Int.ofNat 292, Int.negSucc 99, Int.ofNat 30, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 34080, Int.ofNat 62047, Int.negSucc 62557, Int.ofNat 50831, Int.negSucc 45394, Int.ofNat 27863, Int.negSucc 16006, Int.negSucc 7152,
    Int.ofNat 25407, Int.negSucc 52732, Int.ofNat 75851, Int.negSucc 103506, Int.ofNat 127285, Int.negSucc 148341, Int.ofNat 165311, Int.negSucc 170434,
    Int.ofNat 170986, Int.negSucc 151741, Int.ofNat 128172, Int.negSucc 83208, Int.ofNat 36486, Int.ofNat 21844, Int.negSucc 76007, Int.ofNat 120769,
    Int.negSucc 153521, Int.ofNat 155073, Int.negSucc 140016, Int.ofNat 90045, Int.negSucc 28792, Int.negSucc 40650, Int.ofNat 104579, Int.negSucc 134839,
    Int.ofNat 141554, Int.negSucc 100841, Int.ofNat 36180, Int.ofNat 34103, Int.negSucc 102151, Int.ofNat 119985, Int.negSucc 104926, Int.ofNat 50177,
    Int.ofNat 29688, Int.negSucc 78059, Int.ofNat 101506, Int.negSucc 79364, Int.ofNat 12939, Int.ofNat 29096, Int.negSucc 59932, Int.ofNat 57211,
    Int.negSucc 15564, Int.negSucc 1238, Int.ofNat 7891, Int.negSucc 8046, Int.ofNat 5694, Int.negSucc 3259, Int.ofNat 1591, Int.negSucc 680,
    Int.ofNat 259, Int.negSucc 88, Int.ofNat 27, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2223, Int.negSucc 2679, Int.ofNat 2404, Int.ofNat 1429, Int.negSucc 3702, Int.ofNat 9554, Int.negSucc 13678, Int.ofNat 21236,
    Int.negSucc 26756, Int.ofNat 35153, Int.negSucc 41034, Int.ofNat 48564, Int.negSucc 52986, Int.ofNat 57060, Int.negSucc 57556, Int.ofNat 55243,
    Int.negSucc 49490, Int.ofNat 38944, Int.negSucc 26320, Int.ofNat 8872, Int.ofNat 7742, Int.negSucc 26043, Int.ofNat 39705, Int.negSucc 49276,
    Int.ofNat 51579, Int.negSucc 44796, Int.ofNat 31995, Int.negSucc 11049, Int.negSucc 9918, Int.ofNat 30012, Int.negSucc 42845, Int.ofNat 43886,
    Int.negSucc 35738, Int.ofNat 15439, Int.ofNat 7192, Int.negSucc 27035, Int.ofNat 39374, Int.negSucc 34608, Int.ofNat 20670, Int.ofNat 1647,
    Int.negSucc 23379, Int.ofNat 30463, Int.negSucc 27273, Int.ofNat 11011, Int.ofNat 11210, Int.negSucc 20215, Int.ofNat 22035, Int.negSucc 12611,
    Int.negSucc 3525, Int.ofNat 7716, Int.negSucc 7144, Int.ofNat 4902, Int.negSucc 2776, Int.ofNat 1354, Int.negSucc 582, Int.ofNat 223,
    Int.negSucc 77, Int.ofNat 24, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8154, Int.negSucc 15785, Int.ofNat 16217, Int.negSucc 15621, Int.ofNat 15823, Int.negSucc 15069, Int.ofNat 14785, Int.negSucc 13697,
    Int.ofNat 12584, Int.negSucc 10943, Int.ofNat 8653, Int.negSucc 6295, Int.ofNat 2670, Int.ofNat 339, Int.negSucc 4990, Int.ofNat 8151,
    Int.negSucc 12771, Int.ofNat 15032, Int.negSucc 17801, Int.ofNat 17781, Int.negSucc 16731, Int.ofNat 13473, Int.negSucc 7874, Int.ofNat 1994,
    Int.ofNat 6081, Int.negSucc 11690, Int.ofNat 17220, Int.negSucc 18448, Int.ofNat 16412, Int.negSucc 11218, Int.ofNat 1880, Int.ofNat 6368,
    Int.negSucc 14960, Int.ofNat 18575, Int.negSucc 16830, Int.ofNat 11221, Int.negSucc 98, Int.negSucc 9051, Int.ofNat 15691, Int.negSucc 16817,
    Int.ofNat 9614, Int.negSucc 588, Int.negSucc 9330, Int.ofNat 15761, Int.negSucc 13199, Int.ofNat 7955, Int.ofNat 43, Int.negSucc 6949,
    Int.ofNat 7247, Int.negSucc 6186, Int.ofNat 4119, Int.negSucc 2307, Int.ofNat 1124, Int.negSucc 485, Int.ofNat 187, Int.negSucc 65,
    Int.ofNat 20, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7610, Int.ofNat 14194, Int.negSucc 14517, Int.ofNat 12800, Int.negSucc 12314, Int.ofNat 9850, Int.negSucc 8379, Int.ofNat 5117,
    Int.negSucc 2501, Int.negSucc 1479, Int.ofNat 5224, Int.negSucc 9539, Int.ofNat 14003, Int.negSucc 17804, Int.ofNat 21973, Int.negSucc 23941,
    Int.ofNat 26194, Int.negSucc 24872, Int.ofNat 23442, Int.negSucc 18059, Int.ofNat 12103, Int.negSucc 3687, Int.negSucc 5338, Int.ofNat 13334,
    Int.negSucc 21089, Int.ofNat 23853, Int.negSucc 24815, Int.ofNat 19468, Int.negSucc 11322, Int.ofNat 668, Int.ofNat 11447, Int.negSucc 18955,
    Int.ofNat 24083, Int.negSucc 21067, Int.ofNat 12676, Int.negSucc 1747, Int.negSucc 11863, Int.ofNat 18437, Int.negSucc 20145, Int.ofNat 14405,
    Int.negSucc 1428, Int.negSucc 8616, Int.ofNat 16507, Int.negSucc 17357, Int.ofNat 8388, Int.negSucc 1249, Int.negSucc 6398, Int.ofNat 9748,
    Int.negSucc 5214, Int.ofNat 3375, Int.negSucc 1869, Int.ofNat 908, Int.negSucc 393, Int.ofNat 153, Int.negSucc 54, Int.ofNat 17,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4493, Int.negSucc 8217, Int.ofNat 8396, Int.negSucc 7043, Int.ofNat 6575, Int.negSucc 4612, Int.ofNat 3411, Int.negSucc 840,
    Int.negSucc 1145, Int.ofNat 4195, Int.negSucc 6862, Int.ofNat 10012, Int.negSucc 12962, Int.ofNat 15489, Int.negSucc 17920, Int.ofNat 18802,
    Int.negSucc 19575, Int.ofNat 17819, Int.negSucc 15861, Int.ofNat 11155, Int.negSucc 6234, Int.negSucc 273, Int.ofNat 6707, Int.negSucc 12164,
    Int.ofNat 16863, Int.negSucc 17821, Int.ofNat 17255, Int.negSucc 12266, Int.ofNat 5687, Int.ofNat 2279, Int.negSucc 10477, Int.ofNat 14916,
    Int.negSucc 17225, Int.ofNat 13674, Int.negSucc 6810, Int.negSucc 1286, Int.ofNat 10359, Int.negSucc 13768, Int.ofNat 13609, Int.negSucc 8337,
    Int.negSucc 1161, Int.ofNat 7619, Int.negSucc 12032, Int.ofNat 11186, Int.negSucc 4030, Int.negSucc 798, Int.ofNat 5466, Int.negSucc 6683,
    Int.ofNat 2694, Int.negSucc 1475, Int.ofNat 715, Int.negSucc 310, Int.ofNat 121, Int.negSucc 43, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2088, Int.ofNat 3759, Int.negSucc 3841, Int.ofNat 3091, Int.negSucc 2813, Int.ofNat 1721, Int.negSucc 1048, Int.negSucc 372,
    Int.ofNat 1448, Int.negSucc 3110, Int.ofNat 4510, Int.negSucc 6184, Int.ofNat 7667, Int.negSucc 8940, Int.ofNat 10063, Int.negSucc 10376,
    Int.ofNat 10546, Int.negSucc 9390, Int.ofNat 8096, Int.negSucc 5375, Int.ofNat 2599, Int.ofNat 964, Int.negSucc 4346, Int.ofNat 7145,
    Int.negSucc 9385, Int.ofNat 9603, Int.negSucc 8958, Int.ofNat 6003, Int.negSucc 2329, Int.negSucc 1964, Int.ofNat 6158, Int.negSucc 8239,
    Int.ofNat 9087, Int.negSucc 6830, Int.ofNat 2976, Int.ofNat 1367, Int.negSucc 5975, Int.ofNat 7415, Int.negSucc 6962, Int.ofNat 3865,
    Int.ofNat 1204, Int.negSucc 4405, Int.ofNat 6406, Int.negSucc 5571, Int.ofNat 1599, Int.ofNat 853, Int.negSucc 3102, Int.ofNat 3431,
    Int.negSucc 1133, Int.ofNat 548, Int.negSucc 238, Int.ofNat 94, Int.negSucc 33, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p9 : List (List Int) := [
  [
    Int.ofNat 818, Int.negSucc 1453, Int.ofNat 1485, Int.negSucc 1149, Int.ofNat 1020, Int.negSucc 530, Int.ofNat 227, Int.ofNat 407,
    Int.negSucc 881, Int.ofNat 1617, Int.negSucc 2220, Int.ofNat 2949, Int.negSucc 3569, Int.ofNat 4102, Int.negSucc 4541, Int.ofNat 4631,
    Int.negSucc 4635, Int.ofNat 4065, Int.negSucc 3428, Int.ofNat 2178, Int.negSucc 922, Int.negSucc 660, Int.ofNat 2121, Int.negSucc 3310,
    Int.ofNat 4211, Int.negSucc 4221, Int.ofNat 3841, Int.negSucc 2466, Int.ofNat 814, Int.ofNat 1073, Int.negSucc 2853, Int.ofNat 3679,
    Int.negSucc 3940, Int.ofNat 2851, Int.negSucc 1114, Int.negSucc 789, Int.ofNat 2736, Int.negSucc 3257, Int.ofNat 2956, Int.negSucc 1524,
    Int.negSucc 690, Int.ofNat 2018, Int.negSucc 2794, Int.ofNat 2322, Int.negSucc 545, Int.negSucc 486, Int.ofNat 1402, Int.negSucc 1457,
    Int.ofNat 408, Int.negSucc 178, Int.ofNat 70, Int.negSucc 25, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 280, Int.ofNat 490, Int.negSucc 501, Int.ofNat 373, Int.negSucc 322, Int.ofNat 135, Int.negSucc 19, Int.negSucc 222,
    Int.ofNat 401, Int.negSucc 679, Int.ofNat 903, Int.negSucc 1175, Int.ofNat 1400, Int.negSucc 1593, Int.ofNat 1743, Int.negSucc 1763,
    Int.ofNat 1744, Int.negSucc 1513, Int.ofNat 1254, Int.negSucc 768, Int.ofNat 286, Int.ofNat 314, Int.negSucc 857, Int.ofNat 1293,
    Int.negSucc 1609, Int.ofNat 1589, Int.negSucc 1419, Int.ofNat 881, Int.negSucc 249, Int.negSucc 461, Int.ofNat 1114, Int.negSucc 1401,
    Int.ofNat 1469, Int.negSucc 1032, Int.ofNat 366, Int.ofNat 348, Int.negSucc 1060, Int.ofNat 1225, Int.negSucc 1085, Int.ofNat 526,
    Int.ofNat 303, Int.negSucc 781, Int.ofNat 1046, Int.negSucc 840, Int.ofNat 163, Int.ofNat 211, Int.negSucc 537, Int.ofNat 534,
    Int.negSucc 129, Int.ofNat 51, Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85, Int.negSucc 147, Int.ofNat 150, Int.negSucc 107, Int.ofNat 90, Int.negSucc 27, Int.negSucc 10, Int.ofNat 91,
    Int.negSucc 150, Int.ofNat 243, Int.negSucc 316, Int.ofNat 406, Int.negSucc 478, Int.ofNat 540, Int.negSucc 585, Int.ofNat 588,
    Int.negSucc 577, Int.ofNat 496, Int.negSucc 405, Int.ofNat 241, Int.negSucc 78, Int.negSucc 120, Int.ofNat 299, Int.negSucc 440,
    Int.ofNat 538, Int.negSucc 526, Int.ofNat 462, Int.negSucc 279, Int.ofNat 67, Int.ofNat 167, Int.negSucc 379, Int.ofNat 467,
    Int.negSucc 482, Int.ofNat 331, Int.negSucc 107, Int.negSucc 128, Int.ofNat 358, Int.negSucc 405, Int.ofNat 351, Int.negSucc 162,
    Int.negSucc 111, Int.ofNat 263, Int.negSucc 344, Int.ofNat 269, Int.negSucc 43, Int.negSucc 77, Int.ofNat 179, Int.negSucc 172,
    Int.ofNat 36, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23, Int.ofNat 39, Int.negSucc 40, Int.ofNat 28, Int.negSucc 22, Int.ofNat 4, Int.ofNat 7, Int.negSucc 31,
    Int.ofNat 49, Int.negSucc 76, Int.ofNat 97, Int.negSucc 124, Int.ofNat 144, Int.negSucc 162, Int.ofNat 175, Int.negSucc 175,
    Int.ofNat 170, Int.negSucc 145, Int.ofNat 117, Int.negSucc 68, Int.ofNat 19, Int.ofNat 39, Int.negSucc 92, Int.ofNat 133,
    Int.negSucc 160, Int.ofNat 155, Int.negSucc 135, Int.ofNat 79, Int.negSucc 16, Int.negSucc 52, Int.ofNat 114, Int.negSucc 139,
    Int.ofNat 141, Int.negSucc 95, Int.ofNat 28, Int.ofNat 40, Int.negSucc 107, Int.ofNat 119, Int.negSucc 102, Int.ofNat 45,
    Int.ofNat 35, Int.negSucc 79, Int.ofNat 101, Int.negSucc 77, Int.ofNat 10, Int.ofNat 24, Int.negSucc 53, Int.ofNat 50,
    Int.negSucc 9, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5, Int.negSucc 9, Int.ofNat 10, Int.negSucc 6, Int.ofNat 5, Int.negSucc 0, Int.negSucc 2, Int.ofNat 9,
    Int.negSucc 14, Int.ofNat 21, Int.negSucc 27, Int.ofNat 34, Int.negSucc 39, Int.ofNat 44, Int.negSucc 47, Int.ofNat 47,
    Int.negSucc 45, Int.ofNat 38, Int.negSucc 30, Int.ofNat 17, Int.negSucc 4, Int.negSucc 11, Int.ofNat 25, Int.negSucc 36,
    Int.ofNat 43, Int.negSucc 41, Int.ofNat 35, Int.negSucc 20, Int.ofNat 3, Int.ofNat 14, Int.negSucc 31, Int.ofNat 37,
    Int.negSucc 37, Int.ofNat 24, Int.negSucc 6, Int.negSucc 11, Int.ofNat 29, Int.negSucc 31, Int.ofNat 26, Int.negSucc 11,
    Int.negSucc 9, Int.ofNat 21, Int.negSucc 26, Int.ofNat 20, Int.negSucc 2, Int.negSucc 6, Int.ofNat 14, Int.negSucc 13,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 5, Int.ofNat 6, Int.negSucc 8, Int.ofNat 9, Int.negSucc 10, Int.ofNat 11, Int.negSucc 11,
    Int.ofNat 11, Int.negSucc 9, Int.ofNat 7, Int.negSucc 4, Int.ofNat 0, Int.ofNat 2, Int.negSucc 6, Int.ofNat 8,
    Int.negSucc 10, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 7, Int.negSucc 9,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 1, Int.ofNat 2, Int.negSucc 7, Int.ofNat 7, Int.negSucc 6, Int.ofNat 2,
    Int.ofNat 2, Int.negSucc 5, Int.ofNat 6, Int.negSucc 4, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LHB_bxc4_M : List (List Int) := st_LHB_bxc4_p0 ++ st_LHB_bxc4_p1 ++ st_LHB_bxc4_p2 ++ st_LHB_bxc4_p3 ++ st_LHB_bxc4_p4 ++ st_LHB_bxc4_p5 ++ st_LHB_bxc4_p6 ++ st_LHB_bxc4_p7 ++ st_LHB_bxc4_p8 ++ st_LHB_bxc4_p9
def st_LHB_bxc4 : List (List Int) × Nat := (st_LHB_bxc4_M, 153967235569)
private def bx_LHB_4_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 130932598488041627, Int.negSucc 180008507001247646, Int.negSucc 21072930746112198, Int.ofNat 234271617154832361, Int.negSucc 352099254305354737, Int.ofNat 325787371301121152, Int.negSucc 186200986027785771, Int.ofNat 17715990432411092,
    Int.ofNat 94261360549385848, Int.negSucc 108175802364674330, Int.ofNat 39275752959425352, Int.ofNat 60604870772000795, Int.negSucc 138014230084675818, Int.ofNat 164721250992496674, Int.negSucc 143874921909714890, Int.ofNat 98176847979670214,
    Int.negSucc 52183737799501060, Int.ofNat 20267350507140684, Int.negSucc 4531526083476214, Int.negSucc 255195476145939, Int.ofNat 431305406434449, Int.ofNat 106631825120660, Int.negSucc 190951647082153, Int.ofNat 25135364744114,
    Int.ofNat 58732619769990, Int.negSucc 24240199272236, Int.negSucc 13508598090434, Int.negSucc 1809410219635, Int.ofNat 33742399619532, Int.negSucc 34078682986397, Int.ofNat 2609851007065, Int.ofNat 26935743034342,
    Int.negSucc 30421523727762, Int.ofNat 12535374430604, Int.ofNat 6171192659761, Int.negSucc 12619720665572, Int.ofNat 8674363685474, Int.negSucc 2956892529714, Int.ofNat 623760269369, Int.ofNat 139110185960,
    Int.negSucc 2287393375478, Int.ofNat 4975204811671, Int.negSucc 4937263942855, Int.ofNat 614767241500, Int.ofNat 4800652799767, Int.negSucc 6092981893880, Int.ofNat 2002368359344, Int.ofNat 3507626301450,
    Int.negSucc 5382629613418, Int.ofNat 2096724744157, Int.ofNat 2741882292986, Int.negSucc 4142958555327, Int.ofNat 1375052935067, Int.ofNat 2089381757353, Int.negSucc 2945246474561, Int.ofNat 819327255653,
    Int.ofNat 1782183416680, Int.negSucc 2106702553546, Int.ofNat 166509449533, Int.ofNat 1559386738442, Int.negSucc 1228781416342, Int.negSucc 341382969902, Int.ofNat 1108318453396, Int.negSucc 505260390207,
    Int.negSucc 363843864307, Int.ofNat 583174815776, Int.negSucc 234816100399, Int.negSucc 192447257802, Int.ofNat 354883785328, Int.negSucc 213408272045, Int.ofNat 13918725864, Int.ofNat 95541955719,
    Int.negSucc 131811060812, Int.ofNat 98916456025, Int.negSucc 60118067598, Int.ofNat 31157295604, Int.negSucc 12611936528, Int.ofNat 5284066505, Int.negSucc 1538712891, Int.ofNat 553373444
],
  [
    Int.negSucc 180008507001247646, Int.ofNat 211108517642952319, Int.ofNat 151899935423113949, Int.negSucc 528174885162330687, Int.ofNat 718317255325992652, Int.negSucc 636179700390527380, Int.ofNat 346935326103959812, Int.negSucc 15127882418542625,
    Int.negSucc 196750804757126561, Int.ofNat 213538335249242882, Int.negSucc 70189200950210918, Int.negSucc 129307492542484318, Int.ofNat 280446816839923459, Int.negSucc 329734181732329023, Int.ofNat 285404770998840400, Int.negSucc 193299207597943799,
    Int.ofNat 101920309716204110, Int.negSucc 39119282060381324, Int.ofNat 8483835195097289, Int.ofNat 645059323336539, Int.negSucc 854562109131972, Int.negSucc 228143702764383, Int.ofNat 380250115472208, Int.negSucc 44920571408700,
    Int.negSucc 118430693803283, Int.ofNat 46979723070326, Int.ofNat 27492120251829, Int.ofNat 4503352886745, Int.negSucc 68135881059413, Int.ofNat 67704431384499, Int.negSucc 4300852419033, Int.negSucc 54373964651349,
    Int.ofNat 60614497377839, Int.negSucc 24585979277183, Int.negSucc 12631096155656, Int.ofNat 25206266691503, Int.negSucc 17184313625194, Int.ofNat 5862885533640, Int.negSucc 1272594735899, Int.negSucc 227821130646,
    Int.ofNat 4632299584941, Int.negSucc 10038208125358, Int.ofNat 9897208792329, Int.negSucc 1179870884691, Int.negSucc 9728768102691, Int.ofNat 12219119203635, Int.negSucc 3961990112790, Int.negSucc 7108191593736,
    Int.ofNat 10850667870705, Int.negSucc 4133971988434, Int.negSucc 5565408052463, Int.ofNat 8350761815305, Int.negSucc 2730415195919, Int.negSucc 4314931959638, Int.ofNat 5913355381081, Int.negSucc 1562529207234,
    Int.negSucc 3636446182689, Int.ofNat 4233829398000, Int.negSucc 202997873955, Int.negSucc 3160025823609, Int.ofNat 2314388212401, Int.ofNat 678327431952, Int.negSucc 2115856672243, Int.ofNat 1066025429509,
    Int.ofNat 692241414526, Int.negSucc 1237077421689, Int.ofNat 454958629003, Int.ofNat 436625002842, Int.negSucc 666229726961, Int.ofNat 430471829019, Int.negSucc 47604639379, Int.negSucc 217836712010,
    Int.ofNat 248357402590, Int.negSucc 201601919540, Int.ofNat 121344095658, Int.negSucc 59119537035, Int.ofNat 27238935949, Int.negSucc 9291867980, Int.ofNat 3585248606, Int.negSucc 893549698
],
  [
    Int.negSucc 21072930746112198, Int.ofNat 151899935423113949, Int.negSucc 411787562894865899, Int.ofNat 657349007610624291, Int.negSucc 731199712417758648, Int.ofNat 577298356757835737, Int.negSucc 268893335726907417, Int.negSucc 42237466401047296,
    Int.ofNat 217105998307244885, Int.negSucc 202289204306358033, Int.ofNat 44266923139677984, Int.ofNat 153085743161286534, Int.negSucc 292730684268505363, Int.ofNat 329823883074140806, Int.negSucc 278004488524116551, Int.ofNat 184121398540498009,
    Int.negSucc 94731230252904467, Int.ofNat 35038437807157439, Int.negSucc 6853922090079214, Int.negSucc 1001885547251314, Int.ofNat 818950661563853, Int.ofNat 272064232365329, Int.negSucc 373574970011776, Int.ofNat 28588955171904,
    Int.ofNat 121294418476606, Int.negSucc 42643485982268, Int.negSucc 28650902726391, Int.negSucc 7160598265612, Int.ofNat 69741980613984, Int.negSucc 65956158088643, Int.ofNat 1150422146268, Int.ofNat 55965529610520,
    Int.negSucc 59912172912583, Int.ofNat 22851185420800, Int.ofNat 13806863142131, Int.negSucc 25369533258845, Int.ofNat 16811411227674, Int.negSucc 5483738602961, Int.ofNat 1087238784415, Int.ofNat 429627918609,
    Int.negSucc 4820046425825, Int.ofNat 10078822043036, Int.negSucc 9663615094267, Int.ofNat 773116415675, Int.ofNat 9905828101542, Int.negSucc 12057813165763, Int.ofNat 3584577788310, Int.ofNat 7330415538720,
    Int.negSucc 10703296318392, Int.ofNat 3858427530699, Int.ofNat 5733459262048, Int.negSucc 8230329015428, Int.ofNat 2506534836001, Int.ofNat 4341853525592, Int.negSucc 5839522527782, Int.ofNat 1465021755601,
    Int.ofNat 3667873237025, Int.negSucc 4153169171852, Int.ofNat 205538636624, Int.ofNat 3161441037670, Int.negSucc 2393590278426, Int.negSucc 755392905127, Int.ofNat 2222890100301, Int.negSucc 965947794911,
    Int.negSucc 763673710664, Int.ofNat 1162699127160, Int.negSucc 444273073153, Int.negSucc 401628670172, Int.ofNat 709677082807, Int.negSucc 417850963112, Int.ofNat 18575901143, Int.ofNat 195252390903,
    Int.negSucc 263396638396, Int.ofNat 196093003736, Int.negSucc 118310697596, Int.ofNat 61059855745, Int.negSucc 24568245833, Int.ofNat 10260942267, Int.negSucc 2969755035, Int.ofNat 1065181608
],
  [
    Int.ofNat 234271617154832361, Int.negSucc 528174885162330687, Int.ofNat 657349007610624291, Int.negSucc 741116318177592519, Int.ofNat 678291929899598375, Int.negSucc 451257149714186887, Int.ofNat 140423385050998801, Int.ofNat 123729070162643746,
    Int.negSucc 236763739233454245, Int.ofNat 175129651878672459, Int.ofNat 885788543317994, Int.negSucc 190579784798517654, Int.ofNat 309903173492065838, Int.negSucc 327468613156269206, Int.ofNat 264590130351177143, Int.negSucc 168862773161782187,
    Int.ofNat 83284939624536539, Int.negSucc 28780775217696000, Int.ofNat 4479354822385205, Int.ofNat 1452730139298967, Int.negSucc 727167131170307, Int.negSucc 341717572438252, Int.ofNat 358115999363715, Int.negSucc 1888450670580,
    Int.negSucc 124366730566131, Int.ofNat 34984097374086, Int.ofNat 30221573153110, Int.ofNat 11791714615662, Int.negSucc 72335563903915, Int.ofNat 62973979076381, Int.ofNat 3827260094243, Int.negSucc 58313486913211,
    Int.ofNat 58544850865981, Int.negSucc 20118158910230, Int.negSucc 15467609019164, Int.ofNat 25377955153534, Int.negSucc 16079547255423, Int.ofNat 5012930266437, Int.negSucc 961364918974, Int.negSucc 530758833735,
    Int.ofNat 5114759291162, Int.negSucc 10274479767721, Int.ofNat 9454079952931, Int.negSucc 269664224421, Int.negSucc 10311992174574, Int.ofNat 11938174745269, Int.negSucc 3119023647377, Int.negSucc 7716186236574,
    Int.ofNat 10706001703705, Int.negSucc 3463084005559, Int.negSucc 6048958314308, Int.ofNat 8224215759382, Int.negSucc 2246869713572, Int.negSucc 4629877520536, Int.ofNat 5806806056267, Int.negSucc 1216805724877,
    Int.negSucc 3837095858670, Int.ofNat 4112343973424, Int.ofNat 49230064303, Int.negSucc 3248131888526, Int.ofNat 2183827080975, Int.ofNat 829687444370, Int.negSucc 2122648765462, Int.ofNat 971213879954,
    Int.ofNat 758761630841, Int.negSucc 1227249709766, Int.ofNat 407554756356, Int.ofNat 471071276155, Int.negSucc 666706853223, Int.ofNat 410439910710, Int.negSucc 30087400693, Int.negSucc 225779600448,
    Int.ofNat 248380752946, Int.negSucc 197626962258, Int.ofNat 117694551118, Int.negSucc 56619738321, Int.ofNat 25902122436, Int.negSucc 8730868219, Int.ofNat 3349459871, Int.negSucc 824115061
],
  [
    Int.negSucc 352099254305354737, Int.ofNat 718317255325992652, Int.negSucc 731199712417758648, Int.ofNat 678291929899598375, Int.negSucc 513805336070204424, Int.ofNat 254577229848675992, Int.ofNat 18599774211507900, Int.negSucc 203889091094384316,
    Int.ofNat 236381216450755652, Int.negSucc 123072695047433953, Int.negSucc 65445907863479049, Int.ofNat 237363211783672309, Int.negSucc 326952891357943251, Int.ofNat 319367026964704954, Int.negSucc 244017522811012190, Int.ofNat 147860360395169889,
    Int.negSucc 68465855638388307, Int.ofNat 21131569900895439, Int.negSucc 1815004530580053, Int.negSucc 1823967960970606, Int.ofNat 549783504803270, Int.ofNat 427104679584475, Int.negSucc 327234635225275, Int.negSucc 34343574818945,
    Int.ofNat 125903486982190, Int.negSucc 24092889535959, Int.negSucc 31326946890825, Int.negSucc 18555835716393, Int.ofNat 75225794663346, Int.negSucc 58077245261248, Int.negSucc 10978324452690, Int.ofNat 61260780330366,
    Int.negSucc 56331360912303, Int.ofNat 16122779976696, Int.ofNat 17821226147757, Int.negSucc 25421985107667, Int.ofNat 15114325820416, Int.negSucc 4257940035141, Int.ofNat 649579118612, Int.ofNat 897022088620,
    Int.negSucc 5550825495874, Int.ofNat 10396333310970, Int.negSucc 8948985412603, Int.negSucc 605911872290, Int.ofNat 10738180758567, Int.negSucc 11578281930617, Int.ofNat 2302771637320, Int.ofNat 8212863965385,
    Int.negSucc 10437477428953, Int.ofNat 2832613652045, Int.ofNat 6434697247944, Int.negSucc 8006676744797, Int.ofNat 1764952531391, Int.ofNat 4797721965395, Int.negSucc 5649907428024, Int.ofNat 938990742059,
    Int.ofNat 3953363399434, Int.negSucc 3948625702222, Int.negSucc 175175632096, Int.ofNat 3269979869026, Int.negSucc 2189699311781, Int.negSucc 967186799214, Int.ofNat 2229738153636, Int.negSucc 828737776039,
    Int.negSucc 866726691432, Int.ofNat 1146489579107, Int.negSucc 367076664702, Int.negSucc 449729936273, Int.ofNat 707002169625, Int.negSucc 390171856480, Int.negSucc 8690649334, Int.ofNat 207018650916,
    Int.negSucc 262223611805, Int.ofNat 190722337908, Int.negSucc 112594188518, Int.ofNat 57388158598, Int.negSucc 22677895697, Int.ofNat 9382267102, Int.negSucc 2665649144, Int.ofNat 948497194
],
  [
    Int.ofNat 325787371301121152, Int.negSucc 636179700390527380, Int.ofNat 577298356757835737, Int.negSucc 451257149714186887, Int.ofNat 254577229848675992, Int.negSucc 25333061488817028, Int.negSucc 165220828911041404, Int.ofNat 248175608585071033,
    Int.negSucc 196355541209979063, Int.ofNat 40984263294568147, Int.ofNat 145060151275760499, Int.negSucc 285673233341959182, Int.ofNat 337237778552410053, Int.negSucc 301950038218751956, Int.ofNat 215588225617024267, Int.negSucc 122048995249082485,
    Int.ofNat 51602742000967926, Int.negSucc 13098222015858764, Int.negSucc 621875813585026, Int.ofNat 1950580252011246, Int.negSucc 276952603059291, Int.negSucc 508768646729404, Int.ofNat 274216316744911, Int.ofNat 76918179278544,
    Int.negSucc 122658283018967, Int.ofNat 9827227954404, Int.ofNat 31073427586890, Int.ofNat 27577305957021, Int.negSucc 77981479553180, Int.ofNat 51083755750031, Int.ofNat 19738996839792, Int.negSucc 64165491617677,
    Int.ofNat 52902600821772, Int.negSucc 11129966539314, Int.negSucc 20355228440854, Int.ofNat 25068595116123, Int.negSucc 13727986691809, Int.ofNat 3449173866242, Int.negSucc 418737326999, Int.negSucc 1166697768554,
    Int.ofNat 6064690413397, Int.negSucc 10606007564475, Int.ofNat 8406247078335, Int.ofNat 1561700070570, Int.negSucc 11309480361695, Int.ofNat 11188360601158, Int.negSucc 1398054439029, Int.negSucc 8800462752853,
    Int.ofNat 10257647510926, Int.negSucc 2085763623772, Int.negSucc 6916101546055, Int.ofNat 7857961271809, Int.negSucc 1261915966634, Int.negSucc 5189489592945, Int.ofNat 5520974113798, Int.negSucc 518386028335,
    Int.negSucc 4186211318975, Int.ofNat 3822621936124, Int.ofNat 547064931286, Int.negSucc 3384709765115, Int.ofNat 1901349303092, Int.ofNat 1119486622430, Int.negSucc 2113716570418, Int.ofNat 774612937410,
    Int.ofNat 882213340537, Int.negSucc 1196502015813, Int.ofNat 310814179667, Int.ofNat 535195385667, Int.negSucc 663203436765, Int.ofNat 368950471929, Int.ofNat 4037771157, Int.negSucc 240063147629,
    Int.ofNat 247475402223, Int.negSucc 189428089749, Int.ofNat 110487298182, Int.negSucc 51824202704, Int.ofNat 23375496568, Int.negSucc 7691270996, Int.ofNat 2916958850, Int.negSucc 699174297
],
  [
    Int.negSucc 186200986027785771, Int.ofNat 346935326103959812, Int.negSucc 268893335726907417, Int.ofNat 140423385050998801, Int.ofNat 18599774211507900, Int.negSucc 165220828911041404, Int.ofNat 246523665939747951, Int.negSucc 226128171307911216,
    Int.ofNat 106886625644191348, Int.ofNat 66602689666865804, Int.negSucc 228774656181742714, Int.ofNat 324716678727603924, Int.negSucc 333734893389940240, Int.ofNat 272578737374171959, Int.negSucc 179767150321844522, Int.ofNat 93198532523151108,
    Int.negSucc 34418739003005894, Int.ofNat 5771388190732805, Int.ofNat 2365218321606060, Int.negSucc 1733198695042781, Int.negSucc 65053719881892, Int.ofNat 558335374775952, Int.negSucc 194123992950742, Int.negSucc 120620661724136,
    Int.ofNat 111926205456327, Int.ofNat 6653452585211, Int.negSucc 27913470351860, Int.negSucc 38751188890480, Int.ofNat 79423374983527, Int.negSucc 41228887262459, Int.negSucc 30186532347308, Int.ofNat 66609748714556,
    Int.negSucc 48044560118809, Int.ofNat 5023108876298, Int.ofNat 23144544038263, Int.negSucc 24475236286375, Int.ofNat 12111628424599, Int.negSucc 2459392823680, Int.ofNat 42227587718, Int.ofNat 1728230773286,
    Int.negSucc 6730739220364, Int.ofNat 10681889001816, Int.negSucc 7500448789383, Int.negSucc 2898438318805, Int.ofNat 11832119455224, Int.negSucc 10477012383654, Int.ofNat 130073446667, Int.ofNat 9452832257933,
    Int.negSucc 9738029603007, Int.ofNat 1080190278884, Int.ofNat 7429069737503, Int.negSucc 7452344825246, Int.ofNat 510389948241, Int.ofNat 5437617256002, Int.negSucc 5217397838708, Int.ofNat 56519339080,
    Int.ofNat 4340953396261, Int.negSucc 3533426031146, Int.negSucc 796497330479, Int.ofNat 3384749731043, Int.negSucc 1814349612819, Int.negSucc 1296290559338, Int.ofNat 2201925759683, Int.negSucc 590965560884,
    Int.negSucc 1020720047153, Int.ofNat 1102535797502, Int.negSucc 235887467620, Int.negSucc 522417818096, Int.ofNat 694778278909, Int.negSucc 341821044312, Int.negSucc 52191622160, Int.ofNat 224162146062,
    Int.negSucc 258707288341, Int.ofNat 181339591056, Int.negSucc 103296628582, Int.ofNat 51580705157, Int.negSucc 19774413348, Int.ofNat 8053790627, Int.negSucc 2217437817, Int.ofNat 778593329
],
  [
    Int.ofNat 17715990432411092, Int.negSucc 15127882418542625, Int.negSucc 42237466401047296, Int.ofNat 123729070162643746, Int.negSucc 203889091094384316, Int.ofNat 248175608585071033, Int.negSucc 226128171307911216, Int.ofNat 128486716903165373,
    Int.ofNat 23192604521103701, Int.negSucc 182789924589387894, Int.ofNat 299928544712203372, Int.negSucc 342924271819157832, Int.ofNat 311168807875694070, Int.negSucc 230888002956553932, Int.ofNat 138710994966586760, Int.negSucc 63909630721547034,
    Int.ofNat 18817562876311063, Int.negSucc 115648842466309, Int.negSucc 3123404775510221, Int.ofNat 1183125923120313, Int.ofNat 410507617886328, Int.negSucc 545645867606218, Int.ofNat 89046488608523, Int.ofNat 156757361471692,
    Int.negSucc 90839754441630, Int.negSucc 23734294239560, Int.ofNat 20595433400191, Int.ofNat 51429938253774, Int.negSucc 78512414918604, Int.ofNat 28405843888479, Int.ofNat 41306724035195, Int.negSucc 67621884089580,
    Int.ofNat 41355105852099, Int.ofNat 1813506943789, Int.negSucc 25560818763679, Int.ofNat 23177238153781, Int.negSucc 10058679448026, Int.ofNat 1491973730531, Int.ofNat 242466398837, Int.negSucc 2208692662105,
    Int.ofNat 7407739147677, Int.negSucc 10718647989209, Int.ofNat 6466200318246, Int.ofNat 4259267732609, Int.negSucc 12342922279629, Int.ofNat 9628087800017, Int.ofNat 1201490514220, Int.negSucc 10060220588982,
    Int.ofNat 9211067263545, Int.ofNat 16330173025, Int.negSucc 7940005758551, Int.ofNat 7043998943660, Int.ofNat 225387350432, Int.negSucc 5837918399014, Int.ofNat 4923074345251, Int.ofNat 524343197297,
    Int.negSucc 4570848322928, Int.ofNat 3281837649098, Int.ofNat 1262738285995, Int.negSucc 3488220166709, Int.ofNat 1433245274054, Int.ofNat 1514530101693, Int.negSucc 2045459312503, Int.ofNat 467694289140,
    Int.ofNat 1040979092886, Int.negSucc 1124055931548, Int.ofNat 163091123703, Int.ofNat 618538586849, Int.negSucc 647268427313, Int.ofNat 303996567488, Int.ofNat 52550616046, Int.negSucc 257515175757,
    Int.ofNat 243906855973, Int.negSucc 176654610865, Int.ofNat 99966307434, Int.negSucc 45142425486, Int.ofNat 19939161210, Int.negSucc 6323194980, Int.ofNat 2357328289, Int.negSucc 542680283
]
]

private def bx_LHB_4_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 94261360549385848, Int.negSucc 196750804757126561, Int.ofNat 217105998307244885, Int.negSucc 236763739233454245, Int.ofNat 236381216450755652, Int.negSucc 196355541209979063, Int.ofNat 106886625644191348, Int.ofNat 23192604521103701,
    Int.negSucc 165480435661792761, Int.ofNat 281841754259943326, Int.negSucc 340868699242581671, Int.ofNat 331869573468007096, Int.negSucc 268380403220087965, Int.ofNat 179716838115421869, Int.negSucc 96277964204341073, Int.ofNat 37248264214355783,
    Int.negSucc 6508871930908076, Int.negSucc 3263127901193605, Int.ofNat 2870297397111969, Int.negSucc 431230971159841, Int.negSucc 670123846636178, Int.ofNat 451181665016684, Int.ofNat 29367943574047, Int.negSucc 175368648739400,
    Int.ofNat 59282805873878, Int.ofNat 37855305180922, Int.negSucc 7676946219039, Int.negSucc 64445816232390, Int.ofNat 73667351392203, Int.negSucc 12307026135680, Int.negSucc 52593002208856, Int.ofNat 66620673640954,
    Int.negSucc 32855568330259, Int.negSucc 9171178163412, Int.ofNat 27542959287379, Int.negSucc 21374808423244, Int.ofNat 7895049231189, Int.negSucc 510527393192, Int.negSucc 639474116188, Int.ofNat 3014305369232,
    Int.negSucc 8219981402607, Int.ofNat 10521138469962, Int.negSucc 5004129502413, Int.negSucc 5960388509157, Int.ofNat 12686249920494, Int.negSucc 8370103726832, Int.negSucc 2865973482093, Int.ofNat 10645747944003,
    Int.negSucc 8268532616881, Int.negSucc 1369963009986, Int.ofNat 8412943365392, Int.negSucc 6331604594601, Int.negSucc 1223714309426, Int.ofNat 6058066481732, Int.negSucc 4392660224371, Int.negSucc 1151798091415,
    Int.ofNat 4685640202736, Int.negSucc 2817020658121, Int.negSucc 1613573273766, Int.ofNat 3404979373694, Int.negSucc 1230695414838, Int.negSucc 1695486167631, Int.ofNat 2083734619556, Int.negSucc 248027960285,
    Int.negSucc 1194817727540, Int.ofNat 1007994016205, Int.negSucc 51066836881, Int.negSucc 607082248799, Int.ofNat 662398953387, Int.negSucc 270824909478, Int.negSucc 108342796485, Int.ofNat 243028254224,
    Int.negSucc 250845844532, Int.ofNat 167537072702, Int.negSucc 90856286722, Int.ofNat 44111504843, Int.negSucc 16198957907, Int.ofNat 6455442179, Int.negSucc 1698673678, Int.ofNat 585467231
],
  [
    Int.negSucc 108175802364674330, Int.ofNat 213538335249242882, Int.negSucc 202289204306358033, Int.ofNat 175129651878672459, Int.negSucc 123072695047433953, Int.ofNat 40984263294568147, Int.ofNat 66602689666865804, Int.negSucc 182789924589387894,
    Int.ofNat 281841754259943326, Int.negSucc 338690603327866925, Int.ofNat 339950800078654388, Int.negSucc 290205511075526046, Int.ofNat 209733650973970585, Int.negSucc 124978809716094306, Int.ofNat 57300381308834711, Int.negSucc 16032781509049436,
    Int.negSucc 1438133181463631, Int.ofNat 4298077900131359, Int.negSucc 1864783917717437, Int.negSucc 307577758457854, Int.ofNat 763472672356938, Int.negSucc 279172804668989, Int.negSucc 138789989120961, Int.ofNat 167162530967286,
    Int.negSucc 19765103134856, Int.negSucc 45161414909294, Int.negSucc 10881834726981, Int.ofNat 75531952360809, Int.negSucc 63615617748116, Int.negSucc 6424598484226, Int.ofNat 62354110642298, Int.negSucc 62528352766072,
    Int.ofNat 22407142901007, Int.ofNat 16455574245035, Int.negSucc 28432261177757, Int.ofNat 18686287283795, Int.negSucc 5422172552459, Int.negSucc 353328614847, Int.ofNat 984536454084, Int.negSucc 3763668515730,
    Int.ofNat 8909105767823, Int.negSucc 10091164691611, Int.ofNat 3326861846033, Int.ofNat 7550501113615, Int.negSucc 12781052319206, Int.ofNat 6863248084002, Int.ofNat 4508595152627, Int.negSucc 10979805122563,
    Int.ofNat 7208448771213, Int.ofNat 2739836455845, Int.negSucc 8733868412089, Int.ofNat 5532366367218, Int.ofNat 2131490592945, Int.negSucc 6316249857874, Int.ofNat 3854946260340, Int.ofNat 1844823259422,
    Int.negSucc 4808737261029, Int.ofNat 2397737512045, Int.ofNat 2120945186935, Int.negSucc 3436304524821, Int.ofNat 753183201877, Int.ofNat 1949209450466, Int.negSucc 1858690511555, Int.ofNat 51370181572,
    Int.ofNat 1197981839947, Int.negSucc 983286591160, Int.negSucc 32675696297, Int.ofNat 703728531955, Int.negSucc 607708740335, Int.ofNat 214635205184, Int.ofNat 111276691898, Int.negSucc 273571857227,
    Int.ofNat 235518946915, Int.negSucc 159121508639, Int.ofNat 86623002800, Int.negSucc 37178977079, Int.ofNat 15975365140, Int.negSucc 4816671944, Int.ofNat 1755279576, Int.negSucc 382011178
],
  [
    Int.ofNat 39275752959425352, Int.negSucc 70189200950210918, Int.ofNat 44266923139677984, Int.ofNat 885788543317994, Int.negSucc 65445907863479049, Int.ofNat 145060151275760499, Int.negSucc 228774656181742714, Int.ofNat 299928544712203372,
    Int.negSucc 340868699242581671, Int.ofNat 339950800078654388, Int.negSucc 297232116215474880, Int.ofNat 225328269655083985, Int.negSucc 144460377200514160, Int.ofNat 74186112962635494, Int.negSucc 26241231785526513, Int.ofNat 2005155520176777,
    Int.ofNat 4927236486756120, Int.negSucc 3489001820386797, Int.ofNat 567469567817362, Int.ofNat 813732676770126, Int.negSucc 657341617431189, Int.ofNat 64497667240440, Int.ofNat 211959671788888, Int.negSucc 128793693353533,
    Int.negSucc 20338673829839, Int.ofNat 41053281807757, Int.ofNat 34101527066765, Int.negSucc 82023743906102, Int.ofNat 47324174334870, Int.ofNat 26787027502724, Int.negSucc 69424128493409, Int.ofNat 55023166877353,
    Int.negSucc 10641338858385, Int.negSucc 23036470184893, Int.ofNat 28133442150580, Int.negSucc 15457928491025, Int.ofNat 3135145256529, Int.ofNat 1047861284074, Int.negSucc 1447186197976, Int.ofNat 4843052133941,
    Int.negSucc 9643668042180, Int.ofNat 9295767852984, Int.negSucc 1223772544150, Int.negSucc 9331812404207, Int.ofNat 12545675437164, Int.negSucc 4912174232466, Int.negSucc 6357005631204, Int.ofNat 11162741190115,
    Int.negSucc 5696099820930, Int.negSucc 4298143717124, Int.ofNat 8915598749439, Int.negSucc 4414188299595, Int.negSucc 3274436348384, Int.ofNat 6350728764875, Int.negSucc 3032481371488, Int.negSucc 2569491758548,
    Int.ofNat 4774501421908, Int.negSucc 1722860271600, Int.negSucc 2518855658797, Int.ofNat 3196337714957, Int.negSucc 422868318545, Int.negSucc 2080844584367, Int.ofNat 1808241822459, Int.ofNat 188639518500,
    Int.negSucc 1340316336206, Int.ofNat 837595280417, Int.ofNat 178980679906, Int.negSucc 684325493521, Int.ofNat 597666013079, Int.negSucc 177044200926, Int.negSucc 171112275938, Int.ofNat 258777272465,
    Int.negSucc 236539550959, Int.ofNat 149180038496, Int.negSucc 76025438289, Int.ofNat 35633788324, Int.negSucc 12366579667, Int.ofNat 4793354256, Int.negSucc 1186982051, Int.ofNat 399472723
],
  [
    Int.ofNat 60604870772000795, Int.negSucc 129307492542484318, Int.ofNat 153085743161286534, Int.negSucc 190579784798517654, Int.ofNat 237363211783672309, Int.negSucc 285673233341959182, Int.ofNat 324716678727603924, Int.negSucc 342924271819157832,
    Int.ofNat 331869573468007096, Int.negSucc 290205511075526046, Int.ofNat 225328269655083985, Int.negSucc 151322111971016301, Int.ofNat 83781853730263510, Int.negSucc 34041005550719193, Int.ofNat 5742554564221342, Int.ofNat 4746197339138986,
    Int.negSucc 4871981519315865, Int.ofNat 1733509124285031, Int.ofNat 525624136258630, Int.negSucc 952215224378145, Int.ofNat 388855167592095, Int.ofNat 134780190197714, Int.negSucc 226649698481859, Int.ofNat 66163250263491,
    Int.ofNat 51004469849014, Int.negSucc 23385334550652, Int.negSucc 58219152309234, Int.ofNat 80429229126774, Int.negSucc 24754627959249, Int.negSucc 46682633942254, Int.ofNat 71766157100508, Int.negSucc 43566162561225,
    Int.negSucc 1986493680944, Int.ofNat 28205507884116, Int.negSucc 26203278326619, Int.ofNat 11543916742638, Int.negSucc 837230948265, Int.negSucc 1591796575524, Int.ofNat 1983270888260, Int.negSucc 5865330527064,
    Int.ofNat 10022284697583, Int.negSucc 8037531643311, Int.negSucc 1108276310441, Int.ofNat 10752698318572, Int.negSucc 11776589098356, Int.ofNat 2662652291031, Int.ofNat 8003141983623, Int.negSucc 10839186865057,
    Int.ofNat 3987431082205, Int.ofNat 5721815755920, Int.negSucc 8757077328583, Int.ofNat 3142163406861, Int.ofNat 4201666951497, Int.negSucc 6270597975441, Int.ofNat 2203053570817, Int.ofNat 3264274676403,
    Int.negSucc 4657553066931, Int.ofNat 1118201182097, Int.ofNat 2969082770825, Int.negSucc 3081052433252, Int.negSucc 126347181343, Int.ofNat 2314965211286, Int.negSucc 1492644688512, Int.negSucc 448400954723,
    Int.ofNat 1299381177747, Int.negSucc 749548588681, Int.negSucc 263269752954, Int.ofNat 766218880190, Int.negSucc 533108550247, Int.ofNat 103218061849, Int.ofNat 173536902383, Int.negSucc 282786966385,
    Int.ofNat 220297108864, Int.negSucc 137133274027, Int.ofNat 71278914939, Int.negSucc 28691129262, Int.ofNat 11917413289, Int.negSucc 3364776149, Int.ofNat 1191961431, Int.negSucc 240780962
],
  [
    Int.negSucc 138014230084675818, Int.ofNat 280446816839923459, Int.negSucc 292730684268505363, Int.ofNat 309903173492065838, Int.negSucc 326952891357943251, Int.ofNat 337237778552410053, Int.negSucc 333734893389940240, Int.ofNat 311168807875694070,
    Int.negSucc 268380403220087965, Int.ofNat 209733650973970585, Int.negSucc 144460377200514160, Int.ofNat 83781853730263510, Int.negSucc 36952696315241811, Int.ofNat 8152859822138275, Int.ofNat 4234427627933484, Int.negSucc 5778837607750507,
    Int.ofNat 2856013339044026, Int.ofNat 3566544984935, Int.negSucc 1073806423032355, Int.ofNat 734550642278974, Int.negSucc 59494139414467, Int.negSucc 257909643560202, Int.ofNat 177651201821776, Int.ofNat 3997430630797,
    Int.negSucc 61381775202988, Int.negSucc 7005111941872, Int.ofNat 78023073237984, Int.negSucc 68390048800552, Int.negSucc 2612629013676, Int.ofNat 63398359766770, Int.negSucc 68281422320365, Int.ofNat 28852871438773,
    Int.ofNat 14030172857200, Int.negSucc 31108731733452, Int.ofNat 22742927369513, Int.negSucc 7485742172113, Int.negSucc 878544924020, Int.ofNat 1886388857095, Int.negSucc 2684261815527, Int.ofNat 7110466285288,
    Int.negSucc 10241023349148, Int.ofNat 6309519777660, Int.ofNat 3697478160152, Int.negSucc 12060915675534, Int.ofNat 10523163930279, Int.negSucc 77128856871, Int.negSucc 9585706298964, Int.ofNat 10222893957868,
    Int.negSucc 1900870053622, Int.negSucc 7159155809342, Int.ofNat 8348075232646, Int.negSucc 1619165023499, Int.negSucc 5265597410025, Int.ofNat 5935922214168, Int.negSucc 1090192497964, Int.negSucc 3941613086098,
    Int.ofNat 4352951271241, Int.negSucc 251053355541, Int.negSucc 3315265827226, Int.ofNat 2619223656078, Int.ofNat 566401582953, Int.negSucc 2327226102054, Int.ofNat 1317967180102, Int.ofNat 676136098324,
    Int.negSucc 1392076085793, Int.ofNat 573146661375, Int.ofNat 431608591385, Int.negSucc 728627385614, Int.ofNat 490415880700, Int.negSucc 64390578043, Int.negSucc 231770208946, Int.ofNat 266021811497,
    Int.negSucc 214286903515, Int.ofNat 126725242152, Int.negSucc 59905660013, Int.ofNat 26927434748, Int.negSucc 8700923295, Int.ofNat 3261146848, Int.negSucc 746418627, Int.ofNat 244003272
],
  [
    Int.ofNat 164721250992496674, Int.negSucc 329734181732329023, Int.ofNat 329823883074140806, Int.negSucc 327468613156269206, Int.ofNat 319367026964704954, Int.negSucc 301950038218751956, Int.ofNat 272578737374171959, Int.negSucc 230888002956553932,
    Int.ofNat 179716838115421869, Int.negSucc 124978809716094306, Int.ofNat 74186112962635494, Int.negSucc 34041005550719193, Int.ofNat 8152859822138275, Int.ofNat 3977878089134926, Int.negSucc 6198900375683329, Int.ofNat 3643465908027419,
    Int.negSucc 535178404764283, Int.negSucc 1040481296004179, Int.ofNat 1012946867787990, Int.negSucc 311596939987899, Int.negSucc 206621003911410, Int.ofNat 270291813761282, Int.negSucc 83791294377677, Int.negSucc 58549607314646,
    Int.ofNat 45503198562679, Int.ofNat 43528992701014, Int.negSucc 86550661628625, Int.ofNat 44591139237146, Int.ofNat 31726118569603, Int.negSucc 73855927724332, Int.ofNat 57947961769309, Int.negSucc 11703609589264,
    Int.negSucc 24472094870529, Int.ofNat 31373782252230, Int.negSucc 17865752599088, Int.ofNat 3445126241997, Int.ofNat 2286812728137, Int.negSucc 2177434486283, Int.ofNat 3632979549794, Int.negSucc 8190487922024,
    Int.ofNat 9782000745295, Int.negSucc 3957970225954, Int.negSucc 6356972154211, Int.ofNat 12657540859072, Int.negSucc 8508283602357, Int.negSucc 2699713103433, Int.ofNat 10690104457033, Int.negSucc 8877101015183,
    Int.negSucc 358081359597, Int.ofNat 8231761540313, Int.negSucc 7427479539981, Int.negSucc 61053685532, Int.ofNat 5945148621728, Int.negSucc 5325223278370, Int.ofNat 8045726313, Int.ofNat 4451869680594,
    Int.negSucc 3866718838955, Int.negSucc 496160312316, Int.ofNat 3562933187022, Int.negSucc 2291560756606, Int.negSucc 1115637132970, Int.ofNat 2462814181217, Int.negSucc 911348778761, Int.negSucc 964599672036,
    Int.ofNat 1280070658319, Int.negSucc 412868340586, Int.negSucc 499955943316, Int.ofNat 776751529023, Int.negSucc 415890290087, Int.negSucc 22379518959, Int.ofNat 230179026304, Int.negSucc 279832041524,
    Int.ofNat 197081013973, Int.negSucc 111755535369, Int.ofNat 55095486711, Int.negSucc 20498371388, Int.ofNat 8180630989, Int.negSucc 2125113084, Int.ofNat 727785496, Int.negSucc 133423543
],
  [
    Int.negSucc 143874921909714890, Int.ofNat 285404770998840400, Int.negSucc 278004488524116551, Int.ofNat 264590130351177143, Int.negSucc 244017522811012190, Int.ofNat 215588225617024267, Int.negSucc 179767150321844522, Int.ofNat 138710994966586760,
    Int.negSucc 96277964204341073, Int.ofNat 57300381308834711, Int.negSucc 26241231785526513, Int.ofNat 5742554564221342, Int.ofNat 4234427627933484, Int.negSucc 6198900375683329, Int.ofNat 3923902031190800, Int.negSucc 870278566287334,
    Int.negSucc 949693764231648, Int.ofNat 1187427047524909, Int.negSucc 547389943687264, Int.negSucc 99890533094299, Int.ofNat 318733550522500, Int.negSucc 181872204325034, Int.negSucc 16664183359453, Int.ofNat 77076926640564,
    Int.negSucc 6089200194505, Int.negSucc 75673119241351, Int.ofNat 78554146506050, Int.negSucc 11441969445850, Int.negSucc 57605910102934, Int.ofNat 75152979132155, Int.negSucc 41348751128502, Int.negSucc 5710378119868,
    Int.ofNat 31530363292807, Int.negSucc 28506233262884, Int.ofNat 12064323600895, Int.negSucc 503622001, Int.negSucc 2908914075899, Int.ofNat 2359366389029, Int.negSucc 4741359043544, Int.ofNat 9160140017122,
    Int.negSucc 8865455097926, Int.ofNat 1192284468060, Int.ofNat 8840374448374, Int.negSucc 12711312159858, Int.ofNat 5985793441356, Int.ofNat 5469072138064, Int.negSucc 11331489839241, Int.ofNat 7167012774545,
    Int.ofNat 2732780221824, Int.negSucc 9034710428627, Int.ofNat 6191943273926, Int.ofNat 1789544115760, Int.negSucc 6581639808235, Int.ofNat 4479651692651, Int.ofNat 1263552103267, Int.negSucc 4857466528798,
    Int.ofNat 3204301451458, Int.ofNat 1443428685470, Int.negSucc 3717683168187, Int.ofNat 1588352229639, Int.ofNat 1596516152814, Int.negSucc 2283689239681, Int.ofNat 599315888291, Int.ofNat 1128333759944,
    Int.negSucc 1280005659092, Int.ofNat 217141341048, Int.ofNat 665927656611, Int.negSucc 712316139465, Int.ofNat 337640827409, Int.ofNat 57332626494, Int.negSucc 279582820279, Int.ofNat 259961612057,
    Int.negSucc 183939756570, Int.ofNat 101440148256, Int.negSucc 43873996070, Int.ofNat 18795526423, Int.negSucc 5558129112, Int.ofNat 2002874232, Int.negSucc 414470370, Int.ofNat 130914140
],
  [
    Int.ofNat 98176847979670214, Int.negSucc 193299207597943799, Int.ofNat 184121398540498009, Int.negSucc 168862773161782187, Int.ofNat 147860360395169889, Int.negSucc 122048995249082485, Int.ofNat 93198532523151108, Int.negSucc 63909630721547034,
    Int.ofNat 37248264214355783, Int.negSucc 16032781509049436, Int.ofNat 2005155520176777, Int.ofNat 4746197339138986, Int.negSucc 5778837607750507, Int.ofNat 3643465908027419, Int.negSucc 870278566287334, Int.negSucc 905223501033532,
    Int.ofNat 1265314007321430, Int.negSucc 709172267320569, Int.ofNat 11699860639716, Int.ofNat 326599318903506, Int.negSucc 264008173772924, Int.ofNat 46693324506645, Int.ofNat 80994516236794, Int.negSucc 52112661040330,
    Int.negSucc 43600994868438, Int.ofNat 90929266853326, Int.negSucc 51964657892586, Int.negSucc 26010371597141, Int.ofNat 75023592858605, Int.negSucc 66007644081503, Int.ofNat 20211728385031, Int.ofNat 21209538859069,
    Int.negSucc 34445281495598, Int.ofNat 23115462382934, Int.negSucc 6128099217548, Int.negSucc 2544168828720, Int.ofNat 3204539954649, Int.negSucc 2870792041608, Int.ofNat 6138527728565, Int.negSucc 9670932659495,
    Int.ofNat 6993251303123, Int.ofNat 2087922789855, Int.negSucc 10991504363517, Int.ofNat 11728142391671, Int.negSucc 2723615871200, Int.negSucc 8087312346286, Int.ofNat 11206868998571, Int.negSucc 4687743975716,
    Int.negSucc 5083583960522, Int.ofNat 9220093840913, Int.negSucc 4396688267552, Int.negSucc 3567527472792, Int.ofNat 6669408353968, Int.negSucc 3252908433823, Int.negSucc 2412688627395, Int.ofNat 4945878605588,
    Int.negSucc 2291495035388, Int.negSucc 2196296885563, Int.ofNat 3597914732166, Int.negSucc 1030564307554, Int.negSucc 2019113475811, Int.ofNat 2233948546736, Int.negSucc 140891972394, Int.negSucc 1382226682566,
    Int.ofNat 1080747316686, Int.ofNat 6255758180, Int.negSucc 697113590698, Int.ofNat 708154281130, Int.negSucc 257433191213, Int.negSucc 147613302548, Int.ofNat 270704823416, Int.negSucc 260972845863,
    Int.ofNat 166257396012, Int.negSucc 84893608698, Int.ofNat 39460017716, Int.negSucc 13346076222, Int.ofNat 5087247691, Int.negSucc 1189902404, Int.ofNat 391792659, Int.negSucc 63306394
]
]

private def bx_LHB_4_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 52183737799501060, Int.ofNat 101920309716204110, Int.negSucc 94731230252904467, Int.ofNat 83284939624536539, Int.negSucc 68465855638388307, Int.ofNat 51602742000967926, Int.negSucc 34418739003005894, Int.ofNat 18817562876311063,
    Int.negSucc 6508871930908076, Int.negSucc 1438133181463631, Int.ofNat 4927236486756120, Int.negSucc 4871981519315865, Int.ofNat 2856013339044026, Int.negSucc 535178404764283, Int.negSucc 949693764231648, Int.ofNat 1265314007321430,
    Int.negSucc 765895732625745, Int.ofNat 81296918099867, Int.ofNat 315753044832799, Int.negSucc 317554770788489, Int.ofNat 108804054724855, Int.ofNat 64558288539051, Int.negSucc 84031900777846, Int.negSucc 4181015384587,
    Int.ofNat 83312004739029, Int.negSucc 80691317055840, Int.ofNat 11088970476934, Int.ofNat 59107058749256, Int.negSucc 79033020362414, Int.ofNat 46802014749272, Int.ofNat 2259840341783, Int.negSucc 32157318384689,
    Int.ofNat 32423764944619, Int.negSucc 15634786772861, Int.ofNat 743898066342, Int.ofNat 3999198880369, Int.negSucc 3045007081269, Int.ofNat 3548820891968, Int.negSucc 7425625076920, Int.ofNat 9488879853490,
    Int.negSucc 4455884304419, Int.negSucc 5387504190466, Int.ofNat 12283310020452, Int.negSucc 9827165011375, Int.negSucc 769475219310, Int.ofNat 10112567094654, Int.negSucc 10222934935795, Int.ofNat 1967932042919,
    Int.ofNat 7078979539521, Int.negSucc 8824436236902, Int.ofNat 2355656879814, Int.ofNat 5044278416207, Int.negSucc 6490884316224, Int.ofNat 1909246886605, Int.ofNat 3540992947548, Int.negSucc 4824413730978,
    Int.ofNat 1291218730614, Int.ofNat 2993273361142, Int.negSucc 3416200604909, Int.ofNat 160294210661, Int.ofNat 2412644366387, Int.negSucc 1821831492939, Int.negSucc 275565215572, Int.ofNat 1419200257344,
    Int.negSucc 954580087042, Int.negSucc 193134252963, Int.ofNat 825450048191, Int.negSucc 613880229133, Int.ofNat 148868566304, Int.ofNat 172145238370, Int.negSucc 303874150990, Int.ofNat 237895254154,
    Int.negSucc 147256582161, Int.ofNat 75385892442, Int.negSucc 29371117866, Int.ofNat 11920972418, Int.negSucc 3158884279, Int.ofNat 1088175200, Int.negSucc 197817291, Int.ofNat 60050472
],
  [
    Int.ofNat 20267350507140684, Int.negSucc 39119282060381324, Int.ofNat 35038437807157439, Int.negSucc 28780775217696000, Int.ofNat 21131569900895439, Int.negSucc 13098222015858764, Int.ofNat 5771388190732805, Int.negSucc 115648842466309,
    Int.negSucc 3263127901193605, Int.ofNat 4298077900131359, Int.negSucc 3489001820386797, Int.ofNat 1733509124285031, Int.ofNat 3566544984935, Int.negSucc 1040481296004179, Int.ofNat 1187427047524909, Int.negSucc 709172267320569,
    Int.ofNat 81296918099867, Int.ofNat 308850111463943, Int.negSucc 342834973927712, Int.ofNat 152326485128395, Int.ofNat 41682273689108, Int.negSucc 100229308257317, Int.ofNat 31002295201421, Int.ofNat 64300490623583,
    Int.negSucc 94607862649273, Int.ofNat 44706524925585, Int.ofNat 34065111833627, Int.negSucc 79415995798237, Int.ofNat 67992139144329, Int.negSucc 21156410589532, Int.negSucc 21899915953081, Int.ofNat 36778016073436,
    Int.negSucc 26184015689685, Int.ofNat 7755526926799, Int.ofNat 3111423442795, Int.negSucc 4276239753343, Int.ofNat 3004371959804, Int.negSucc 4765113337025, Int.ofNat 8639605186049, Int.negSucc 8452577470776,
    Int.ofNat 1042697685540, Int.ofNat 8620291306878, Int.negSucc 12682803723863, Int.ofNat 6871292069899, Int.ofNat 4527195803719, Int.negSucc 11448542467703, Int.ofNat 8373952458837, Int.ofNat 1202269462688,
    Int.negSucc 8681040053796, Int.ofNat 7677784401009, Int.ofNat 41300421442, Int.negSucc 6342912946059, Int.ofNat 5704783267936, Int.negSucc 224417184381, Int.negSucc 4407847328901, Int.ofNat 4291398833388,
    Int.negSucc 57870151924, Int.negSucc 3517677751675, Int.ofNat 2816403242378, Int.ofNat 550139413475, Int.negSucc 2547680330105, Int.ofNat 1528844394091, Int.ofNat 695503318001, Int.negSucc 1554674903891,
    Int.ofNat 677663689109, Int.ofNat 444417022237, Int.negSucc 799112615224, Int.ofNat 546582583963, Int.negSucc 72486022389, Int.negSucc 252597121051, Int.ofNat 285733398453, Int.negSucc 225678745845,
    Int.ofNat 130144204520, Int.negSucc 59055698715, Int.ofNat 25737872846, Int.negSucc 7754133057, Int.ofNat 2806658803, Int.negSucc 574615757, Int.ofNat 180895279, Int.negSucc 24724212
],
  [
    Int.negSucc 4531526083476214, Int.ofNat 8483835195097289, Int.negSucc 6853922090079214, Int.ofNat 4479354822385205, Int.negSucc 1815004530580053, Int.negSucc 621875813585026, Int.ofNat 2365218321606060, Int.negSucc 3123404775510221,
    Int.ofNat 2870297397111969, Int.negSucc 1864783917717437, Int.ofNat 567469567817362, Int.ofNat 525624136258630, Int.negSucc 1073806423032355, Int.ofNat 1012946867787990, Int.negSucc 547389943687264, Int.ofNat 11699860639716,
    Int.ofNat 315753044832799, Int.negSucc 342834973927712, Int.ofNat 167925175515893, Int.ofNat 26486977079191, Int.negSucc 105868369653001, Int.ofNat 55912591668066, Int.ofNat 43104761993759, Int.negSucc 97023305969883,
    Int.ofNat 69432945702947, Int.ofNat 6806305592532, Int.negSucc 70068062304026, Int.ofNat 80468520389328, Int.negSucc 43661129342843, Int.negSucc 5893327894037, Int.ofNat 35089348784132, Int.negSucc 34506663401536,
    Int.ofNat 17005567585468, Int.negSucc 543196916735, Int.negSucc 5271985273729, Int.ofNat 3947202445773, Int.negSucc 3275864051342, Int.ofNat 6137982104026, Int.negSucc 9075280084125, Int.ofNat 6177407353269,
    Int.ofNat 2800084926083, Int.negSucc 11078565750463, Int.ofNat 11575381757865, Int.negSucc 3023211709772, Int.negSucc 7847593108839, Int.ofNat 11565786275477, Int.negSucc 5547634874563, Int.negSucc 4200895036118,
    Int.ofNat 9372391080176, Int.negSucc 5798318112839, Int.negSucc 2411380218189, Int.ofNat 6932106031705, Int.negSucc 4490606855676, Int.negSucc 1334427078418, Int.ofNat 4962638730920, Int.negSucc 3479875330821,
    Int.negSucc 1079393804137, Int.ofNat 3850512794531, Int.negSucc 2223909366848, Int.negSucc 1385289191579, Int.ofNat 2689944110895, Int.negSucc 917993427074, Int.negSucc 1121046313406, Int.ofNat 1414386389230,
    Int.negSucc 423571294164, Int.negSucc 579368055634, Int.ofNat 851765420150, Int.negSucc 429512287667, Int.negSucc 50926359949, Int.ofNat 260402197129, Int.negSucc 297336831297, Int.ofNat 200641503494,
    Int.negSucc 107915029366, Int.ofNat 51072089175, Int.negSucc 17585623052, Int.ofNat 6723230568, Int.negSucc 1552939620, Int.ofNat 508461175, Int.negSucc 77969134, Int.ofNat 22623218
],
  [
    Int.negSucc 255195476145939, Int.ofNat 645059323336539, Int.negSucc 1001885547251314, Int.ofNat 1452730139298967, Int.negSucc 1823967960970606, Int.ofNat 1950580252011246, Int.negSucc 1733198695042781, Int.ofNat 1183125923120313,
    Int.negSucc 431230971159841, Int.negSucc 307577758457854, Int.ofNat 813732676770126, Int.negSucc 952215224378145, Int.ofNat 734550642278974, Int.negSucc 311596939987899, Int.negSucc 99890533094299, Int.ofNat 326599318903506,
    Int.negSucc 317554770788489, Int.ofNat 152326485128395, Int.ofNat 26486977079191, Int.negSucc 107056873452662, Int.ofNat 68165326819095, Int.ofNat 27461947439905, Int.negSucc 94127075593265, Int.ofNat 84905156135122,
    Int.negSucc 16735653977461, Int.negSucc 55734200839436, Int.ofNat 85062029769870, Int.negSucc 61811373824115, Int.ofNat 12473808105022, Int.ofNat 27723196523762, Int.negSucc 39067917257581, Int.ofNat 26277756022599,
    Int.negSucc 7079565791984, Int.negSucc 4395865541853, Int.ofNat 5488693693535, Int.negSucc 3249663124686, Int.ofNat 4099761788931, Int.negSucc 7586450866487, Int.ofNat 8658280304111, Int.negSucc 2971639773757,
    Int.negSucc 6722490211138, Int.ofNat 12472860647660, Int.negSucc 9230509134996, Int.negSucc 1259255548721, Int.ofNat 10495422252230, Int.negSucc 10528559173992, Int.ofNat 2204381510822, Int.ofNat 6916321955993,
    Int.negSucc 9280073707567, Int.ofNat 3349052087324, Int.ofNat 4624253113478, Int.negSucc 7076757641643, Int.ofNat 2843291037509, Int.ofNat 2986119052575, Int.negSucc 5122996746369, Int.ofNat 2314006367369,
    Int.ofNat 2298326031224, Int.negSucc 3879103718846, Int.ofNat 1191499177723, Int.ofNat 2049281152447, Int.negSucc 2407491600753, Int.ofNat 404289842657, Int.ofNat 1372645845315, Int.negSucc 1355396326965,
    Int.ofNat 116920251491, Int.ofNat 797587189278, Int.negSucc 758242860323, Int.ofNat 304068374384, Int.ofNat 110138400056, Int.negSucc 316878113577, Int.ofNat 270366362947, Int.negSucc 177656317187,
    Int.ofNat 92751850940, Int.negSucc 36782694419, Int.ofNat 14950312645, Int.negSucc 3906289033, Int.ofNat 1334739736, Int.negSucc 229817462, Int.ofNat 68778828, Int.negSucc 7458550
],
  [
    Int.ofNat 431305406434449, Int.negSucc 854562109131972, Int.ofNat 818950661563853, Int.negSucc 727167131170307, Int.ofNat 549783504803270, Int.negSucc 276952603059291, Int.negSucc 65053719881892, Int.ofNat 410507617886328,
    Int.negSucc 670123846636178, Int.ofNat 763472672356938, Int.negSucc 657341617431189, Int.ofNat 388855167592095, Int.negSucc 59494139414467, Int.negSucc 206621003911410, Int.ofNat 318733550522500, Int.negSucc 264008173772924,
    Int.ofNat 108804054724855, Int.ofNat 41682273689108, Int.negSucc 105868369653001, Int.ofNat 68165326819095, Int.ofNat 21924510194937, Int.negSucc 90923391466926, Int.ofNat 92714805866900, Int.negSucc 33091262026393,
    Int.negSucc 41906545235244, Int.ofNat 84172545240504, Int.negSucc 74509073331292, Int.ofNat 29387919958509, Int.ofNat 17094471964645, Int.negSucc 39662044510915, Int.ofNat 34173903133395, Int.negSucc 14900899600041,
    Int.negSucc 1206895218425, Int.ofNat 6693073696139, Int.negSucc 4631460393547, Int.ofNat 3193210840417, Int.negSucc 5564724248403, Int.ofNat 8478842963172, Int.negSucc 6767874537760, Int.negSucc 1315788538775,
    Int.ofNat 10136222626257, Int.negSucc 12240818422494, Int.ofNat 5363233954740, Int.ofNat 5692897507839, Int.negSucc 11850246947024, Int.ofNat 8065124629104, Int.ofNat 1657859505213, Int.negSucc 8843547145680,
    Int.ofNat 7960346757161, Int.negSucc 406844447536, Int.negSucc 6373187915196, Int.ofNat 6268610356344, Int.negSucc 813786525096, Int.negSucc 4190266095280, Int.ofNat 4726154637978, Int.negSucc 916145644016,
    Int.negSucc 3180627583389, Int.ofNat 3481570510031, Int.negSucc 281852253838, Int.negSucc 2544286221936, Int.ofNat 2169030196128, Int.ofNat 259426433176, Int.negSucc 1660304978291, Int.ofNat 1035675495854,
    Int.ofNat 215595687221, Int.negSucc 835184965242, Int.ofNat 709691821923, Int.negSucc 183254915320, Int.negSucc 224426113938, Int.ofNat 304522940533, Int.negSucc 259548057991, Int.ofNat 153110859436,
    Int.negSucc 70740045580, Int.ofNat 30822373728, Int.negSucc 9144383832, Int.ofNat 3273952098, Int.negSucc 633821727, Int.ofNat 196081211, Int.negSucc 23804784, Int.ofNat 6564464
],
  [
    Int.ofNat 106631825120660, Int.negSucc 228143702764383, Int.ofNat 272064232365329, Int.negSucc 341717572438252, Int.ofNat 427104679584475, Int.negSucc 508768646729404, Int.ofNat 558335374775952, Int.negSucc 545645867606218,
    Int.ofNat 451181665016684, Int.negSucc 279172804668989, Int.ofNat 64497667240440, Int.ofNat 134780190197714, Int.negSucc 257909643560202, Int.ofNat 270291813761282, Int.negSucc 181872204325034, Int.ofNat 46693324506645,
    Int.ofNat 64558288539051, Int.negSucc 100229308257317, Int.ofNat 55912591668066, Int.ofNat 27461947439905, Int.negSucc 90923391466926, Int.ofNat 94881276651298, Int.negSucc 41552412465508, Int.negSucc 32156888301525,
    Int.ofNat 80984185411620, Int.negSucc 81816223316274, Int.ofNat 42920010322181, Int.ofNat 6043104172875, Int.negSucc 36847595087423, Int.ofNat 39502114571176, Int.negSucc 22560487316998, Int.ofNat 3451434505295,
    Int.ofNat 6416667518129, Int.negSucc 6471359587382, Int.ofNat 3429950837228, Int.negSucc 3782956756032, Int.ofNat 7036224079351, Int.negSucc 8236802374247, Int.ofNat 3503211092559, Int.ofNat 5697128002662,
    Int.negSucc 12185005152998, Int.ofNat 10144573490823, Int.negSucc 690644406265, Int.negSucc 9265525735588, Int.ofNat 11573707307351, Int.negSucc 4524956306331, Int.negSucc 5147214912997, Int.ofNat 9598231424907,
    Int.negSucc 5764780916674, Int.negSucc 2501370227924, Int.ofNat 7294435035030, Int.negSucc 4896600233761, Int.negSucc 1179353751577, Int.ofNat 5076662887698, Int.negSucc 3910359542197, Int.negSucc 561187167672,
    Int.ofNat 3868938943384, Int.negSucc 2861989568127, Int.negSucc 886382453989, Int.ofNat 2880088762606, Int.negSucc 1472920715716, Int.negSucc 851229886660, Int.ofNat 1623048768760, Int.negSucc 759872306167,
    Int.negSucc 467723642601, Int.ofNat 949616769187, Int.negSucc 560688299741, Int.ofNat 25227199499, Int.ofNat 253602475308, Int.negSucc 327058387215, Int.ofNat 227105768348, Int.negSucc 124470961578,
    Int.ofNat 58782827132, Int.negSucc 19907170652, Int.ofNat 7504793285, Int.negSucc 1636805805, Int.ofNat 524773713, Int.negSucc 71371502, Int.ofNat 20184790, Int.negSucc 1545924
],
  [
    Int.negSucc 190951647082153, Int.ofNat 380250115472208, Int.negSucc 373574970011776, Int.ofNat 358115999363715, Int.negSucc 327234635225275, Int.ofNat 274216316744911, Int.negSucc 194123992950742, Int.ofNat 89046488608523,
    Int.ofNat 29367943574047, Int.negSucc 138789989120961, Int.ofNat 211959671788888, Int.negSucc 226649698481859, Int.ofNat 177651201821776, Int.negSucc 83791294377677, Int.negSucc 16664183359453, Int.ofNat 80994516236794,
    Int.negSucc 84031900777846, Int.ofNat 31002295201421, Int.ofNat 43104761993759, Int.negSucc 94127075593265, Int.ofNat 92714805866900, Int.negSucc 41552412465508, Int.negSucc 28548897042613, Int.ofNat 78789979513593,
    Int.negSucc 85358463373149, Int.ofNat 52198638165376, Int.negSucc 3545770359286, Int.negSucc 32653550915628, Int.ofNat 42188729763371, Int.negSucc 29316207849573, Int.ofNat 8938427087278, Int.ofNat 4728785933431,
    Int.negSucc 7718728841745, Int.ofNat 4792435808293, Int.negSucc 2970976291831, Int.ofNat 5356974785690, Int.negSucc 8162800859028, Int.ofNat 6473619376075, Int.ofNat 932455407374, Int.negSucc 9763289594076,
    Int.ofNat 12471131507541, Int.negSucc 6353462918070, Int.negSucc 4341815658465, Int.ofNat 11682464623791, Int.negSucc 9587702446697, Int.ofNat 262027592941, Int.ofNat 8105401730344, Int.negSucc 9119480892003,
    Int.ofNat 2666771034047, Int.ofNat 5189962388908, Int.negSucc 7379184517648, Int.ofNat 2779403208917, Int.ofNat 3213877427800, Int.negSucc 5272362729299, Int.ofNat 2533657394222, Int.ofNat 2054131959569,
    Int.negSucc 4043428483560, Int.ofNat 1729609995209, Int.ofNat 1797176107289, Int.negSucc 2753054077805, Int.ofNat 863068668885, Int.ofNat 1325251993406, Int.negSucc 1629361281672, Int.ofNat 338751358734,
    Int.ofNat 776521790071, Int.negSucc 865219700626, Int.ofNat 415567867932, Int.ofNat 71970551485, Int.negSucc 333220192188, Int.ofNat 296458725371, Int.negSucc 198771830300, Int.ofNat 103325200767,
    Int.negSucc 40242273227, Int.ofNat 16071158512, Int.negSucc 3959550565, Int.ofNat 1319546618, Int.negSucc 201267512, Int.ofNat 58466050, Int.negSucc 5005590, Int.ofNat 1303983
],
  [
    Int.ofNat 25135364744114, Int.negSucc 44920571408700, Int.ofNat 28588955171904, Int.negSucc 1888450670580, Int.negSucc 34343574818945, Int.ofNat 76918179278544, Int.negSucc 120620661724136, Int.ofNat 156757361471692,
    Int.negSucc 175368648739400, Int.ofNat 167162530967286, Int.negSucc 128793693353533, Int.ofNat 66163250263491, Int.ofNat 3997430630797, Int.negSucc 58549607314646, Int.ofNat 77076926640564, Int.negSucc 52112661040330,
    Int.negSucc 4181015384587, Int.ofNat 64300490623583, Int.negSucc 97023305969883, Int.ofNat 84905156135122, Int.negSucc 33091262026393, Int.negSucc 32156888301525, Int.ofNat 78789979513593, Int.negSucc 86496473487255,
    Int.ofNat 56608789175754, Int.negSucc 9821053464075, Int.negSucc 28877995823283, Int.ofNat 43308252420967, Int.negSucc 34225396964094, Int.ofNat 14277747023795, Int.ofNat 2405841457205, Int.negSucc 8369772928205,
    Int.ofNat 6460426807096, Int.negSucc 3306191220773, Int.ofNat 3795240763779, Int.negSucc 7046389341128, Int.ofNat 7718617995697, Int.negSucc 2828812161791, Int.negSucc 5897104627001, Int.ofNat 12206124777115,
    Int.negSucc 10309600481195, Int.ofNat 1122992084672, Int.ofNat 8756746210900, Int.negSucc 11949467813288, Int.ofNat 5863488791926, Int.ofNat 4125005735777, Int.negSucc 9634023318840, Int.ofNat 7052489396853,
    Int.ofNat 793713920410, Int.negSucc 7011799251134, Int.ofNat 6233788995834, Int.negSucc 327044100430, Int.negSucc 4585870110054, Int.ofNat 4794307402062, Int.negSucc 925491335621, Int.negSucc 3192021518786,
    Int.ofNat 3741448171671, Int.negSucc 607721129553, Int.negSucc 2586703309271, Int.ofNat 2531777514387, Int.ofNat 22458177061, Int.negSucc 1750139049156, Int.ofNat 1273000156457, Int.ofNat 80277337933,
    Int.negSucc 881588694256, Int.ofNat 827447749386, Int.negSucc 248291549037, Int.negSucc 220643506808, Int.ofNat 326231002153, Int.negSucc 284190793570, Int.ofNat 166406660615, Int.negSucc 75349126992,
    Int.ofNat 32121869777, Int.negSucc 8972651493, Int.ofNat 3119178938, Int.negSucc 534376110, Int.ofNat 159724075, Int.negSucc 15296667, Int.ofNat 4062156, Int.negSucc 165187
]
]

private def bx_LHB_4_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 58732619769990, Int.negSucc 118430693803283, Int.ofNat 121294418476606, Int.negSucc 124366730566131, Int.ofNat 125903486982190, Int.negSucc 122658283018967, Int.ofNat 111926205456327, Int.negSucc 90839754441630,
    Int.ofNat 59282805873878, Int.negSucc 19765103134856, Int.negSucc 20338673829839, Int.ofNat 51004469849014, Int.negSucc 61381775202988, Int.ofNat 45503198562679, Int.negSucc 6089200194505, Int.negSucc 43600994868438,
    Int.ofNat 83312004739029, Int.negSucc 94607862649273, Int.ofNat 69432945702947, Int.negSucc 16735653977461, Int.negSucc 41906545235244, Int.ofNat 80984185411620, Int.negSucc 85358463373149, Int.ofNat 56608789175754,
    Int.negSucc 11877852517601, Int.negSucc 26449204033738, Int.ofNat 43453231000558, Int.negSucc 37208744480023, Int.ofNat 18342243187123, Int.negSucc 263846343024, Int.negSucc 8424671542588, Int.ofNat 7737026676899,
    Int.negSucc 4079279489528, Int.ofNat 2934881899314, Int.negSucc 5501110314424, Int.ofNat 7935194109522, Int.negSucc 5468237661119, Int.negSucc 1990208200197, Int.ofNat 10032548817765, Int.negSucc 12365530738857,
    Int.ofNat 6098330209387, Int.ofNat 4342292543348, Int.negSucc 11500543697825, Int.ofNat 10134908329921, Int.negSucc 1185136727867, Int.negSucc 7658923041450, Int.ofNat 9569143560882, Int.negSucc 4016545647263,
    Int.negSucc 4072367276446, Int.ofNat 7743467016148, Int.negSucc 4304197148324, Int.negSucc 2100050897659, Int.ofNat 5479090592364, Int.negSucc 3683896468696, Int.negSucc 867927146138, Int.ofNat 4005761208073,
    Int.negSucc 2982019395125, Int.negSucc 823854637451, Int.ofNat 3042149707473, Int.negSucc 1735923328895, Int.negSucc 778332680473, Int.ofNat 1796767821703, Int.negSucc 950335847752, Int.negSucc 447844570891,
    Int.ofNat 1045036156687, Int.negSucc 641129941548, Int.ofNat 50323945318, Int.ofNat 269194710850, Int.negSucc 354714127417, Int.ofNat 243183944859, Int.negSucc 130152425567, Int.ofNat 59824493876,
    Int.negSucc 19038676887, Int.ofNat 6933324412, Int.negSucc 1336843351, Int.ofNat 411980460, Int.negSucc 44177681, Int.ofNat 11969633, Int.negSucc 543743, Int.ofNat 132942
],
  [
    Int.negSucc 24240199272236, Int.ofNat 46979723070326, Int.negSucc 42643485982268, Int.ofNat 34984097374086, Int.negSucc 24092889535959, Int.ofNat 9827227954404, Int.ofNat 6653452585211, Int.negSucc 23734294239560,
    Int.ofNat 37855305180922, Int.negSucc 45161414909294, Int.ofNat 41053281807757, Int.negSucc 23385334550652, Int.negSucc 7005111941872, Int.ofNat 43528992701014, Int.negSucc 75673119241351, Int.ofNat 90929266853326,
    Int.negSucc 80691317055840, Int.ofNat 44706524925585, Int.ofNat 6806305592532, Int.negSucc 55734200839436, Int.ofNat 84172545240504, Int.negSucc 81816223316274, Int.ofNat 52198638165376, Int.negSucc 9821053464075,
    Int.negSucc 26449204033738, Int.ofNat 43296786713358, Int.negSucc 38809879312161, Int.ofNat 20987374364580, Int.negSucc 2558341418096, Int.negSucc 7874182407690, Int.ofNat 8806539873145, Int.negSucc 5005598435513,
    Int.ofNat 2858818223908, Int.negSucc 4340250002516, Int.ofNat 7324872912161, Int.negSucc 7023848093147, Int.ofNat 1101683122550, Int.ofNat 7225752040728, Int.negSucc 12449939914576, Int.ofNat 9785067171959,
    Int.negSucc 284906511871, Int.negSucc 9178787763451, Int.ofNat 12066812374656, Int.negSucc 6192031364939, Int.negSucc 3842237410640, Int.ofNat 9860621889777, Int.negSucc 7733652504482, Int.ofNat 86611522473,
    Int.ofNat 6673720252116, Int.negSucc 7125348576135, Int.ofNat 1508900397206, Int.ofNat 4276856012834, Int.negSucc 5316875758225, Int.ofNat 1920186161985, Int.ofNat 2492134298498, Int.negSucc 4114534500162,
    Int.ofNat 1671612809303, Int.ofNat 1928771124172, Int.negSucc 2964111043661, Int.ofNat 977682983697, Int.ofNat 1435534637301, Int.negSucc 1817812426447, Int.ofNat 404117939968, Int.ofNat 840419053910,
    Int.negSucc 954070708253, Int.ofNat 460169394419, Int.ofNat 82735597289, Int.negSucc 365731771669, Int.ofNat 317050731803, Int.negSucc 206082375535, Int.ofNat 103540563135, Int.negSucc 37789549973,
    Int.ofNat 14491479956, Int.negSucc 3152870605, Int.ofNat 1004148467, Int.negSucc 120723095, Int.ofNat 33404866, Int.negSucc 1696479, Int.ofNat 420097, Int.ofNat 0
],
  [
    Int.negSucc 13508598090434, Int.ofNat 27492120251829, Int.negSucc 28650902726391, Int.ofNat 30221573153110, Int.negSucc 31326946890825, Int.ofNat 31073427586890, Int.negSucc 27913470351860, Int.ofNat 20595433400191,
    Int.negSucc 7676946219039, Int.negSucc 10881834726981, Int.ofNat 34101527066765, Int.negSucc 58219152309234, Int.ofNat 78023073237984, Int.negSucc 86550661628625, Int.ofNat 78554146506050, Int.negSucc 51964657892586,
    Int.ofNat 11088970476934, Int.ofNat 34065111833627, Int.negSucc 70068062304026, Int.ofNat 85062029769870, Int.negSucc 74509073331292, Int.ofNat 42920010322181, Int.negSucc 3545770359286, Int.negSucc 28877995823283,
    Int.ofNat 43453231000558, Int.negSucc 38809879312161, Int.ofNat 22001872972887, Int.negSucc 3642505689222, Int.negSucc 7427003930975, Int.ofNat 9533465114942, Int.negSucc 6034184899108, Int.ofNat 2940476959773,
    Int.negSucc 3559476026249, Int.ofNat 6318256663142, Int.negSucc 7474344204594, Int.ofNat 3490058545514, Int.ofNat 4427317987405, Int.negSucc 11146710252309, Int.ofNat 11716308772523, Int.negSucc 4567432403790,
    Int.negSucc 5754079125244, Int.ofNat 11873828449768, Int.negSucc 9722712508234, Int.ofNat 885460780330, Int.ofNat 7935688985040, Int.negSucc 9820820315807, Int.ofNat 4257181404738, Int.ofNat 3646950499863,
    Int.negSucc 7828596494472, Int.ofNat 5108354845276, Int.ofNat 1396905146161, Int.negSucc 5446019601302, Int.ofNat 4346076240994, Int.negSucc 401158921, Int.negSucc 3661779304540, Int.ofNat 3632796894802,
    Int.negSucc 284115098547, Int.negSucc 2857066853664, Int.ofNat 2632197922786, Int.ofNat 128333315579, Int.negSucc 1943122434700, Int.ofNat 1374056060501, Int.ofNat 121531684649, Int.negSucc 986808320185,
    Int.ofNat 896501133448, Int.negSucc 242358285570, Int.negSucc 262517405472, Int.ofNat 356625731191, Int.negSucc 296019496485, Int.ofNat 165825188095, Int.negSucc 70047845010, Int.ofNat 28469182897,
    Int.negSucc 7012052106, Int.ofNat 2314375272, Int.negSucc 312469192, Int.ofNat 88399260, Int.negSucc 5024188, Int.ofNat 1260292, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1809410219635, Int.ofNat 4503352886745, Int.negSucc 7160598265612, Int.ofNat 11791714615662, Int.negSucc 18555835716393, Int.ofNat 27577305957021, Int.negSucc 38751188890480, Int.ofNat 51429938253774,
    Int.negSucc 64445816232390, Int.ofNat 75531952360809, Int.negSucc 82023743906102, Int.ofNat 80429229126774, Int.negSucc 68390048800552, Int.ofNat 44591139237146, Int.negSucc 11441969445850, Int.negSucc 26010371597141,
    Int.ofNat 59107058749256, Int.negSucc 79415995798237, Int.ofNat 80468520389328, Int.negSucc 61811373824115, Int.ofNat 29387919958509, Int.ofNat 6043104172875, Int.negSucc 32653550915628, Int.ofNat 43308252420967,
    Int.negSucc 37208744480023, Int.ofNat 20987374364580, Int.negSucc 3642505689222, Int.negSucc 7351544135435, Int.ofNat 9676488614341, Int.negSucc 6625448103257, Int.ofNat 3092616805332, Int.negSucc 2930036155051,
    Int.ofNat 5603264232895, Int.negSucc 7424691597576, Int.ofNat 5162133175151, Int.ofNat 1817386678052, Int.negSucc 9469316564767, Int.ofNat 12347745565405, Int.negSucc 7948328755062, Int.negSucc 1861858093218,
    Int.ofNat 10401913042941, Int.negSucc 11695482103884, Int.ofNat 5264489531671, Int.ofNat 4485141630994, Int.negSucc 10168676240176, Int.ofNat 7735261954492, Int.negSucc 121434217364, Int.negSucc 6599137953686,
    Int.ofNat 7465314272548, Int.negSucc 2230184440289, Int.negSucc 3979374315014, Int.ofNat 5780355002357, Int.negSucc 2594066537034, Int.negSucc 2008195803748, Int.ofNat 4241451879921, Int.negSucc 2517820511874,
    Int.negSucc 1341538216770, Int.ofNat 3259019168990, Int.negSucc 1625828209172, Int.negSucc 1038559885702, Int.ofNat 1975347826767, Int.negSucc 937795916560, Int.negSucc 585921961609, Int.ofNat 1160247715319,
    Int.negSucc 651637881690, Int.negSucc 3438021149, Int.ofNat 318698997831, Int.negSucc 378732583107, Int.ofNat 244097582972, Int.negSucc 120933637298, Int.ofNat 52522618347, Int.negSucc 14706020178,
    Int.ofNat 5046688313, Int.negSucc 766717786, Int.ofNat 222048787, Int.negSucc 14142161, Int.ofNat 3594167, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33742399619532, Int.negSucc 68135881059413, Int.ofNat 69741980613984, Int.negSucc 72335563903915, Int.ofNat 75225794663346, Int.negSucc 77981479553180, Int.ofNat 79423374983527, Int.negSucc 78512414918604,
    Int.ofNat 73667351392203, Int.negSucc 63615617748116, Int.ofNat 47324174334870, Int.negSucc 24754627959249, Int.negSucc 2612629013676, Int.ofNat 31726118569603, Int.negSucc 57605910102934, Int.ofNat 75023592858605,
    Int.negSucc 79033020362414, Int.ofNat 67992139144329, Int.negSucc 43661129342843, Int.ofNat 12473808105022, Int.ofNat 17094471964645, Int.negSucc 36847595087423, Int.ofNat 42188729763371, Int.negSucc 34225396964094,
    Int.ofNat 18342243187123, Int.negSucc 2558341418096, Int.negSucc 7427003930975, Int.ofNat 9676488614341, Int.negSucc 6726839899946, Int.ofNat 3403653430691, Int.negSucc 2708314145722, Int.ofNat 5127169880554,
    Int.negSucc 7351841555879, Int.ofNat 5957331252261, Int.negSucc 135046750418, Int.negSucc 7797059825279, Int.ofNat 12325087152919, Int.negSucc 10036800229011, Int.ofNat 1620011436132, Int.ofNat 8136581148674,
    Int.negSucc 12391775332443, Int.ofNat 8490647113078, Int.ofNat 679117035615, Int.negSucc 8805131681061, Int.ofNat 9930081001732, Int.negSucc 3792475102119, Int.negSucc 4156488106583, Int.ofNat 8005295377047,
    Int.negSucc 5371060143186, Int.negSucc 1197902131544, Int.ofNat 5722596445190, Int.negSucc 4712621365901, Int.ofNat 302021014746, Int.ofNat 3481844072358, Int.negSucc 3916591658603, Int.ofNat 892056301881,
    Int.ofNat 2501146890441, Int.negSucc 2991730534276, Int.ofNat 631600776635, Int.ofNat 1776329128637, Int.negSucc 1897778648585, Int.ofNat 240379268924, Int.ofNat 1035195846920, Int.negSucc 1014972285935,
    Int.ofNat 405571213375, Int.ofNat 160704725923, Int.negSucc 416046999000, Int.ofNat 326562474457, Int.negSucc 193658150355, Int.ofNat 90861071502, Int.negSucc 29074335549, Int.ofNat 10414955983,
    Int.negSucc 1784813709, Int.ofNat 529919557, Int.negSucc 37880788, Int.ofNat 9755596, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34078682986397, Int.ofNat 67704431384499, Int.negSucc 65956158088643, Int.ofNat 62973979076381, Int.negSucc 58077245261248, Int.ofNat 51083755750031, Int.negSucc 41228887262459, Int.ofNat 28405843888479,
    Int.negSucc 12307026135680, Int.negSucc 6424598484226, Int.ofNat 26787027502724, Int.negSucc 46682633942254, Int.ofNat 63398359766770, Int.negSucc 73855927724332, Int.ofNat 75152979132155, Int.negSucc 66007644081503,
    Int.ofNat 46802014749272, Int.negSucc 21156410589532, Int.negSucc 5893327894037, Int.ofNat 27723196523762, Int.negSucc 39662044510915, Int.ofNat 39502114571176, Int.negSucc 29316207849573, Int.ofNat 14277747023795,
    Int.negSucc 263846343024, Int.negSucc 7874182407690, Int.ofNat 9533465114942, Int.negSucc 6625448103257, Int.ofNat 3403653430691, Int.negSucc 2745492202627, Int.ofNat 4701232158537, Int.negSucc 7124189944870,
    Int.ofNat 6329655433139, Int.negSucc 1301350550518, Int.negSucc 6165012418117, Int.ofNat 11785493800723, Int.negSucc 11211336878781, Int.ofNat 4246607185133, Int.ofNat 5442583839021, Int.negSucc 11921602439888,
    Int.ofNat 10649759218024, Int.negSucc 2769019023258, Int.negSucc 6266029664422, Int.ofNat 10509025143814, Int.negSucc 6978803871758, Int.negSucc 1029714379571, Int.ofNat 7059817378650, Int.negSucc 7322712784002,
    Int.ofNat 2096782392536, Int.ofNat 4109047895926, Int.negSucc 5947617086254, Int.ofNat 2804352805251, Int.ofNat 1818337929720, Int.negSucc 4236896838725, Int.ofNat 2898598961896, Int.ofNat 749391840366,
    Int.negSucc 3283431634849, Int.ofNat 2340645639402, Int.ofNat 675993697061, Int.negSucc 2238943341740, Int.ofNat 1258571225568, Int.ofNat 408487458426, Int.negSucc 1152854921868, Int.ofNat 880414544855,
    Int.negSucc 137279189002, Int.negSucc 357365866480, Int.ofNat 389062891149, Int.negSucc 285793959792, Int.ofNat 147044064109, Int.negSucc 54146002304, Int.ofNat 20344172139, Int.negSucc 3943955227,
    Int.ofNat 1202507481, Int.negSucc 96661323, Int.ofNat 25229991, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2609851007065, Int.negSucc 4300852419033, Int.ofNat 1150422146268, Int.ofNat 3827260094243, Int.negSucc 10978324452690, Int.ofNat 19738996839792, Int.negSucc 30186532347308, Int.ofNat 41306724035195,
    Int.negSucc 52593002208856, Int.ofNat 62354110642298, Int.negSucc 69424128493409, Int.ofNat 71766157100508, Int.negSucc 68281422320365, Int.ofNat 57947961769309, Int.negSucc 41348751128502, Int.ofNat 20211728385031,
    Int.ofNat 2259840341783, Int.negSucc 21899915953081, Int.ofNat 35089348784132, Int.negSucc 39067917257581, Int.ofNat 34173903133395, Int.negSucc 22560487316998, Int.ofNat 8938427087278, Int.ofNat 2405841457205,
    Int.negSucc 8424671542588, Int.ofNat 8806539873145, Int.negSucc 6034184899108, Int.ofNat 3092616805332, Int.negSucc 2708314145722, Int.ofNat 4701232158537, Int.negSucc 6941055296557, Int.ofNat 6650533589052,
    Int.negSucc 2074893354748, Int.negSucc 5022831404903, Int.ofNat 11027261666817, Int.negSucc 11978300092687, Int.ofNat 6252095157027, Int.ofNat 3016272766023, Int.negSucc 10718885382964, Int.ofNat 12008583353573,
    Int.negSucc 5756152355386, Int.negSucc 3474179169627, Int.ofNat 9847290389070, Int.negSucc 9285839867404, Int.ofNat 2325002679501, Int.ofNat 5254636370366, Int.negSucc 8123813187638, Int.ofNat 4942997194126,
    Int.ofNat 1535628600937, Int.negSucc 5958873251645, Int.ofNat 4965873292599, Int.negSucc 296686160739, Int.negSucc 3624829748240, Int.ofNat 4072930297510, Int.negSucc 1238769960572, Int.negSucc 2367559830948,
    Int.ofNat 3325189036370, Int.negSucc 977286067163, Int.negSucc 1658193713935, Int.ofNat 2062680795191, Int.negSucc 618187095172, Int.negSucc 906036440512, Int.ofNat 1255935935733, Int.negSucc 547485043822,
    Int.negSucc 155298035510, Int.ofNat 395534269375, Int.negSucc 384598736970, Int.ofNat 221808056783, Int.negSucc 94867109662, Int.ofNat 37610392269, Int.negSucc 8276344617, Int.ofNat 2596529573,
    Int.negSucc 235209220, Int.ofNat 62233979, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26935743034342, Int.negSucc 54373964651349, Int.ofNat 55965529610520, Int.negSucc 58313486913211, Int.ofNat 61260780330366, Int.negSucc 64165491617677, Int.ofNat 66609748714556, Int.negSucc 67621884089580,
    Int.ofNat 66620673640954, Int.negSucc 62528352766072, Int.ofNat 55023166877353, Int.negSucc 43566162561225, Int.ofNat 28852871438773, Int.negSucc 11703609589264, Int.negSucc 5710378119868, Int.ofNat 21209538859069,
    Int.negSucc 32157318384689, Int.ofNat 36778016073436, Int.negSucc 34506663401536, Int.ofNat 26277756022599, Int.negSucc 14900899600041, Int.ofNat 3451434505295, Int.ofNat 4728785933431, Int.negSucc 8369772928205,
    Int.ofNat 7737026676899, Int.negSucc 5005598435513, Int.ofNat 2940476959773, Int.negSucc 2930036155051, Int.ofNat 5127169880554, Int.negSucc 7124189944870, Int.ofNat 6650533589052, Int.negSucc 2415000968926,
    Int.negSucc 4614124248695, Int.ofNat 10609699469086, Int.negSucc 12302190672043, Int.ofNat 7692493935190, Int.ofNat 1284140503476, Int.negSucc 9513647306751, Int.ofNat 12541776408140, Int.negSucc 8104115495598,
    Int.negSucc 962312674376, Int.ofNat 8648134204393, Int.negSucc 10417215877120, Int.ofNat 5260917439463, Int.ofNat 2935157199449, Int.negSucc 7995591624330, Int.ofNat 6856574437624, Int.negSucc 1157111642358,
    Int.negSucc 4716886636070, Int.ofNat 6209197707147, Int.negSucc 2550304831710, Int.negSucc 2249001924654, Int.ofNat 4339270501788, Int.negSucc 2886296958913, Int.negSucc 679451109469, Int.ofNat 3238824020516,
    Int.negSucc 2538642118536, Int.negSucc 282187387074, Int.ofNat 2248390350003, Int.negSucc 1710126416945, Int.negSucc 225787392283, Int.ofNat 1330187309691, Int.negSucc 979362310567, Int.ofNat 208398368072,
    Int.ofNat 304761114058, Int.negSucc 463196959462, Int.ofNat 310096430879, Int.negSucc 156063380400, Int.ofNat 65780388588, Int.negSucc 16497843589, Int.ofNat 5338230984, Int.negSucc 546292383,
    Int.ofNat 146550984, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 30421523727762, Int.ofNat 60614497377839, Int.negSucc 59912172912583, Int.ofNat 58544850865981, Int.negSucc 56331360912303, Int.ofNat 52902600821772, Int.negSucc 48044560118809, Int.ofNat 41355105852099,
    Int.negSucc 32855568330259, Int.ofNat 22407142901007, Int.negSucc 10641338858385, Int.negSucc 1986493680944, Int.ofNat 14030172857200, Int.negSucc 24472094870529, Int.ofNat 31530363292807, Int.negSucc 34445281495598,
    Int.ofNat 32423764944619, Int.negSucc 26184015689685, Int.ofNat 17005567585468, Int.negSucc 7079565791984, Int.negSucc 1206895218425, Int.ofNat 6416667518129, Int.negSucc 7718728841745, Int.ofNat 6460426807096,
    Int.negSucc 4079279489528, Int.ofNat 2858818223908, Int.negSucc 3559476026249, Int.ofNat 5603264232895, Int.negSucc 7351841555879, Int.ofNat 6329655433139, Int.negSucc 2074893354748, Int.negSucc 4614124248695,
    Int.ofNat 10542785194576, Int.negSucc 12244954408655, Int.ofNat 8367456621205, Int.ofNat 55307519917, Int.negSucc 8564304245755, Int.ofNat 12448346091552, Int.negSucc 9569004168602, Int.ofNat 1274563826444,
    Int.ofNat 7226841162106, Int.negSucc 10623008420482, Int.ofNat 7347201824479, Int.ofNat 340289559889, Int.negSucc 7014810524535, Int.ofNat 7956057134442, Int.negSucc 3515272330222, Int.negSucc 2690562237459,
    Int.ofNat 6293036722493, Int.negSucc 4588178640723, Int.negSucc 278210479118, Int.ofNat 3891094924328, Int.negSucc 4004755634048, Int.ofNat 1137451619227, Int.ofNat 2277503194286, Int.negSucc 3415467490604,
    Int.ofNat 1376057721453, Int.ofNat 1626187731515, Int.negSucc 2421402505762, Int.ofNat 762689100091, Int.ofNat 952641663590, Int.negSucc 1289000743246, Int.ofNat 695041464924, Int.ofNat 84385212739,
    Int.negSucc 480602022285, Int.ofNat 398078805090, Int.negSucc 240339025593, Int.ofNat 108766305872, Int.negSucc 31241644350, Int.ofNat 10455220012, Int.negSucc 1212086226, Int.ofNat 329739714,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12535374430604, Int.negSucc 24585979277183, Int.ofNat 22851185420800, Int.negSucc 20118158910230, Int.ofNat 16122779976696, Int.negSucc 11129966539314, Int.ofNat 5023108876298, Int.ofNat 1813506943789,
    Int.negSucc 9171178163412, Int.ofNat 16455574245035, Int.negSucc 23036470184893, Int.ofNat 28205507884116, Int.negSucc 31108731733452, Int.ofNat 31373782252230, Int.negSucc 28506233262884, Int.ofNat 23115462382934,
    Int.negSucc 15634786772861, Int.ofNat 7755526926799, Int.negSucc 543196916735, Int.negSucc 4395865541853, Int.ofNat 6693073696139, Int.negSucc 6471359587382, Int.ofNat 4792435808293, Int.negSucc 3306191220773,
    Int.ofNat 2934881899314, Int.negSucc 4340250002516, Int.ofNat 6318256663142, Int.negSucc 7424691597576, Int.ofNat 5957331252261, Int.negSucc 1301350550518, Int.negSucc 5022831404903, Int.ofNat 10609699469086,
    Int.negSucc 12244954408655, Int.ofNat 8500289943393, Int.negSucc 725473562798, Int.negSucc 7787973143174, Int.ofNat 12300174789374, Int.negSucc 10382576969754, Int.ofNat 3132275553313, Int.ofNat 5677090929598,
    Int.negSucc 10480370471918, Int.ofNat 8742074233562, Int.negSucc 2064226939694, Int.negSucc 5427091750501, Int.ofNat 8473897253669, Int.negSucc 5507031130596, Int.negSucc 549769473264, Int.ofNat 5520886010554,
    Int.negSucc 5981964238246, Int.ofNat 1917770963238, Int.ofNat 2876430249922, Int.negSucc 4587226335591, Int.ofNat 2644720775572, Int.ofNat 906764975175, Int.negSucc 3377477248629, Int.ofNat 2714346654505,
    Int.ofNat 342303722675, Int.negSucc 2414094883056, Int.ofNat 1771977311976, Int.ofNat 119863641009, Int.negSucc 1320021975397, Int.ofNat 1195052779243, Int.negSucc 270517946187, Int.negSucc 388753879399,
    Int.ofNat 461607910233, Int.negSucc 344913638014, Int.ofNat 169823703986, Int.negSucc 56195974434, Int.ofNat 19516348183, Int.negSucc 2571091995, Int.ofNat 709439991, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6171192659761, Int.negSucc 12631096155656, Int.ofNat 13806863142131, Int.negSucc 15467609019164, Int.ofNat 17821226147757, Int.negSucc 20355228440854, Int.ofNat 23144544038263, Int.negSucc 25560818763679,
    Int.ofNat 27542959287379, Int.negSucc 28432261177757, Int.ofNat 28133442150580, Int.negSucc 26203278326619, Int.ofNat 22742927369513, Int.negSucc 17865752599088, Int.ofNat 12064323600895, Int.negSucc 6128099217548,
    Int.ofNat 743898066342, Int.ofNat 3111423442795, Int.negSucc 5271985273729, Int.ofNat 5488693693535, Int.negSucc 4631460393547, Int.ofNat 3429950837228, Int.negSucc 2970976291831, Int.ofNat 3795240763779,
    Int.negSucc 5501110314424, Int.ofNat 7324872912161, Int.negSucc 7474344204594, Int.ofNat 5162133175151, Int.negSucc 135046750418, Int.negSucc 6165012418117, Int.ofNat 11027261666817, Int.negSucc 12302190672043,
    Int.ofNat 8367456621205, Int.negSucc 725473562798, Int.negSucc 7441739903992, Int.ofNat 12336633109109, Int.negSucc 10942691086787, Int.ofNat 4271571097226, Int.ofNat 4377549533467, Int.negSucc 10243828964136,
    Int.ofNat 9755452387876, Int.negSucc 3849039236009, Int.negSucc 3785714305856, Int.ofNat 8427687196656, Int.negSucc 7074765059607, Int.ofNat 1338701534691, Int.ofNat 4396059531907, Int.negSucc 6504656434149,
    Int.ofNat 3815895127463, Int.ofNat 1377678871716, Int.negSucc 4571508696345, Int.ofNat 3741165264455, Int.negSucc 518184225293, Int.negSucc 2612218848671, Int.ofNat 3382136442765, Int.negSucc 1183598907821,
    Int.negSucc 1646059613180, Int.ofNat 2453893493742, Int.negSucc 979667483449, Int.negSucc 966734230134, Int.ofNat 1543995689619, Int.negSucc 721236268427, Int.negSucc 147952401772, Int.ofNat 467879708960,
    Int.negSucc 457996897821, Int.ofNat 249942208072, Int.negSucc 95980193803, Int.ofNat 34734324656, Int.negSucc 5217804343, Int.ofNat 1460611746, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12619720665572, Int.ofNat 25206266691503, Int.negSucc 25369533258845, Int.ofNat 25377955153534, Int.negSucc 25421985107667, Int.ofNat 25068595116123, Int.negSucc 24475236286375, Int.ofNat 23177238153781,
    Int.negSucc 21374808423244, Int.ofNat 18686287283795, Int.negSucc 15457928491025, Int.ofNat 11543916742638, Int.negSucc 7485742172113, Int.ofNat 3445126241997, Int.negSucc 503622001, Int.negSucc 2544168828720,
    Int.ofNat 3999198880369, Int.negSucc 4276239753343, Int.ofNat 3947202445773, Int.negSucc 3249663124686, Int.ofNat 3193210840417, Int.negSucc 3782956756032, Int.ofNat 5356974785690, Int.negSucc 7046389341128,
    Int.ofNat 7935194109522, Int.negSucc 7023848093147, Int.ofNat 3490058545514, Int.ofNat 1817386678052, Int.negSucc 7797059825279, Int.ofNat 11785493800723, Int.negSucc 11978300092687, Int.ofNat 7692493935190,
    Int.ofNat 55307519917, Int.negSucc 7787973143174, Int.ofNat 12336633109109, Int.negSucc 11188897149317, Int.ofNat 4683171778152, Int.ofNat 3695481978587, Int.negSucc 9855187659485, Int.ofNat 10365519059083,
    Int.negSucc 5044799203010, Int.negSucc 2487185951484, Int.ofNat 7874075410559, Int.negSucc 8027736532537, Int.ofNat 2996044696696, Int.ofNat 3159814116325, Int.negSucc 6347034058929, Int.ofNat 5101192611594,
    Int.negSucc 398643396591, Int.negSucc 3902060261445, Int.ofNat 4483600996984, Int.negSucc 1885010021556, Int.negSucc 1509414990702, Int.ofNat 3408857479212, Int.negSucc 2477975804390, Int.negSucc 393992725534,
    Int.ofNat 2550781252196, Int.negSucc 2016597823216, Int.negSucc 233218250296, Int.ofNat 1574178011930, Int.negSucc 1180906463763, Int.ofNat 251999744697, Int.ofNat 381577912380, Int.negSucc 556079480441,
    Int.ofNat 345828612887, Int.negSucc 155551054374, Int.ofNat 58959036771, Int.negSucc 10137448439, Int.ofNat 2879491728, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8674363685474, Int.negSucc 17184313625194, Int.ofNat 16811411227674, Int.negSucc 16079547255423, Int.ofNat 15114325820416, Int.negSucc 13727986691809, Int.ofNat 12111628424599, Int.negSucc 10058679448026,
    Int.ofNat 7895049231189, Int.negSucc 5422172552459, Int.ofNat 3135145256529, Int.negSucc 837230948265, Int.negSucc 878544924020, Int.ofNat 2286812728137, Int.negSucc 2908914075899, Int.ofNat 3204539954649,
    Int.negSucc 3045007081269, Int.ofNat 3004371959804, Int.negSucc 3275864051342, Int.ofNat 4099761788931, Int.negSucc 5564724248403, Int.ofNat 7036224079351, Int.negSucc 8162800859028, Int.ofNat 7718617995697,
    Int.negSucc 5468237661119, Int.ofNat 1101683122550, Int.ofNat 4427317987405, Int.negSucc 9469316564767, Int.ofNat 12325087152919, Int.negSucc 11211336878781, Int.ofNat 6252095157027, Int.ofNat 1284140503476,
    Int.negSucc 8564304245755, Int.ofNat 12300174789374, Int.negSucc 10942691086787, Int.ofNat 4683171778152, Int.ofNat 3528233065342, Int.negSucc 9480931073511, Int.ofNat 10521004739187, Int.negSucc 5926813682684,
    Int.negSucc 1490664496370, Int.ofNat 7179268360940, Int.negSucc 8402839790066, Int.ofNat 4457197080721, Int.ofNat 1824422956533, Int.negSucc 5928137497461, Int.ofNat 5873195343525, Int.negSucc 2075003813259,
    Int.negSucc 2748976759128, Int.ofNat 4864996295699, Int.negSucc 3159573528422, Int.negSucc 371688844742, Int.ofNat 3044995823301, Int.negSucc 3251834480351, Int.ofNat 917326124874, Int.ofNat 2016519219097,
    Int.negSucc 2660187799232, Int.ofNat 744420115018, Int.ofNat 1187180003276, Int.negSucc 1528922153377, Int.ofNat 772725033733, Int.ofNat 175271160507, Int.negSucc 604126157899, Int.ofNat 448018987019,
    Int.negSucc 238957914815, Int.ofNat 95473974779, Int.negSucc 18866917929, Int.ofNat 5439039932, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2956892529714, Int.ofNat 5862885533640, Int.negSucc 5483738602961, Int.ofNat 5012930266437, Int.negSucc 4257940035141, Int.ofNat 3449173866242, Int.negSucc 2459392823680, Int.ofNat 1491973730531,
    Int.negSucc 510527393192, Int.negSucc 353328614847, Int.ofNat 1047861284074, Int.negSucc 1591796575524, Int.ofNat 1886388857095, Int.negSucc 2177434486283, Int.ofNat 2359366389029, Int.negSucc 2870792041608,
    Int.ofNat 3548820891968, Int.negSucc 4765113337025, Int.ofNat 6137982104026, Int.negSucc 7586450866487, Int.ofNat 8478842963172, Int.negSucc 8236802374247, Int.ofNat 6473619376075, Int.negSucc 2828812161791,
    Int.negSucc 1990208200197, Int.ofNat 7225752040728, Int.negSucc 11146710252309, Int.ofNat 12347745565405, Int.negSucc 10036800229011, Int.ofNat 4246607185133, Int.ofNat 3016272766023, Int.negSucc 9513647306751,
    Int.ofNat 12448346091552, Int.negSucc 10382576969754, Int.ofNat 4271571097226, Int.ofNat 3695481978587, Int.negSucc 9480931073511, Int.ofNat 10499259823409, Int.negSucc 6488129078701, Int.negSucc 722175619892,
    Int.ofNat 6750674636252, Int.negSucc 8556413038632, Int.ofNat 5540871456085, Int.ofNat 534622976244, Int.negSucc 5501047230908, Int.ofNat 6398832025919, Int.negSucc 3331538132162, Int.negSucc 1503024318097,
    Int.ofNat 4806356685128, Int.negSucc 4203723193988, Int.ofNat 713187695866, Int.ofNat 2494685991425, Int.negSucc 3503361969201, Int.ofNat 1963647872733, Int.ofNat 1034259995242, Int.negSucc 2735638203130,
    Int.ofNat 1733003256717, Int.ofNat 413318683630, Int.negSucc 1644258278956, Int.ofNat 1321290233903, Int.negSucc 158390475432, Int.negSucc 560568171676, Int.ofNat 539947618097, Int.negSucc 347411912964,
    Int.ofNat 147522043502, Int.negSucc 33654502252, Int.ofNat 9849072309, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 623760269369, Int.negSucc 1272594735899, Int.ofNat 1087238784415, Int.negSucc 961364918974, Int.ofNat 649579118612, Int.negSucc 418737326999, Int.ofNat 42227587718, Int.ofNat 242466398837,
    Int.negSucc 639474116188, Int.ofNat 984536454084, Int.negSucc 1447186197976, Int.ofNat 1983270888260, Int.negSucc 2684261815527, Int.ofNat 3632979549794, Int.negSucc 4741359043544, Int.ofNat 6138527728565,
    Int.negSucc 7425625076920, Int.ofNat 8639605186049, Int.negSucc 9075280084125, Int.ofNat 8658280304111, Int.negSucc 6767874537760, Int.ofNat 3503211092559, Int.ofNat 932455407374, Int.negSucc 5897104627001,
    Int.ofNat 10032548817765, Int.negSucc 12449939914576, Int.ofNat 11716308772523, Int.negSucc 7948328755062, Int.ofNat 1620011436132, Int.ofNat 5442583839021, Int.negSucc 10718885382964, Int.ofNat 12541776408140,
    Int.negSucc 9569004168602, Int.ofNat 3132275553313, Int.ofNat 4377549533467, Int.negSucc 9855187659485, Int.ofNat 10521004739187, Int.negSucc 6488129078701, Int.negSucc 405129771396, Int.ofNat 6633077021246,
    Int.negSucc 8737334108704, Int.ofNat 6087494759327, Int.negSucc 394069967437, Int.negSucc 5043988766227, Int.ofNat 6755689657396, Int.negSucc 4144318905159, Int.negSucc 482645628835, Int.ofNat 4331424021628,
    Int.negSucc 4830765475961, Int.ofNat 1774236038502, Int.ofNat 1797249268783, Int.negSucc 3430754288027, Int.ofNat 2667141777309, Int.negSucc 84060656117, Int.negSucc 2302555075255, Int.ofNat 2486582867725,
    Int.negSucc 579626999050, Int.negSucc 1447837373050, Int.ofNat 1766403233623, Int.negSucc 597106751167, Int.negSucc 387754316374, Int.ofNat 598853282812, Int.negSucc 476920003507, Int.ofNat 217546824161,
    Int.negSucc 57566911747, Int.ofNat 17106283485, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 139110185960, Int.negSucc 227821130646, Int.ofNat 429627918609, Int.negSucc 530758833735, Int.ofNat 897022088620, Int.negSucc 1166697768554, Int.ofNat 1728230773286, Int.negSucc 2208692662105,
    Int.ofNat 3014305369232, Int.negSucc 3763668515730, Int.ofNat 4843052133941, Int.negSucc 5865330527064, Int.ofNat 7110466285288, Int.negSucc 8190487922024, Int.ofNat 9160140017122, Int.negSucc 9670932659495,
    Int.ofNat 9488879853490, Int.negSucc 8452577470776, Int.ofNat 6177407353269, Int.negSucc 2971639773757, Int.negSucc 1315788538775, Int.ofNat 5697128002662, Int.negSucc 9763289594076, Int.ofNat 12206124777115,
    Int.negSucc 12365530738857, Int.ofNat 9785067171959, Int.negSucc 4567432403790, Int.negSucc 1861858093218, Int.ofNat 8136581148674, Int.negSucc 11921602439888, Int.ofNat 12008583353573, Int.negSucc 8104115495598,
    Int.ofNat 1274563826444, Int.ofNat 5677090929598, Int.negSucc 10243828964136, Int.ofNat 10365519059083, Int.negSucc 5926813682684, Int.negSucc 722175619892, Int.ofNat 6633077021246, Int.negSucc 8840733692141,
    Int.ofNat 6232371487429, Int.negSucc 823631639409, Int.negSucc 4530470781320, Int.ofNat 6853015202841, Int.negSucc 4724059623622, Int.ofNat 286460006434, Int.ofNat 3670162546488, Int.negSucc 5018525471092,
    Int.ofNat 2781916198486, Int.ofNat 936369873364, Int.negSucc 3242604952295, Int.ofNat 3142841193856, Int.negSucc 1057701238190, Int.negSucc 1599531002690, Int.ofNat 2843231363872, Int.negSucc 1545251532298,
    Int.negSucc 936781906666, Int.ofNat 1977338838746, Int.negSucc 1086883043930, Int.negSucc 66133272874, Int.ofNat 599050879421, Int.negSucc 616114009562, Int.ofNat 306243659569, Int.negSucc 94468778252,
    Int.ofNat 28510472475, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2287393375478, Int.ofNat 4632299584941, Int.negSucc 4820046425825, Int.ofNat 5114759291162, Int.negSucc 5550825495874, Int.ofNat 6064690413397, Int.negSucc 6730739220364, Int.ofNat 7407739147677,
    Int.negSucc 8219981402607, Int.ofNat 8909105767823, Int.negSucc 9643668042180, Int.ofNat 10022284697583, Int.negSucc 10241023349148, Int.ofNat 9782000745295, Int.negSucc 8865455097926, Int.ofNat 6993251303123,
    Int.negSucc 4455884304419, Int.ofNat 1042697685540, Int.ofNat 2800084926083, Int.negSucc 6722490211138, Int.ofNat 10136222626257, Int.negSucc 12185005152998, Int.ofNat 12471131507541, Int.negSucc 10309600481195,
    Int.ofNat 6098330209387, Int.negSucc 284906511871, Int.negSucc 5754079125244, Int.ofNat 10401913042941, Int.negSucc 12391775332443, Int.ofNat 10649759218024, Int.negSucc 5756152355386, Int.negSucc 962312674376,
    Int.ofNat 7226841162106, Int.negSucc 10480370471918, Int.ofNat 9755452387876, Int.negSucc 5044799203010, Int.negSucc 1490664496370, Int.ofNat 6750674636252, Int.negSucc 8737334108704, Int.ofNat 6232371487429,
    Int.negSucc 920659607289, Int.negSucc 4150330813385, Int.ofNat 6734244957509, Int.negSucc 5219569344128, Int.ofNat 935333915126, Int.ofNat 3130673642270, Int.negSucc 4980350707608, Int.ofNat 3594368541371,
    Int.ofNat 7586991410, Int.negSucc 3020790999875, Int.ofNat 3518296898767, Int.negSucc 1759945565476, Int.negSucc 889637370100, Int.ofNat 2786436918985, Int.negSucc 2263353235528, Int.negSucc 193790178656,
    Int.ofNat 1873605580784, Int.negSucc 1550538151177, Int.ofNat 392344399947, Int.ofNat 517324147319, Int.negSucc 745241795221, Int.ofNat 411648666841, Int.negSucc 148788325747, Int.ofNat 45616755960,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4975204811671, Int.negSucc 10038208125358, Int.ofNat 10078822043036, Int.negSucc 10274479767721, Int.ofNat 10396333310970, Int.negSucc 10606007564475, Int.ofNat 10681889001816, Int.negSucc 10718647989209,
    Int.ofNat 10521138469962, Int.negSucc 10091164691611, Int.ofNat 9295767852984, Int.negSucc 8037531643311, Int.ofNat 6309519777660, Int.negSucc 3957970225954, Int.ofNat 1192284468060, Int.ofNat 2087922789855,
    Int.negSucc 5387504190466, Int.ofNat 8620291306878, Int.negSucc 11078565750463, Int.ofNat 12472860647660, Int.negSucc 12240818422494, Int.ofNat 10144573490823, Int.negSucc 6353462918070, Int.ofNat 1122992084672,
    Int.ofNat 4342292543348, Int.negSucc 9178787763451, Int.ofNat 11873828449768, Int.negSucc 11695482103884, Int.ofNat 8490647113078, Int.negSucc 2769019023258, Int.negSucc 3474179169627, Int.ofNat 8648134204393,
    Int.negSucc 10623008420482, Int.ofNat 8742074233562, Int.negSucc 3849039236009, Int.negSucc 2487185951484, Int.ofNat 7179268360940, Int.negSucc 8556413038632, Int.ofNat 6087494759327, Int.negSucc 823631639409,
    Int.negSucc 4150330813385, Int.ofNat 6644567936005, Int.negSucc 5548793191552, Int.ofNat 1458679349461, Int.ofNat 2867070364013, Int.negSucc 4971926324885, Int.ofNat 4073375502228, Int.negSucc 773472110225,
    Int.negSucc 2730716752552, Int.ofNat 3802255512023, Int.negSucc 2233928604776, Int.negSucc 314362154275, Int.ofNat 2439516057549, Int.negSucc 2636297693578, Int.ofNat 635655735989, Int.ofNat 1463445788656,
    Int.negSucc 1905887601324, Int.ofNat 937857308334, Int.ofNat 339228886067, Int.negSucc 837378150954, Int.ofNat 528600559103, Int.negSucc 224996980399, Int.ofNat 70094039646, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4937263942855, Int.ofNat 9897208792329, Int.negSucc 9663615094267, Int.ofNat 9454079952931, Int.negSucc 8948985412603, Int.ofNat 8406247078335, Int.negSucc 7500448789383, Int.ofNat 6466200318246,
    Int.negSucc 5004129502413, Int.ofNat 3326861846033, Int.negSucc 1223772544150, Int.negSucc 1108276310441, Int.ofNat 3697478160152, Int.negSucc 6356972154211, Int.ofNat 8840374448374, Int.negSucc 10991504363517,
    Int.ofNat 12283310020452, Int.negSucc 12682803723863, Int.ofNat 11575381757865, Int.negSucc 9230509134996, Int.ofNat 5363233954740, Int.negSucc 690644406265, Int.negSucc 4341815658465, Int.ofNat 8756746210900,
    Int.negSucc 11500543697825, Int.ofNat 12066812374656, Int.negSucc 9722712508234, Int.ofNat 5264489531671, Int.ofNat 679117035615, Int.negSucc 6266029664422, Int.ofNat 9847290389070, Int.negSucc 10417215877120,
    Int.ofNat 7347201824479, Int.negSucc 2064226939694, Int.negSucc 3785714305856, Int.ofNat 7874075410559, Int.negSucc 8402839790066, Int.ofNat 5540871456085, Int.negSucc 394069967437, Int.negSucc 4530470781320,
    Int.ofNat 6734244957509, Int.negSucc 5548793191552, Int.ofNat 1671829908740, Int.ofNat 2804858697224, Int.negSucc 5056821372333, Int.ofNat 4229751657088, Int.negSucc 1238250211933, Int.negSucc 2341116191522,
    Int.ofNat 3916021002081, Int.negSucc 2605111121124, Int.ofNat 142670412402, Int.ofNat 1997137398354, Int.negSucc 2720394237628, Int.ofNat 1390997802307, Int.ofNat 849414963946, Int.negSucc 2088395211927,
    Int.ofNat 1488799729120, Int.ofNat 64370199402, Int.negSucc 862563424722, Int.ofNat 648921411631, Int.negSucc 326781328675, Int.ofNat 103472153764, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 614767241500, Int.negSucc 1179870884691, Int.ofNat 773116415675, Int.negSucc 269664224421, Int.negSucc 605911872290, Int.ofNat 1561700070570, Int.negSucc 2898438318805, Int.ofNat 4259267732609,
    Int.negSucc 5960388509157, Int.ofNat 7550501113615, Int.negSucc 9331812404207, Int.ofNat 10752698318572, Int.negSucc 12060915675534, Int.ofNat 12657540859072, Int.negSucc 12711312159858, Int.ofNat 11728142391671,
    Int.negSucc 9827165011375, Int.ofNat 6871292069899, Int.negSucc 3023211709772, Int.negSucc 1259255548721, Int.ofNat 5692897507839, Int.negSucc 9265525735588, Int.ofNat 11682464623791, Int.negSucc 11949467813288,
    Int.ofNat 10134908329921, Int.negSucc 6192031364939, Int.ofNat 885460780330, Int.ofNat 4485141630994, Int.negSucc 8805131681061, Int.ofNat 10509025143814, Int.negSucc 9285839867404, Int.ofNat 5260917439463,
    Int.ofNat 340289559889, Int.negSucc 5427091750501, Int.ofNat 8427687196656, Int.negSucc 8027736532537, Int.ofNat 4457197080721, Int.ofNat 534622976244, Int.negSucc 5043988766227, Int.ofNat 6853015202841,
    Int.negSucc 5219569344128, Int.ofNat 1458679349461, Int.ofNat 2804858697224, Int.negSucc 5113491669262, Int.ofNat 4227195462066, Int.negSucc 1407926575178, Int.negSucc 1926112533460, Int.ofNat 3832472378893,
    Int.negSucc 2961712315953, Int.ofNat 567955006584, Int.ofNat 1631960151585, Int.negSucc 2672180101359, Int.ofNat 1949941768434, Int.ofNat 192607711443, Int.negSucc 2070538830637, Int.ofNat 1951703245698,
    Int.negSucc 291313542827, Int.negSucc 794726068181, Int.ofNat 762524591475, Int.negSucc 455973946988, Int.ofNat 146786078595, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4800652799767, Int.negSucc 9728768102691, Int.ofNat 9905828101542, Int.negSucc 10311992174574, Int.ofNat 10738180758567, Int.negSucc 11309480361695, Int.ofNat 11832119455224, Int.negSucc 12342922279629,
    Int.ofNat 12686249920494, Int.negSucc 12781052319206, Int.ofNat 12545675437164, Int.negSucc 11776589098356, Int.ofNat 10523163930279, Int.negSucc 8508283602357, Int.ofNat 5985793441356, Int.negSucc 2723615871200,
    Int.negSucc 769475219310, Int.ofNat 4527195803719, Int.negSucc 7847593108839, Int.ofNat 10495422252230, Int.negSucc 11850246947024, Int.ofNat 11573707307351, Int.negSucc 9587702446697, Int.ofNat 5863488791926,
    Int.negSucc 1185136727867, Int.negSucc 3842237410640, Int.ofNat 7935688985040, Int.negSucc 10168676240176, Int.ofNat 9930081001732, Int.negSucc 6978803871758, Int.ofNat 2325002679501, Int.ofNat 2935157199449,
    Int.negSucc 7014810524535, Int.ofNat 8473897253669, Int.negSucc 7074765059607, Int.ofNat 2996044696696, Int.ofNat 1824422956533, Int.negSucc 5501047230908, Int.ofNat 6755689657396, Int.negSucc 4724059623622,
    Int.ofNat 935333915126, Int.ofNat 2867070364013, Int.negSucc 5056821372333, Int.ofNat 4227195462066, Int.negSucc 1435473666751, Int.negSucc 1650075983080, Int.ofNat 3660383592960, Int.negSucc 3288579822314,
    Int.ofNat 991557522720, Int.ofNat 1426070840185, Int.negSucc 2643845780429, Int.ofNat 2265239545893, Int.negSucc 351435084734, Int.negSucc 1870901551656, Int.ofNat 2250176222705, Int.negSucc 697364532366,
    Int.negSucc 620065636894, Int.ofNat 859370897209, Int.negSucc 611419610734, Int.ofNat 200162834448, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6092981893880, Int.ofNat 12219119203635, Int.negSucc 12057813165763, Int.ofNat 11938174745269, Int.negSucc 11578281930617, Int.ofNat 11188360601158, Int.negSucc 10477012383654, Int.ofNat 9628087800017,
    Int.negSucc 8370103726832, Int.ofNat 6863248084002, Int.negSucc 4912174232466, Int.ofNat 2662652291031, Int.negSucc 77128856871, Int.negSucc 2699713103433, Int.ofNat 5469072138064, Int.negSucc 8087312346286,
    Int.ofNat 10112567094654, Int.negSucc 11448542467703, Int.ofNat 11565786275477, Int.negSucc 10528559173992, Int.ofNat 8065124629104, Int.negSucc 4524956306331, Int.ofNat 262027592941, Int.ofNat 4125005735777,
    Int.negSucc 7658923041450, Int.ofNat 9860621889777, Int.negSucc 9820820315807, Int.ofNat 7735261954492, Int.negSucc 3792475102119, Int.negSucc 1029714379571, Int.ofNat 5254636370366, Int.negSucc 7995591624330,
    Int.ofNat 7956057134442, Int.negSucc 5507031130596, Int.ofNat 1338701534691, Int.ofNat 3159814116325, Int.negSucc 5928137497461, Int.ofNat 6398832025919, Int.negSucc 4144318905159, Int.ofNat 286460006434,
    Int.ofNat 3130673642270, Int.negSucc 4971926324885, Int.ofNat 4229751657088, Int.negSucc 1407926575178, Int.negSucc 1650075983080, Int.ofNat 3574689412095, Int.negSucc 3493377075335, Int.ofNat 1333996908881,
    Int.ofNat 1360050791338, Int.negSucc 2696488775836, Int.ofNat 2370428612608, Int.negSucc 694414010955, Int.negSucc 1549869929492, Int.ofNat 2352435966675, Int.negSucc 1114323481586, Int.negSucc 344490241981,
    Int.ofNat 931835723268, Int.negSucc 788051942725, Int.ofNat 262435716277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2002368359344, Int.negSucc 3961990112790, Int.ofNat 3584577788310, Int.negSucc 3119023647377, Int.ofNat 2302771637320, Int.negSucc 1398054439029, Int.ofNat 130073446667, Int.ofNat 1201490514220,
    Int.negSucc 2865973482093, Int.ofNat 4508595152627, Int.negSucc 6357005631204, Int.ofNat 8003141983623, Int.negSucc 9585706298964, Int.ofNat 10690104457033, Int.negSucc 11331489839241, Int.ofNat 11206868998571,
    Int.negSucc 10222934935795, Int.ofNat 8373952458837, Int.negSucc 5547634874563, Int.ofNat 2204381510822, Int.ofNat 1657859505213, Int.negSucc 5147214912997, Int.ofNat 8105401730344, Int.negSucc 9634023318840,
    Int.ofNat 9569143560882, Int.negSucc 7733652504482, Int.ofNat 4257181404738, Int.negSucc 121434217364, Int.negSucc 4156488106583, Int.ofNat 7059817378650, Int.negSucc 8123813187638, Int.ofNat 6856574437624,
    Int.negSucc 3515272330222, Int.negSucc 549769473264, Int.ofNat 4396059531907, Int.negSucc 6347034058929, Int.ofNat 5873195343525, Int.negSucc 3331538132162, Int.negSucc 482645628835, Int.ofNat 3670162546488,
    Int.negSucc 4980350707608, Int.ofNat 4073375502228, Int.negSucc 1238250211933, Int.negSucc 1926112533460, Int.ofNat 3660383592960, Int.negSucc 3493377075335, Int.ofNat 1468401796338, Int.ofNat 1358319198969,
    Int.negSucc 2787022806702, Int.ofNat 2353968839311, Int.negSucc 841978492036, Int.negSucc 1193847403019, Int.ofNat 2285262011293, Int.negSucc 1501097963811, Int.ofNat 2737715490, Int.ofNat 976765726150,
    Int.negSucc 976499146420, Int.ofNat 330897207479, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3507626301450, Int.negSucc 7108191593736, Int.ofNat 7330415538720, Int.negSucc 7716186236574, Int.ofNat 8212863965385, Int.negSucc 8800462752853, Int.ofNat 9452832257933, Int.negSucc 10060220588982,
    Int.ofNat 10645747944003, Int.negSucc 10979805122563, Int.ofNat 11162741190115, Int.negSucc 10839186865057, Int.ofNat 10222893957868, Int.negSucc 8877101015183, Int.ofNat 7167012774545, Int.negSucc 4687743975716,
    Int.ofNat 1967932042919, Int.ofNat 1202269462688, Int.negSucc 4200895036118, Int.ofNat 6916321955993, Int.negSucc 8843547145680, Int.ofNat 9598231424907, Int.negSucc 9119480892003, Int.ofNat 7052489396853,
    Int.negSucc 4016545647263, Int.ofNat 86611522473, Int.ofNat 3646950499863, Int.negSucc 6599137953686, Int.ofNat 8005295377047, Int.negSucc 7322712784002, Int.ofNat 4942997194126, Int.negSucc 1157111642358,
    Int.negSucc 2690562237459, Int.ofNat 5520886010554, Int.negSucc 6504656434149, Int.ofNat 5101192611594, Int.negSucc 2075003813259, Int.negSucc 1503024318097, Int.ofNat 4331424021628, Int.negSucc 5018525471092,
    Int.ofNat 3594368541371, Int.negSucc 773472110225, Int.negSucc 2341116191522, Int.ofNat 3832472378893, Int.negSucc 3288579822314, Int.ofNat 1333996908881, Int.ofNat 1358319198969, Int.negSucc 2830886745158,
    Int.ofNat 2314215029999, Int.negSucc 870528806966, Int.negSucc 893562330335, Int.ofNat 2126234286165, Int.negSucc 1821668502501, Int.ofNat 371377143903, Int.ofNat 996449291344, Int.negSucc 1163488344670,
    Int.ofNat 401300868645, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 5382629613418, Int.ofNat 10850667870705, Int.negSucc 10703296318392, Int.ofNat 10706001703705, Int.negSucc 10437477428953, Int.ofNat 10257647510926, Int.negSucc 9738029603007, Int.ofNat 9211067263545,
    Int.negSucc 8268532616881, Int.ofNat 7208448771213, Int.negSucc 5696099820930, Int.ofNat 3987431082205, Int.negSucc 1900870053622, Int.negSucc 358081359597, Int.ofNat 2732780221824, Int.negSucc 5083583960522,
    Int.ofNat 7078979539521, Int.negSucc 8681040053796, Int.ofNat 9372391080176, Int.negSucc 9280073707567, Int.ofNat 7960346757161, Int.negSucc 5764780916674, Int.ofNat 2666771034047, Int.ofNat 793713920410,
    Int.negSucc 4072367276446, Int.ofNat 6673720252116, Int.negSucc 7828596494472, Int.ofNat 7465314272548, Int.negSucc 5371060143186, Int.ofNat 2096782392536, Int.ofNat 1535628600937, Int.negSucc 4716886636070,
    Int.ofNat 6293036722493, Int.negSucc 5981964238246, Int.ofNat 3815895127463, Int.negSucc 398643396591, Int.negSucc 2748976759128, Int.ofNat 4806356685128, Int.negSucc 4830765475961, Int.ofNat 2781916198486,
    Int.ofNat 7586991410, Int.negSucc 2730716752552, Int.ofNat 3916021002081, Int.negSucc 2961712315953, Int.ofNat 991557522720, Int.ofNat 1360050791338, Int.negSucc 2787022806702, Int.ofNat 2314215029999,
    Int.negSucc 867505658889, Int.negSucc 722878832846, Int.ofNat 1974978815507, Int.negSucc 2049160934230, Int.ofNat 699141132710, Int.ofNat 997987626957, Int.negSucc 1333163728268, Int.ofNat 468184346753,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2096724744157, Int.negSucc 4133971988434, Int.ofNat 3858427530699, Int.negSucc 3463084005559, Int.ofNat 2832613652045, Int.negSucc 2085763623772, Int.ofNat 1080190278884, Int.ofNat 16330173025,
    Int.negSucc 1369963009986, Int.ofNat 2739836455845, Int.negSucc 4298143717124, Int.ofNat 5721815755920, Int.negSucc 7159155809342, Int.ofNat 8231761540313, Int.negSucc 9034710428627, Int.ofNat 9220093840913,
    Int.negSucc 8824436236902, Int.ofNat 7677784401009, Int.negSucc 5798318112839, Int.ofNat 3349052087324, Int.negSucc 406844447536, Int.negSucc 2501370227924, Int.ofNat 5189962388908, Int.negSucc 7011799251134,
    Int.ofNat 7743467016148, Int.negSucc 7125348576135, Int.ofNat 5108354845276, Int.negSucc 2230184440289, Int.negSucc 1197902131544, Int.ofNat 4109047895926, Int.negSucc 5958873251645, Int.ofNat 6209197707147,
    Int.negSucc 4588178640723, Int.ofNat 1917770963238, Int.ofNat 1377678871716, Int.negSucc 3902060261445, Int.ofNat 4864996295699, Int.negSucc 4203723193988, Int.ofNat 1774236038502, Int.ofNat 936369873364,
    Int.negSucc 3020790999875, Int.ofNat 3802255512023, Int.negSucc 2605111121124, Int.ofNat 567955006584, Int.ofNat 1426070840185, Int.negSucc 2696488775836, Int.ofNat 2353968839311, Int.negSucc 870528806966,
    Int.negSucc 722878832846, Int.ofNat 1913945780197, Int.negSucc 2166793147664, Int.ofNat 925445878827, Int.ofNat 991084015518, Int.negSucc 1469200843398, Int.ofNat 525513042274, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2741882292986, Int.negSucc 5565408052463, Int.ofNat 5733459262048, Int.negSucc 6048958314308, Int.ofNat 6434697247944, Int.negSucc 6916101546055, Int.ofNat 7429069737503, Int.negSucc 7940005758551,
    Int.ofNat 8412943365392, Int.negSucc 8733868412089, Int.ofNat 8915598749439, Int.negSucc 8757077328583, Int.ofNat 8348075232646, Int.negSucc 7427479539981, Int.ofNat 6191943273926, Int.negSucc 4396688267552,
    Int.ofNat 2355656879814, Int.ofNat 41300421442, Int.negSucc 2411380218189, Int.ofNat 4624253113478, Int.negSucc 6373187915196, Int.ofNat 7294435035030, Int.negSucc 7379184517648, Int.ofNat 6233788995834,
    Int.negSucc 4304197148324, Int.ofNat 1508900397206, Int.ofNat 1396905146161, Int.negSucc 3979374315014, Int.ofNat 5722596445190, Int.negSucc 5947617086254, Int.ofNat 4965873292599, Int.negSucc 2550304831710,
    Int.negSucc 278210479118, Int.ofNat 2876430249922, Int.negSucc 4571508696345, Int.ofNat 4483600996984, Int.negSucc 3159573528422, Int.ofNat 713187695866, Int.ofNat 1797249268783, Int.negSucc 3242604952295,
    Int.ofNat 3518296898767, Int.negSucc 2233928604776, Int.ofNat 142670412402, Int.ofNat 1631960151585, Int.negSucc 2643845780429, Int.ofNat 2370428612608, Int.negSucc 841978492036, Int.negSucc 893562330335,
    Int.ofNat 1974978815507, Int.negSucc 2166793147664, Int.ofNat 1006248912164, Int.ofNat 984877908827, Int.negSucc 1557352894002, Int.ofNat 567554085656, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4142958555327, Int.ofNat 8350761815305, Int.negSucc 8230329015428, Int.ofNat 8224215759382, Int.negSucc 8006676744797, Int.ofNat 7857961271809, Int.negSucc 7452344825246, Int.ofNat 7043998943660,
    Int.negSucc 6331604594601, Int.ofNat 5532366367218, Int.negSucc 4414188299595, Int.ofNat 3142163406861, Int.negSucc 1619165023499, Int.negSucc 61053685532, Int.ofNat 1789544115760, Int.negSucc 3567527472792,
    Int.ofNat 5044278416207, Int.negSucc 6342912946059, Int.ofNat 6932106031705, Int.negSucc 7076757641643, Int.ofNat 6268610356344, Int.negSucc 4896600233761, Int.ofNat 2779403208917, Int.negSucc 327044100430,
    Int.negSucc 2100050897659, Int.ofNat 4276856012834, Int.negSucc 5446019601302, Int.ofNat 5780355002357, Int.negSucc 4712621365901, Int.ofNat 2804352805251, Int.negSucc 296686160739, Int.negSucc 2249001924654,
    Int.ofNat 3891094924328, Int.negSucc 4587226335591, Int.ofNat 3741165264455, Int.negSucc 1885010021556, Int.negSucc 371688844742, Int.ofNat 2494685991425, Int.negSucc 3430754288027, Int.ofNat 3142841193856,
    Int.negSucc 1759945565476, Int.negSucc 314362154275, Int.ofNat 1997137398354, Int.negSucc 2672180101359, Int.ofNat 2265239545893, Int.negSucc 694414010955, Int.negSucc 1193847403019, Int.ofNat 2126234286165,
    Int.negSucc 2049160934230, Int.ofNat 925445878827, Int.ofNat 984877908827, Int.negSucc 1587889225256, Int.ofNat 589811108623, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1375052935067, Int.negSucc 2730415195919, Int.ofNat 2506534836001, Int.negSucc 2246869713572, Int.ofNat 1764952531391, Int.negSucc 1261915966634, Int.ofNat 510389948241, Int.ofNat 225387350432,
    Int.negSucc 1223714309426, Int.ofNat 2131490592945, Int.negSucc 3274436348384, Int.ofNat 4201666951497, Int.negSucc 5265597410025, Int.ofNat 5945148621728, Int.negSucc 6581639808235, Int.ofNat 6669408353968,
    Int.negSucc 6490884316224, Int.ofNat 5704783267936, Int.negSucc 4490606855676, Int.ofNat 2843291037509, Int.negSucc 813786525096, Int.negSucc 1179353751577, Int.ofNat 3213877427800, Int.negSucc 4585870110054,
    Int.ofNat 5479090592364, Int.negSucc 5316875758225, Int.ofNat 4346076240994, Int.negSucc 2594066537034, Int.ofNat 302021014746, Int.ofNat 1818337929720, Int.negSucc 3624829748240, Int.ofNat 4339270501788,
    Int.negSucc 4004755634048, Int.ofNat 2644720775572, Int.negSucc 518184225293, Int.negSucc 1509414990702, Int.ofNat 3044995823301, Int.negSucc 3503361969201, Int.ofNat 2667141777309, Int.negSucc 1057701238190,
    Int.negSucc 889637370100, Int.ofNat 2439516057549, Int.negSucc 2720394237628, Int.ofNat 1949941768434, Int.negSucc 351435084734, Int.negSucc 1549869929492, Int.ofNat 2285262011293, Int.negSucc 1821668502501,
    Int.ofNat 699141132710, Int.ofNat 991084015518, Int.negSucc 1557352894002, Int.ofNat 589811108623, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2089381757353, Int.negSucc 4314931959638, Int.ofNat 4341853525592, Int.negSucc 4629877520536, Int.ofNat 4797721965395, Int.negSucc 5189489592945, Int.ofNat 5437617256002, Int.negSucc 5837918399014,
    Int.ofNat 6058066481732, Int.negSucc 6316249857874, Int.ofNat 6350728764875, Int.negSucc 6270597975441, Int.ofNat 5935922214168, Int.negSucc 5325223278370, Int.ofNat 4479651692651, Int.negSucc 3252908433823,
    Int.ofNat 1909246886605, Int.negSucc 224417184381, Int.negSucc 1334427078418, Int.ofNat 2986119052575, Int.negSucc 4190266095280, Int.ofNat 5076662887698, Int.negSucc 5272362729299, Int.ofNat 4794307402062,
    Int.negSucc 3683896468696, Int.ofNat 1920186161985, Int.negSucc 401158921, Int.negSucc 2008195803748, Int.ofNat 3481844072358, Int.negSucc 4236896838725, Int.ofNat 4072930297510, Int.negSucc 2886296958913,
    Int.ofNat 1137451619227, Int.ofNat 906764975175, Int.negSucc 2612218848671, Int.ofNat 3408857479212, Int.negSucc 3251834480351, Int.ofNat 1963647872733, Int.negSucc 84060656117, Int.negSucc 1599531002690,
    Int.ofNat 2786436918985, Int.negSucc 2636297693578, Int.ofNat 1390997802307, Int.ofNat 192607711443, Int.negSucc 1870901551656, Int.ofNat 2352435966675, Int.negSucc 1501097963811, Int.ofNat 371377143903,
    Int.ofNat 997987626957, Int.negSucc 1469200843398, Int.ofNat 567554085656, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2945246474561, Int.ofNat 5913355381081, Int.negSucc 5839522527782, Int.ofNat 5806806056267, Int.negSucc 5649907428024, Int.ofNat 5520974113798, Int.negSucc 5217397838708, Int.ofNat 4923074345251,
    Int.negSucc 4392660224371, Int.ofNat 3854946260340, Int.negSucc 3032481371488, Int.ofNat 2203053570817, Int.negSucc 1090192497964, Int.ofNat 8045726313, Int.ofNat 1263552103267, Int.negSucc 2412688627395,
    Int.ofNat 3540992947548, Int.negSucc 4407847328901, Int.ofNat 4962638730920, Int.negSucc 5122996746369, Int.ofNat 4726154637978, Int.negSucc 3910359542197, Int.ofNat 2533657394222, Int.negSucc 925491335621,
    Int.negSucc 867927146138, Int.ofNat 2492134298498, Int.negSucc 3661779304540, Int.ofNat 4241451879921, Int.negSucc 3916591658603, Int.ofNat 2898598961896, Int.negSucc 1238769960572, Int.negSucc 679451109469,
    Int.ofNat 2277503194286, Int.negSucc 3377477248629, Int.ofNat 3382136442765, Int.negSucc 2477975804390, Int.ofNat 917326124874, Int.ofNat 1034259995242, Int.negSucc 2302555075255, Int.ofNat 2843231363872,
    Int.negSucc 2263353235528, Int.ofNat 635655735989, Int.ofNat 849414963946, Int.negSucc 2070538830637, Int.ofNat 2250176222705, Int.negSucc 1114323481586, Int.ofNat 2737715490, Int.ofNat 996449291344,
    Int.negSucc 1333163728268, Int.ofNat 525513042274, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 819327255653, Int.negSucc 1562529207234, Int.ofNat 1465021755601, Int.negSucc 1216805724877, Int.ofNat 938990742059, Int.negSucc 518386028335, Int.ofNat 56519339080, Int.ofNat 524343197297,
    Int.negSucc 1151798091415, Int.ofNat 1844823259422, Int.negSucc 2569491758548, Int.ofNat 3264274676403, Int.negSucc 3941613086098, Int.ofNat 4451869680594, Int.negSucc 4857466528798, Int.ofNat 4945878605588,
    Int.negSucc 4824413730978, Int.ofNat 4291398833388, Int.negSucc 3479875330821, Int.ofNat 2314006367369, Int.negSucc 916145644016, Int.negSucc 561187167672, Int.ofNat 2054131959569, Int.negSucc 3192021518786,
    Int.ofNat 4005761208073, Int.negSucc 4114534500162, Int.ofNat 3632796894802, Int.negSucc 2517820511874, Int.ofNat 892056301881, Int.ofNat 749391840366, Int.negSucc 2367559830948, Int.ofNat 3238824020516,
    Int.negSucc 3415467490604, Int.ofNat 2714346654505, Int.negSucc 1183598907821, Int.negSucc 393992725534, Int.ofNat 2016519219097, Int.negSucc 2735638203130, Int.ofNat 2486582867725, Int.negSucc 1545251532298,
    Int.negSucc 193790178656, Int.ofNat 1463445788656, Int.negSucc 2088395211927, Int.ofNat 1951703245698, Int.negSucc 697364532366, Int.negSucc 344490241981, Int.ofNat 976765726150, Int.negSucc 1163488344670,
    Int.ofNat 468184346753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r0_e0_M : List (List Int) := bx_LHB_4_r0_e0_p0 ++ bx_LHB_4_r0_e0_p1 ++ bx_LHB_4_r0_e0_p2 ++ bx_LHB_4_r0_e0_p3 ++ bx_LHB_4_r0_e0_p4 ++ bx_LHB_4_r0_e0_p5 ++ bx_LHB_4_r0_e0_p6
private def bx_LHB_4_r0_e0 : List (List Int) × Nat := (bx_LHB_4_r0_e0_M, 1238790710922104)
private def bx_LHB_4_r0 : List (List (List Int) × Nat) := [bx_LHB_4_r0_e0]

private def bx_LHB_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 135822395046017324, Int.negSucc 195036902927515421, Int.ofNat 6634569677210537, Int.ofNat 193785502953687006, Int.negSucc 305943444505888947, Int.ofNat 284067594092962831, Int.negSucc 156498439916960130, Int.ofNat 1569713643503392,
    Int.ofNat 101130475128235797, Int.negSucc 112611038621988511, Int.ofNat 46750860610384284, Int.ofNat 48309287933540179, Int.negSucc 122650631261463810, Int.ofNat 149665898429550980, Int.negSucc 131980760883419634, Int.ofNat 90585220135124677,
    Int.negSucc 48382410601577744, Int.ofNat 18908342423801790, Int.negSucc 4294296842809670, Int.negSucc 202574955277056, Int.ofNat 414998465704833, Int.ofNat 55442226153522, Int.negSucc 125205743572966, Int.negSucc 21559256205258,
    Int.ofNat 82514894721940, Int.negSucc 29522636402769, Int.negSucc 26444625976106, Int.ofNat 28079119445689, Int.negSucc 3857133153136, Int.negSucc 4733799265090, Int.negSucc 5287544692264, Int.ofNat 12284580486922,
    Int.negSucc 3958360909908, Int.negSucc 10601773899236, Int.ofNat 16120718972251, Int.negSucc 8859328749049, Int.negSucc 3161379679530, Int.ofNat 9771020525255, Int.negSucc 8005061448428, Int.ofNat 2322478249543,
    Int.ofNat 2251382863898, Int.negSucc 3583306817919, Int.ofNat 2721981950599, Int.negSucc 1548341735599, Int.ofNat 274233057747, Int.ofNat 1239993061022, Int.negSucc 2212899038321, Int.ofNat 1882618139000,
    Int.negSucc 157352420734, Int.negSucc 1859134931720, Int.ofNat 2195941994972, Int.negSucc 479042216788, Int.negSucc 1376744008750, Int.ofNat 1737301140559, Int.negSucc 541774757849, Int.negSucc 1065620845577,
    Int.ofNat 1473384914543, Int.negSucc 263884465451, Int.negSucc 1075219325539, Int.ofNat 1008608690087, Int.ofNat 176637764191, Int.negSucc 890691055955, Int.ofNat 435104576037, Int.ofNat 319843250509,
    Int.negSucc 456687249862, Int.ofNat 149434023008, Int.ofNat 129814566819, Int.negSucc 247274446401, Int.ofNat 171216031870, Int.ofNat 48445636093, Int.negSucc 67530568325, Int.ofNat 68082761489,
    Int.negSucc 74114771328, Int.ofNat 315386596, Int.negSucc 23431908887, Int.negSucc 7761176411, Int.negSucc 3957452504, Int.negSucc 2234848374, Int.negSucc 411932512, Int.negSucc 309395873
],
  [
    Int.negSucc 195036902927515421, Int.ofNat 250642368537749241, Int.ofNat 89696350671998481, Int.negSucc 443825301931310096, Int.ofNat 625673354156039461, Int.negSucc 554309875151753385, Int.ofNat 289652537728529917, Int.ofNat 15511796314552562,
    Int.negSucc 209731077832892509, Int.ofNat 222425845164295090, Int.negSucc 85527509231149211, Int.negSucc 104354993572091451, Int.ofNat 249599490370418879, Int.negSucc 299753083543134472, Int.ofNat 261881631943681429, Int.negSucc 178386271936451925,
    Int.ofNat 94513763068266872, Int.negSucc 36507375596707826, Int.ofNat 8049423764061343, Int.ofNat 532702693914046, Int.negSucc 824356384916611, Int.negSucc 123896030317526, Int.ofNat 248885961443232, Int.ofNat 47584198735016,
    Int.negSucc 165210023884628, Int.ofNat 56946396898626, Int.ofNat 53907699590058, Int.negSucc 55600628667145, Int.ofNat 7009128605977, Int.ofNat 9514626972670, Int.ofNat 10868118411847, Int.negSucc 24651255929586,
    Int.ofNat 7684245117913, Int.ofNat 21372146380990, Int.negSucc 32177722006000, Int.ofNat 17480069032322, Int.ofNat 6456168434762, Int.negSucc 19470902137427, Int.ofNat 15858410529883, Int.negSucc 4542722953416,
    Int.negSucc 4429067362850, Int.ofNat 7065246211709, Int.negSucc 5387795829348, Int.ofNat 3163856415389, Int.negSucc 666788936740, Int.negSucc 2468003853789, Int.ofNat 4495668035646, Int.negSucc 3893404112956,
    Int.ofNat 334442063464, Int.ofNat 3853306832098, Int.negSucc 4489067874205, Int.ofNat 956405911563, Int.ofNat 2911677609985, Int.negSucc 3575909964776, Int.ofNat 958347550214, Int.ofNat 2266257625655,
    Int.negSucc 2923849226747, Int.ofNat 384526179766, Int.ofNat 2221242358053, Int.negSucc 1839832075395, Int.negSucc 418181712313, Int.ofNat 1597505049463, Int.negSucc 862299087510, Int.negSucc 464735755706,
    Int.ofNat 1001026259871, Int.negSucc 404485811945, Int.negSucc 399546479172, Int.ofNat 508666451502, Int.negSucc 189748926948, Int.ofNat 52994356262, Int.ofNat 188404130078, Int.negSucc 183929107325,
    Int.ofNat 52833088432, Int.negSucc 91241772183, Int.negSucc 16904711057, Int.negSucc 20450109994, Int.negSucc 9339465464, Int.negSucc 2676772330, Int.negSucc 1776320619, Int.negSucc 223795670
],
  [
    Int.ofNat 6634569677210537, Int.ofNat 89696350671998481, Int.negSucc 333964695880108594, Int.ofNat 566230007068721007, Int.negSucc 639508032316888718, Int.ofNat 500931024900423753, Int.negSucc 218026601256202601, Int.negSucc 68201089221767846,
    Int.ofNat 228125206362689411, Int.negSucc 211421680732672213, Int.ofNat 60823637347129915, Int.ofNat 127084666739950185, Int.negSucc 261584436687181205, Int.ofNat 300276576980122157, Int.negSucc 255292463794933373, Int.ofNat 170012582345221717,
    Int.negSucc 87897390181921482, Int.ofNat 32730547241473844, Int.negSucc 6530811558362571, Int.negSucc 872190971026636, Int.ofNat 797166995198087, Int.ofNat 161991230705133, Int.negSucc 242616931279907, Int.negSucc 61122685685640,
    Int.ofNat 165419881034031, Int.negSucc 50280563866552, Int.negSucc 57217983704743, Int.ofNat 54421254780858, Int.negSucc 5388721461993, Int.negSucc 9334529916186, Int.negSucc 11713952147938, Int.ofNat 24466455383717,
    Int.negSucc 6478490497610, Int.negSucc 22411486196167, Int.ofNat 32126965081305, Int.negSucc 16614832056935, Int.negSucc 7349175224888, Int.ofNat 19796155701731, Int.negSucc 15617276076225, Int.ofNat 4124764758248,
    Int.ofNat 4792964956925, Int.negSucc 7189997256973, Int.ofNat 5351073667954, Int.negSucc 2986892613230, Int.ofNat 420469291196, Int.ofNat 2594707388097, Int.negSucc 4456785038799, Int.ofNat 3676699555188,
    Int.negSucc 153315030113, Int.negSucc 3816708841761, Int.ofNat 4333945971533, Int.negSucc 812971777024, Int.negSucc 2840647938200, Int.ofNat 3437746996972, Int.negSucc 975361226986, Int.negSucc 2201827087098,
    Int.ofNat 2913167481839, Int.negSucc 437504166257, Int.negSucc 2188789655477, Int.ofNat 1972481378981, Int.ofNat 410564480463, Int.negSucc 1788662724619, Int.ofNat 836947203605, Int.ofNat 669263093834,
    Int.negSucc 912433094353, Int.ofNat 277320773107, Int.ofNat 273464773994, Int.negSucc 491417586053, Int.ofNat 335731003517, Int.ofNat 102371751273, Int.negSucc 138445757558, Int.ofNat 134256071687,
    Int.negSucc 146942218557, Int.negSucc 324539129, Int.negSucc 45907173691, Int.negSucc 15421482880, Int.negSucc 7681045302, Int.negSucc 4371474089, Int.negSucc 792416606, Int.negSucc 598665965
],
  [
    Int.ofNat 193785502953687006, Int.negSucc 443825301931310096, Int.ofNat 566230007068721007, Int.negSucc 647520859555830178, Int.ofNat 593023863071890835, Int.negSucc 385717302727478939, Int.ofNat 99941833021132716, Int.ofNat 142983741348521709,
    Int.negSucc 245536225710618601, Int.ofNat 185247718716392980, Int.negSucc 17826239736624731, Int.negSucc 162974643396511655, Int.ofNat 278464808743780874, Int.negSucc 298785087713557882, Int.ofNat 243272489852981366, Int.negSucc 156066928788050340,
    Int.ofNat 77353508680298388, Int.negSucc 26934836935112660, Int.ofNat 4315786184894622, Int.ofNat 1304068857446747, Int.negSucc 720938164743434, Int.negSucc 222923070934478, Int.ofNat 228602878134980, Int.ofNat 83065660675358,
    Int.negSucc 164306513733038, Int.ofNat 39135367719524, Int.ofNat 61961685639859, Int.negSucc 51761424056571, Int.ofNat 2455143984760, Int.ofNat 9078404166743, Int.ofNat 13121517431840, Int.negSucc 24313484210210,
    Int.ofNat 4754373769170, Int.ofNat 23711870961530, Int.negSucc 31836742350751, Int.ofNat 15224289586254, Int.ofNat 8479001088021, Int.negSucc 19917826507770, Int.ofNat 15033600480226, Int.negSucc 3496043926075,
    Int.negSucc 4994805463611, Int.ofNat 7092471026881, Int.negSucc 5187647989170, Int.ofNat 2934525979261, Int.negSucc 413079845771, Int.negSucc 2684770712900, Int.ofNat 4542711173345, Int.negSucc 3710277729608,
    Int.ofNat 22216713591, Int.ofNat 4036460342369, Int.negSucc 4368918391616, Int.ofNat 675049287651, Int.ofNat 3075166793600, Int.negSucc 3505521786994, Int.ofNat 749474435989, Int.ofNat 2407658669613,
    Int.negSucc 2860837693859, Int.ofNat 205510139860, Int.ofNat 2304345307889, Int.negSucc 1751718375871, Int.negSucc 543553182433, Int.ofNat 1611484810877, Int.negSucc 783011157883, Int.negSucc 520271638181,
    Int.ofNat 988778062349, Int.negSucc 367996646765, Int.negSucc 422841580965, Int.ofNat 510525144921, Int.negSucc 172284534674, Int.ofNat 39250102317, Int.ofNat 189315110661, Int.negSucc 184168444254,
    Int.ofNat 49094738131, Int.negSucc 88473688762, Int.negSucc 17312736563, Int.negSucc 19430746571, Int.negSucc 9048675759, Int.negSucc 2497846910, Int.negSucc 1679581949, Int.negSucc 205088917
],
  [
    Int.negSucc 305943444505888947, Int.ofNat 625673354156039461, Int.negSucc 639508032316888718, Int.ofNat 593023863071890835, Int.negSucc 443155364695625288, Int.ofNat 205081806869968882, Int.ofNat 46323920781797722, Int.negSucc 216263114392518411,
    Int.ofNat 243974197875641138, Int.negSucc 135518352074674256, Int.negSucc 43643071286741474, Int.ofNat 207891316325515351, Int.negSucc 295537047766442762, Int.ofNat 292155272620706886, Int.negSucc 224710001168038900, Int.ofNat 136828786110685121,
    Int.negSucc 63685122959495667, Int.ofNat 19841537389343768, Int.negSucc 1824327259602669, Int.negSucc 1667463236758961, Int.ofNat 568118205940904, Int.ofNat 297639951116335, Int.negSucc 200891195151293, Int.negSucc 112371736798860,
    Int.ofNat 159928594414552, Int.negSucc 23128379941804, Int.negSucc 67706075063523, Int.ofNat 47809416819180, Int.ofNat 1129831561933, Int.negSucc 8231111973384, Int.negSucc 15053140985633, Int.ofNat 23656731803459,
    Int.negSucc 1976113450259, Int.negSucc 25737951297978, Int.ofNat 31378060842310, Int.negSucc 13159196905040, Int.negSucc 10277684899390, Int.ofNat 20327609706504, Int.negSucc 14320819556618, Int.ofNat 2584118147183,
    Int.ofNat 5587103578397, Int.negSucc 7204107685673, Int.ofNat 5054077593124, Int.negSucc 2653783207877, Int.ofNat 37335425821, Int.ofNat 2925093456038, Int.negSucc 4523665931193, Int.ofNat 3388157355629,
    Int.ofNat 330856099385, Int.negSucc 4085553848203, Int.ofNat 4132261308250, Int.negSucc 375084413187, Int.negSucc 3081834730968, Int.ofNat 3306104033334, Int.negSucc 646851201619, Int.negSucc 2398753203272,
    Int.ofNat 2795195239174, Int.negSucc 165652429323, Int.negSucc 2290025613188, Int.ofNat 1827672981168, Int.ofNat 578724639801, Int.negSucc 1800439346362, Int.ofNat 733797698005, Int.ofNat 753634009083,
    Int.negSucc 905295204130, Int.ofNat 212169097262, Int.ofNat 313397582707, Int.negSucc 480198613831, Int.ofNat 314939457519, Int.ofNat 118093474983, Int.negSucc 148020838126, Int.ofNat 128331267214,
    Int.negSucc 142954937078, Int.negSucc 3053613432, Int.negSucc 43108135494, Int.negSucc 15090920448, Int.negSucc 7012641368, Int.negSucc 4084366538, Int.negSucc 704233606, Int.negSucc 541440092
],
  [
    Int.ofNat 284067594092962831, Int.negSucc 554309875151753385, Int.ofNat 500931024900423753, Int.negSucc 385717302727478939, Int.ofNat 205081806869968882, Int.ofNat 5866125654459469, Int.negSucc 180954781153858812, Int.ofNat 255926756830717947,
    Int.negSucc 205163844551696523, Int.ofNat 57417821310889596, Int.ofNat 119537627623451111, Int.negSucc 254572453025493941, Int.ofNat 306552794175511386, Int.negSucc 276992150298664386, Int.ofNat 198893493707260862, Int.negSucc 113126961265772145,
    Int.ofNat 48106696499963050, Int.negSucc 12379355593961366, Int.negSucc 463991732017094, Int.ofNat 1807741587034867, Int.negSucc 327917527168374, Int.negSucc 369401052094897, Int.ofNat 154055298514035, Int.ofNat 145816928425940,
    Int.negSucc 149432620923528, Int.ofNat 2713820603032, Int.ofNat 72875192833856, Int.negSucc 41563511963910, Int.negSucc 5550645842748, Int.ofNat 6846270022251, Int.ofNat 17373229935419, Int.negSucc 22626125818549,
    Int.negSucc 1419961618508, Int.ofNat 27754801178812, Int.negSucc 30356888892759, Int.ofNat 10463632930059, Int.ofNat 12199757378192, Int.negSucc 20354922146389, Int.ofNat 13165864526613, Int.negSucc 1454205655817,
    Int.negSucc 5973628046897, Int.ofNat 7040468491732, Int.negSucc 4754283753189, Int.ofNat 2467852289279, Int.ofNat 94090760039, Int.negSucc 3090193055746, Int.ofNat 4582977599397, Int.negSucc 3297126918495,
    Int.negSucc 600592553394, Int.ofNat 4346779134930, Int.negSucc 4072080836814, Int.ofNat 109237833595, Int.ofNat 3358335135640, Int.negSucc 3321749445156, Int.ofNat 326892418463, Int.ofNat 2657989319852,
    Int.negSucc 2701330495720, Int.negSucc 151347463814, Int.ofNat 2441816025854, Int.negSucc 1557226833296, Int.negSucc 785427337602, Int.ofNat 1621653536006, Int.negSucc 618232231725, Int.negSucc 624341028792,
    Int.ofNat 954936505360, Int.negSucc 293000167575, Int.negSucc 464803260425, Int.ofNat 510617197148, Int.negSucc 137090882391, Int.ofNat 12411824309, Int.ofNat 189900127360, Int.negSucc 183883041378,
    Int.ofNat 41795578095, Int.negSucc 83002631141, Int.negSucc 17963401807, Int.negSucc 17505653551, Int.negSucc 8469383448, Int.negSucc 2170137416, Int.negSucc 1497893414, Int.negSucc 171772229
],
  [
    Int.negSucc 156498439916960130, Int.ofNat 289652537728529917, Int.negSucc 218026601256202601, Int.ofNat 99941833021132716, Int.ofNat 46323920781797722, Int.negSucc 180954781153858812, Int.ofNat 254707780095346453, Int.negSucc 233555302533831062,
    Int.ofNat 119906113175748419, Int.ofNat 44871354689296651, Int.negSucc 199638208454933244, Int.ofNat 292898210212815476, Int.negSucc 304878588296930447, Int.ofNat 250747849363687453, Int.negSucc 166186719370577385, Int.ofNat 86566520374919184,
    Int.negSucc 32201496187054799, Int.ofNat 5556040850526078, Int.ofNat 2116533068451839, Int.negSucc 1631654235482982, Int.ofNat 23832546158462, Int.ofNat 412395385802623, Int.negSucc 83796199578375, Int.negSucc 178347371459200,
    Int.ofNat 130115446951446, Int.ofNat 21333182809672, Int.negSucc 76220946711012, Int.ofNat 33286113360549, Int.ofNat 9774435488033, Int.negSucc 4278719597838, Int.negSucc 19965206959100, Int.ofNat 20625571875405,
    Int.ofNat 5895906393077, Int.negSucc 30122334218319, Int.ofNat 28835241982200, Int.negSucc 7079676009189, Int.negSucc 14558039771119, Int.ofNat 20458164726561, Int.negSucc 11833883176279, Int.ofNat 130337048015,
    Int.ofNat 6648937846841, Int.negSucc 7055407162050, Int.ofNat 4509718521403, Int.negSucc 2090018729594, Int.negSucc 594260636113, Int.ofNat 3423858660411, Int.negSucc 4546158742361, Int.ofNat 2836713722354,
    Int.ofNat 1127096313283, Int.negSucc 4439787346511, Int.ofNat 3708507178116, Int.ofNat 353387740974, Int.negSucc 3411737353925, Int.ofNat 3020118871336, Int.negSucc 93171686340, Int.negSucc 2674046195470,
    Int.ofNat 2544361597775, Int.ofNat 285500774323, Int.negSucc 2411222110557, Int.ofNat 1554177780875, Int.ofNat 843631337242, Int.negSucc 1786734829487, Int.ofNat 552669104070, Int.ofNat 878488670757,
    Int.negSucc 879409199347, Int.ofNat 102958346048, Int.ofNat 374277686095, Int.negSucc 455742466216, Int.ofNat 278306709517, Int.ofNat 141788475690, Int.negSucc 162041899961, Int.ofNat 117901369379,
    Int.negSucc 135949353034, Int.negSucc 7146694247, Int.negSucc 38682664035, Int.negSucc 14457985891, Int.negSucc 6003725832, Int.negSucc 3631672380, Int.negSucc 576133274, Int.negSucc 455984569
],
  [
    Int.ofNat 1569713643503392, Int.ofNat 15511796314552562, Int.negSucc 68201089221767846, Int.ofNat 142983741348521709, Int.negSucc 216263114392518411, Int.ofNat 255926756830717947, Int.negSucc 233555302533831062, Int.ofNat 140382470899633917,
    Int.ofNat 3656148365649261, Int.negSucc 155611726442898178, Int.ofNat 268353740937562405, Int.negSucc 311976296575674234, Int.ofNat 285477613750947375, Int.negSucc 212980518486501434, Int.ofNat 128530066997788746, Int.negSucc 59532871992363110,
    Int.ofNat 17727766678315635, Int.negSucc 267109974370788, Int.negSucc 2859890094020115, Int.ofNat 1146888790521169, Int.ofNat 285297359217307, Int.negSucc 400152122305422, Int.negSucc 7056362557371, Int.ofNat 201619966651111,
    Int.negSucc 99512482356310, Int.negSucc 46806913875957, Int.ofNat 75633561422520, Int.negSucc 22453427030789, Int.negSucc 13600252905260, Int.ofNat 693240550430, Int.ofNat 22354088230068, Int.negSucc 17620749040708,
    Int.negSucc 10935194011082, Int.ofNat 31925589467743, Int.negSucc 26290537444089, Int.ofNat 3024784629490, Int.ofNat 16789397500818, Int.negSucc 19913167022901, Int.ofNat 9956207524737, Int.ofNat 1389305270816,
    Int.negSucc 7051489678407, Int.ofNat 6727412005083, Int.negSucc 4044942548552, Int.ofNat 1755669151021, Int.ofNat 845983131403, Int.negSucc 3617112803246, Int.ofNat 4506393477041, Int.negSucc 2572881592242,
    Int.negSucc 1510155187002, Int.ofNat 4662870261236, Int.negSucc 3496899826316, Int.negSucc 728437993703, Int.ofNat 3666034881451, Int.negSucc 2946062765807, Int.negSucc 305792588960, Int.ofNat 2945720223574,
    Int.negSucc 2384236177528, Int.negSucc 672987854165, Int.ofNat 2573058474807, Int.negSucc 1226224787757, Int.negSucc 1119518598638, Int.ofNat 1593034299956, Int.negSucc 360307376863, Int.negSucc 760729438642,
    Int.ofNat 882230537418, Int.negSucc 177275224303, Int.negSucc 515594243358, Int.ofNat 502022781335, Int.negSucc 84367563987, Int.negSucc 25879359123, Int.ofNat 187852661105, Int.negSucc 181678037413,
    Int.ofNat 31374906126, Int.negSucc 75008108758, Int.negSucc 18556209238, Int.negSucc 14891338494, Int.negSucc 7614674486, Int.negSucc 1747208125, Int.negSucc 1253609736, Int.negSucc 130753765
]
]

private def bx_LHB_4_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 101130475128235797, Int.negSucc 209731077832892509, Int.ofNat 228125206362689411, Int.negSucc 245536225710618601, Int.ofNat 243974197875641138, Int.negSucc 205163844551696523, Int.ofNat 119906113175748419, Int.ofNat 3656148365649261,
    Int.negSucc 139088809498967165, Int.ofNat 250747260023006874, Int.negSucc 309093407547876483, Int.ofNat 303795220184969547, Int.negSucc 247131051078246314, Int.ofNat 166237631881217422, Int.negSucc 89462896123508223, Int.ofNat 34858780225831732,
    Int.negSucc 6272725304183158, Int.negSucc 2921229585141583, Int.ofNat 2666421477020934, Int.negSucc 472900963237616, Int.negSucc 517631773330844, Int.ofNat 314944145211064, Int.ofNat 107676737816885, Int.negSucc 206486190528443,
    Int.ofNat 57657606797717, Int.ofNat 70374075067745, Int.negSucc 69664238714236, Int.ofNat 10151420757051, Int.ofNat 15561102383338, Int.ofNat 4399914469310, Int.negSucc 24238471197032, Int.ofNat 13108637175791,
    Int.ofNat 16734167941801, Int.negSucc 33379528279866, Int.ofNat 22885076280207, Int.ofNat 1536310979791, Int.negSucc 19018197036862, Int.ofNat 19165399055411, Int.negSucc 7909743543226, Int.negSucc 2922326552548,
    Int.ofNat 7583106525338, Int.negSucc 6542094237440, Int.ofNat 3681094712393, Int.negSucc 1293821525880, Int.negSucc 1449021401564, Int.ofNat 3993255825288, Int.negSucc 4387253992861, Int.ofNat 1940632006432,
    Int.ofNat 2182310125249, Int.negSucc 4723608009270, Int.ofNat 2953724022425, Int.ofNat 1336535642040, Int.negSucc 3710263765554, Int.ofNat 2495537884678, Int.ofNat 670577960431, Int.negSucc 2938575379470,
    Int.ofNat 2092023088057, Int.ofNat 894291345663, Int.negSucc 2477992085301, Int.ofNat 1116075416229, Int.ofNat 1172544897476, Int.negSucc 1699612230267, Int.ofNat 286921585196, Int.ofNat 1016548439010,
    Int.negSucc 815593894654, Int.negSucc 47576630343, Int.ofNat 446324444269, Int.negSucc 410688932551, Int.ofNat 223963842116, Int.ofNat 169405020265, Int.negSucc 177621767790, Int.ofNat 102473985085,
    Int.negSucc 125578665526, Int.negSucc 11934609419, Int.negSucc 32995942524, Int.negSucc 13436775981, Int.negSucc 4793082246, Int.negSucc 3053393766, Int.negSucc 431066857, Int.negSucc 355188718
],
  [
    Int.negSucc 112611038621988511, Int.ofNat 222425845164295090, Int.negSucc 211421680732672213, Int.ofNat 185247718716392980, Int.negSucc 135518352074674256, Int.ofNat 57417821310889596, Int.ofNat 44871354689296651, Int.negSucc 155611726442898178,
    Int.ofNat 250747260023006874, Int.negSucc 306726924708595350, Int.ofNat 310792109067132544, Int.negSucc 266912764597761384, Int.ofNat 193772554881779292, Int.negSucc 115953961591277993, Int.ofNat 53456437480425495, Int.negSucc 15164780888723075,
    Int.negSucc 1162238227171022, Int.ofNat 3939547334431137, Int.negSucc 1771744039840574, Int.negSucc 193765209626947, Int.ofNat 600435402596779, Int.negSucc 161939356153906, Int.negSucc 196667393735373, Int.ofNat 184222008035749,
    Int.negSucc 7225727157580, Int.negSucc 87549904439783, Int.ofNat 57103513942307, Int.ofNat 2798525887010, Int.negSucc 15243540416043, Int.negSucc 10285952161396, Int.ofNat 24676414285130, Int.negSucc 7047164746815,
    Int.negSucc 22557235374996, Int.ofNat 33416718761902, Int.negSucc 18075045853581, Int.negSucc 6553106414410, Int.ofNat 20706972628733, Int.negSucc 17511339240494, Int.ofNat 5306160028325, Int.ofNat 4567325797701,
    Int.negSucc 7775443215385, Int.ofNat 5966043846459, Int.negSucc 3045271555874, Int.ofNat 801228943773, Int.ofNat 1807269922525, Int.negSucc 4139465263921, Int.ofNat 4149415421588, Int.negSucc 1454657912564,
    Int.negSucc 2620861856286, Int.ofNat 4788815387305, Int.negSucc 2527276842106, Int.negSucc 1773769411425, Int.ofNat 3844342918780, Int.negSucc 2284803637357, Int.negSucc 1110846405871, Int.ofNat 3152475878502,
    Int.negSucc 1836683788223, Int.negSucc 1314393492531, Int.ofNat 2603649381092, Int.negSucc 731236722295, Int.negSucc 1494943618171, Int.ofNat 1476886980312, Int.negSucc 9835032440, Int.negSucc 900731404337,
    Int.ofNat 749214903749, Int.negSucc 21962197974, Int.negSucc 559607855747, Int.ofNat 475472261675, Int.negSucc 16121216597, Int.negSucc 72440009547, Int.ofNat 180203399942, Int.negSucc 175814025890,
    Int.ofNat 18662840070, Int.negSucc 64862056922, Int.negSucc 18718605623, Int.negSucc 11883033398, Int.negSucc 6521686885, Int.negSucc 1294011721, Int.negSucc 976870756, Int.negSucc 89651392
],
  [
    Int.ofNat 46750860610384284, Int.negSucc 85527509231149211, Int.ofNat 60823637347129915, Int.negSucc 17826239736624731, Int.negSucc 43643071286741474, Int.ofNat 119537627623451111, Int.negSucc 199638208454933244, Int.ofNat 268353740937562405,
    Int.negSucc 309093407547876483, Int.ofNat 310792109067132544, Int.negSucc 273260663448125913, Int.ofNat 208051948578771432, Int.negSucc 133911948823383771, Int.ofNat 69095704449510948, Int.negSucc 24669851386151490, Int.ofNat 2087574801273822,
    Int.ofNat 4473459321341087, Int.negSucc 3243909133025463, Int.ofNat 599765204991891, Int.ofNat 650762983180077, Int.negSucc 503310139267976, Int.negSucc 26671338931287, Int.ofNat 249288204985380, Int.negSucc 132356842737132,
    Int.negSucc 44256860380606, Int.ofNat 93532601863705, Int.negSucc 38389782062654, Int.negSucc 13964264029066, Int.ofNat 11355377296350, Int.ofNat 16788865928295, Int.negSucc 23266834972658, Int.negSucc 604357886826,
    Int.ofNat 28114635178628, Int.negSucc 32157112955844, Int.ofNat 12304828439418, Int.ofNat 11508830018101, Int.negSucc 21757755243383, Int.ofNat 15419255449906, Int.negSucc 2680586034179, Int.negSucc 5941158070328,
    Int.ofNat 7897818086308, Int.negSucc 5503763873158, Int.ofNat 2574348661817, Int.negSucc 278173309471, Int.negSucc 2459617944047, Int.ofNat 4461684925101, Int.negSucc 3861965598030, Int.ofNat 644195931946,
    Int.ofNat 3352961368974, Int.negSucc 4706418925033, Int.ofNat 1772458758653, Int.ofNat 2460939129255, Int.negSucc 3798711996966, Int.ofNat 1654090640869, Int.ofNat 1576791213074, Int.negSucc 3057348769310,
    Int.ofNat 1374133367713, Int.ofNat 1595396582923, Int.negSucc 2387502241643, Int.ofNat 490866314646, Int.ofNat 1503763452867, Int.negSucc 1480497848765, Int.negSucc 58216567414, Int.ofNat 1124984144180,
    Int.negSucc 692016975009, Int.negSucc 228798243196, Int.ofNat 514156416039, Int.negSucc 337683264605, Int.ofNat 151446041513, Int.ofNat 195012578944, Int.negSucc 190912712748, Int.ofNat 81997012707,
    Int.negSucc 111709669405, Int.negSucc 16543280806, Int.negSucc 26552547771, Int.negSucc 11973145732, Int.negSucc 3539119153, Int.negSucc 2405298375, Int.negSucc 292102203, Int.negSucc 253355854
],
  [
    Int.ofNat 48309287933540179, Int.negSucc 104354993572091451, Int.ofNat 127084666739950185, Int.negSucc 162974643396511655, Int.ofNat 207891316325515351, Int.negSucc 254572453025493941, Int.ofNat 292898210212815476, Int.negSucc 311976296575674234,
    Int.ofNat 303795220184969547, Int.negSucc 266912764597761384, Int.ofNat 208051948578771432, Int.negSucc 140232114938904891, Int.ofNat 77975684774062221, Int.negSucc 31921578947253162, Int.ofNat 5593487731684690, Int.ofNat 4264092916271975,
    Int.negSucc 4494415686108076, Int.ofNat 1660903736578669, Int.ofNat 391962691384726, Int.negSucc 774331180290036, Int.ofNat 261718241541097, Int.ofNat 196440807776263, Int.negSucc 244706259101667, Int.ofNat 56593718746189,
    Int.ofNat 86894874759434, Int.negSucc 85203073112602, Int.ofNat 15758565522010, Int.ofNat 21222658982938, Int.negSucc 4260279716986, Int.negSucc 22224646047261, Int.ofNat 18878673013423, Int.ofNat 9527503043922,
    Int.negSucc 32417471334065, Int.ofNat 28625868234868, Int.negSucc 5232121449479, Int.negSucc 16285273180925, Int.ofNat 21793201915346, Int.negSucc 12355347562331, Int.negSucc 315001424368, Int.ofNat 7279737110647,
    Int.negSucc 7666094666093, Int.ofNat 4667636669754, Int.negSucc 1801083326425, Int.negSucc 369460964567, Int.ofNat 2884510430382, Int.negSucc 4451098075917, Int.ofNat 3319526510033, Int.ofNat 80432931479,
    Int.negSucc 3735573284823, Int.ofNat 4466263834178, Int.negSucc 1093805231248, Int.negSucc 2866155834096, Int.ofNat 3689179747937, Int.negSucc 1270557748670, Int.negSucc 1983335185533, Int.ofNat 3115628997527,
    Int.negSucc 1005836403896, Int.negSucc 1974329564348, Int.ofNat 2413213127941, Int.negSucc 71700163904, Int.negSucc 1823504312073, Int.ofNat 1220824681906, Int.ofNat 410403998680, Int.negSucc 1001334643638,
    Int.ofNat 537686405721, Int.ofNat 163602939110, Int.negSucc 576105586263, Int.ofNat 421336384880, Int.ofNat 62216407453, Int.negSucc 122057220310, Int.ofNat 164058319051, Int.negSucc 164658667673,
    Int.ofNat 4976688193, Int.negSucc 53196697794, Int.negSucc 18101019802, Int.negSucc 8814576249, Int.negSucc 5262759601, Int.negSucc 872321208, Int.negSucc 700980690, Int.negSucc 54645124
],
  [
    Int.negSucc 122650631261463810, Int.ofNat 249599490370418879, Int.negSucc 261584436687181205, Int.ofNat 278464808743780874, Int.negSucc 295537047766442762, Int.ofNat 306552794175511386, Int.negSucc 304878588296930447, Int.ofNat 285477613750947375,
    Int.negSucc 247131051078246314, Int.ofNat 193772554881779292, Int.negSucc 133911948823383771, Int.ofNat 77975684774062221, Int.negSucc 34627290831036353, Int.ofNat 7849230029037652, Int.ofNat 3761747935189689, Int.negSucc 5310221038440873,
    Int.ofNat 2683766760301939, Int.negSucc 82134888765414, Int.negSucc 888433910872317, Int.ofNat 575358301691660, Int.ofNat 30614454168488, Int.negSucc 291941315458449, Int.ofNat 179364660470343, Int.ofNat 26235003892090,
    Int.negSucc 109247056649219, Int.ofNat 62232625799238, Int.ofNat 6636489208536, Int.negSucc 22120089867175, Int.negSucc 5713206822656, Int.ofNat 25565710067416, Int.negSucc 11624380305891, Int.negSucc 18806215558515,
    Int.ofNat 34679698213016, Int.negSucc 23095329660982, Int.negSucc 2225246724515, Int.ofNat 20002503075617, Int.negSucc 20556944637701, Int.ofNat 8846546348910, Int.ofNat 3003254265892, Int.negSucc 8014543343635,
    Int.ofNat 7179490465063, Int.negSucc 3930224245442, Int.ofNat 1255108805209, Int.ofNat 920466953897, Int.negSucc 3480027221885, Int.ofNat 4568022189015, Int.negSucc 2778338618000, Int.negSucc 1006997637063,
    Int.ofNat 4358047617510, Int.negSucc 4113368953822, Int.ofNat 159326431633, Int.ofNat 3492563340452, Int.negSucc 3461181632741, Int.ofNat 476776220715, Int.ofNat 2470273698410, Int.negSucc 2861849012982,
    Int.ofNat 374320078773, Int.ofNat 2255213159243, Int.negSucc 2026658734663, Int.negSucc 299030157220, Int.ofNat 1740726341266, Int.negSucc 1077661923875, Int.negSucc 452470641301, Int.ofNat 1147208056521,
    Int.negSucc 491793327974, Int.negSucc 417286118763, Int.ofNat 557111990334, Int.negSucc 232884131308, Int.ofNat 63544134791, Int.ofNat 211248246010, Int.negSucc 197607225905, Int.ofNat 57350562856,
    Int.negSucc 94680757340, Int.negSucc 20020743655, Int.negSucc 19955205379, Int.negSucc 10090200902, Int.negSucc 2389582239, Int.negSucc 1753615673, Int.negSucc 176788909, Int.negSucc 163176095
],
  [
    Int.ofNat 149665898429550980, Int.negSucc 299753083543134472, Int.ofNat 300276576980122157, Int.negSucc 298785087713557882, Int.ofNat 292155272620706886, Int.negSucc 276992150298664386, Int.ofNat 250747849363687453, Int.negSucc 212980518486501434,
    Int.ofNat 166237631881217422, Int.negSucc 115953961591277993, Int.ofNat 69095704449510948, Int.negSucc 31921578947253162, Int.ofNat 7849230029037652, Int.ofNat 3514456836955492, Int.negSucc 5686041754725474, Int.ofNat 3401707976361775,
    Int.negSucc 573351073851482, Int.negSucc 860649678367864, Int.ofNat 830291485022776, Int.negSucc 193879581316895, Int.negSucc 258661528748968, Int.ofNat 281440925663037, Int.negSucc 71155539455918, Int.negSucc 93986307577061,
    Int.ofNat 104893685713009, Int.negSucc 29578971100879, Int.negSucc 23173457093257, Int.ofNat 15733905191297, Int.ofNat 16176491683553, Int.negSucc 24670648867910, Int.ofNat 1129902763050, Int.ofNat 27451662470596,
    Int.negSucc 34025889122490, Int.ofNat 15205888257584, Int.ofNat 9978878339908, Int.negSucc 22570426751160, Int.ofNat 18074549673110, Int.negSucc 4714201971976, Int.negSucc 5639556064119, Int.ofNat 8564732864238,
    Int.negSucc 6440798936635, Int.ofNat 2933671305895, Int.negSucc 415171555185, Int.negSucc 1690894274454, Int.ofNat 3879298221778, Int.negSucc 4263981114881, Int.ofNat 1865173511925, Int.ofNat 1902488991609,
    Int.negSucc 4512166114013, Int.ofNat 3438005584576, Int.ofNat 731618519377, Int.negSucc 3718040084537, Int.ofNat 2993228874151, Int.ofNat 72413269703, Int.negSucc 2725251904133, Int.ofNat 2658330025970,
    Int.ofNat 90676918723, Int.negSucc 2479798788229, Int.ofNat 1884748993501, Int.ofNat 694547648149, Int.negSucc 1979230665404, Int.ofNat 789376095171, Int.ofNat 841023994886, Int.negSucc 1008824679195,
    Int.ofNat 244343747856, Int.ofNat 357246997875, Int.negSucc 542577952181, Int.ofNat 332936171947, Int.ofNat 140592709333, Int.negSucc 167474848257, Int.ofNat 137675859081, Int.negSucc 147262644817,
    Int.negSucc 7918529558, Int.negSucc 40913045417, Int.negSucc 16490661518, Int.negSucc 6004076547, Int.negSucc 3946456670, Int.negSucc 527470300, Int.negSucc 456297678, Int.negSucc 29058461
],
  [
    Int.negSucc 131980760883419634, Int.ofNat 261881631943681429, Int.negSucc 255292463794933373, Int.ofNat 243272489852981366, Int.negSucc 224710001168038900, Int.ofNat 198893493707260862, Int.negSucc 166186719370577385, Int.ofNat 128530066997788746,
    Int.negSucc 89462896123508223, Int.ofNat 53456437480425495, Int.negSucc 24669851386151490, Int.ofNat 5593487731684690, Int.ofNat 3761747935189689, Int.negSucc 5686041754725474, Int.ofNat 3657052564638381, Int.negSucc 879222448350080,
    Int.negSucc 779398834165893, Int.ofNat 991238832726665, Int.negSucc 406877729668840, Int.negSucc 169714812994270, Int.ofNat 339572783705445, Int.negSucc 175866179229418, Int.negSucc 42478704626078, Int.ofNat 125741087683223,
    Int.negSucc 74359749391288, Int.negSucc 4362288460020, Int.ofNat 29292927354624, Int.negSucc 3173818233896, Int.negSucc 24472464064431, Int.ofNat 18820687447880, Int.ofNat 10961954607461, Int.negSucc 33548966994387,
    Int.ofNat 29704852438980, Int.negSucc 5760118236401, Int.negSucc 16669131874917, Int.ofNat 23009466713664, Int.negSucc 14108863467440, Int.ofNat 514563252045, Int.ofNat 7546047762492, Int.negSucc 8281624301140,
    Int.ofNat 5349395458601, Int.negSucc 2019659465958, Int.negSucc 176304350612, Int.ofNat 2218795026003, Int.negSucc 4240257424738, Int.ofNat 3986163939502, Int.negSucc 1035640544427, Int.negSucc 2770942639982,
    Int.ofNat 4773916694772, Int.negSucc 2722160785780, Int.negSucc 1701245442336, Int.ofNat 4069052254414, Int.negSucc 2513568294180, Int.negSucc 925870007920, Int.ofNat 3092809213808, Int.negSucc 2196265836670,
    Int.negSucc 818459824522, Int.ofNat 2664387492087, Int.negSucc 1315167292026, Int.negSucc 1150415505793, Int.ofNat 1761272504787, Int.negSucc 476624045453, Int.negSucc 829512739152, Int.ofNat 1024083561102,
    Int.negSucc 214310018569, Int.negSucc 574670458770, Int.ofNat 552323494318, Int.negSucc 100328629820, Int.negSucc 32122677894, Int.ofNat 210698694513, Int.negSucc 193853530980, Int.ofNat 30692435358,
    Int.negSucc 75478746338, Int.negSucc 21547287703, Int.negSucc 13822548686, Int.negSucc 7915872062, Int.negSucc 1452794328, Int.negSucc 1164368051, Int.negSucc 93720269, Int.negSucc 93059264
],
  [
    Int.ofNat 90585220135124677, Int.negSucc 178386271936451925, Int.ofNat 170012582345221717, Int.negSucc 156066928788050340, Int.ofNat 136828786110685121, Int.negSucc 113126961265772145, Int.ofNat 86566520374919184, Int.negSucc 59532871992363110,
    Int.ofNat 34858780225831732, Int.negSucc 15164780888723075, Int.ofNat 2087574801273822, Int.ofNat 4264092916271975, Int.negSucc 5310221038440873, Int.ofNat 3401707976361775, Int.negSucc 879222448350080, Int.negSucc 738979995855546,
    Int.ofNat 1063302547090670, Int.negSucc 553867592311467, Int.negSucc 72672461649062, Int.ofNat 356136586432577, Int.negSucc 262967485113572, Int.ofNat 26739933442022, Int.ofNat 120776357670307, Int.negSucc 113392160912406,
    Int.ofNat 29000049629450, Int.ofNat 28466527876831, Int.negSucc 22533511586883, Int.negSucc 12144445914879, Int.ofNat 27173744524441, Int.negSucc 7564377784927, Int.negSucc 23309269310007, Int.ofNat 35916196975153,
    Int.negSucc 21868267790870, Int.negSucc 4467923269523, Int.ofNat 21825178025229, Int.negSucc 21546319388169, Int.ofNat 9326531660258, Int.ofNat 3479548223133, Int.negSucc 8880256741609, Int.ofNat 7776191011559,
    Int.negSucc 4249111244321, Int.ofNat 1046846980797, Int.ofNat 997646608801, Int.negSucc 3014041786960, Int.ofNat 4441642876073, Int.negSucc 3266989196562, Int.negSucc 191337186178, Int.ofNat 3632995403286,
    Int.negSucc 4497938073204, Int.ofNat 1587959259688, Int.ofNat 2633158170631, Int.negSucc 3941030671318, Int.ofNat 1648442111215, Int.ofNat 1553343177474, Int.negSucc 3054613785661, Int.ofNat 1662734270758,
    Int.ofNat 1305840250913, Int.negSucc 2601797113581, Int.ofNat 963934476771, Int.ofNat 1424550311799, Int.negSucc 1822012657992, Int.ofNat 194769645742, Int.ofNat 1179893454430, Int.negSucc 872112963510,
    Int.negSucc 105383693991, Int.ofNat 522368062189, Int.negSucc 441959988464, Int.ofNat 210813091186, Int.ofNat 204627746696, Int.negSucc 200289803956, Int.ofNat 101674607250, Int.negSucc 123921137986,
    Int.negSucc 18076253486, Int.negSucc 29088569155, Int.negSucc 13911745045, Int.negSucc 3695055733, Int.negSucc 2702758563, Int.negSucc 280365926, Int.negSucc 264011485, Int.negSucc 13120802
]
]

private def bx_LHB_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 48382410601577744, Int.ofNat 94513763068266872, Int.negSucc 87897390181921482, Int.ofNat 77353508680298388, Int.negSucc 63685122959495667, Int.ofNat 48106696499963050, Int.negSucc 32201496187054799, Int.ofNat 17727766678315635,
    Int.negSucc 6272725304183158, Int.negSucc 1162238227171022, Int.ofNat 4473459321341087, Int.negSucc 4494415686108076, Int.ofNat 2683766760301939, Int.negSucc 573351073851482, Int.negSucc 779398834165893, Int.ofNat 1063302547090670,
    Int.negSucc 605855955843318, Int.negSucc 11092057337804, Int.ofNat 351459085951197, Int.negSucc 319947726255725, Int.ofNat 92525293962528, Int.ofNat 98236565616210, Int.negSucc 138023314413188, Int.ofNat 65886973743533,
    Int.ofNat 14301931101985, Int.negSucc 35282425189820, Int.ofNat 5863519397868, Int.ofNat 24441324050172, Int.negSucc 22018856137671, Int.negSucc 7291216259593, Int.ofNat 32702241987501, Int.negSucc 32851708194805,
    Int.ofNat 10774796074288, Int.ofNat 14100538952735, Int.negSucc 24203718397849, Int.ofNat 17652903985819, Int.negSucc 3681418629397, Int.negSucc 6866567181144, Int.ofNat 9242090968450, Int.negSucc 6500414494491,
    Int.ofNat 2825891447065, Int.negSucc 100113909937, Int.negSucc 1626621767669, Int.ofNat 3420189072726, Int.negSucc 4326489496194, Int.ofNat 2441837252085, Int.ofNat 1214354433784, Int.negSucc 4145389731586,
    Int.ofNat 4134842899897, Int.negSucc 539172139707, Int.negSucc 3359942421638, Int.ofNat 3779429883998, Int.negSucc 928652760875, Int.negSucc 2256923563640, Int.ofNat 3123195628609, Int.negSucc 1007051099423,
    Int.negSucc 1960745016756, Int.ofNat 2574412288365, Int.negSucc 273870544082, Int.negSucc 1858707150224, Int.ofNat 1453827338273, Int.ofNat 261549588749, Int.negSucc 1087629499455, Int.ofNat 718065192430,
    Int.ofNat 112521471828, Int.negSucc 652341911341, Int.ofNat 481515546363, Int.ofNat 44429818349, Int.negSucc 122807140058, Int.ofNat 188317577242, Int.negSucc 177488816844, Int.ofNat 5392957738,
    Int.negSucc 55721961164, Int.negSucc 20691566790, Int.negSucc 8675214884, Int.negSucc 5674074765, Int.negSucc 778842392, Int.negSucc 689287451, Int.negSucc 42326976, Int.negSucc 45718266
],
  [
    Int.ofNat 18908342423801790, Int.negSucc 36507375596707826, Int.ofNat 32730547241473844, Int.negSucc 26934836935112660, Int.ofNat 19841537389343768, Int.negSucc 12379355593961366, Int.ofNat 5556040850526078, Int.negSucc 267109974370788,
    Int.negSucc 2921229585141583, Int.ofNat 3939547334431137, Int.negSucc 3243909133025463, Int.ofNat 1660903736578669, Int.negSucc 82134888765414, Int.negSucc 860649678367864, Int.ofNat 991238832726665, Int.negSucc 553867592311467,
    Int.negSucc 11092057337804, Int.ofNat 347134799965724, Int.negSucc 347210834020547, Int.ofNat 138087077389487, Int.ofNat 71579948383976, Int.negSucc 148916149129952, Int.ofNat 97249381762906, Int.negSucc 7426772727937,
    Int.negSucc 38446216326118, Int.ofNat 23065944386196, Int.ofNat 14219564868497, Int.negSucc 28667335121125, Int.ofNat 9040864347432, Int.ofNat 22626572904823, Int.negSucc 36941531675454, Int.ofNat 24598805536075,
    Int.ofNat 1607855782899, Int.negSucc 21427203013590, Int.ofNat 23496879217269, Int.negSucc 12164696636877, Int.negSucc 1571011080613, Int.ofNat 9068092914094, Int.negSucc 8726087189334, Int.ofNat 5143904028427,
    Int.negSucc 1688991010499, Int.negSucc 690719151782, Int.ofNat 2338714411721, Int.negSucc 4018643732457, Int.ofNat 4085878577658, Int.negSucc 1296911354792, Int.negSucc 2482546571803, Int.ofNat 4627204242814,
    Int.negSucc 3295865542578, Int.negSucc 859317579997, Int.ofNat 4015110818217, Int.negSucc 3178273130686, Int.negSucc 208897411135, Int.ofNat 2776542691281, Int.negSucc 2684281203671, Int.ofNat 183769719379,
    Int.ofNat 2329115504566, Int.negSucc 2128288489672, Int.negSucc 258995023529, Int.ofNat 1893078551082, Int.negSucc 1256610860932, Int.negSucc 471841983825, Int.ofNat 1297703932800, Int.negSucc 567312716834,
    Int.negSucc 447985469934, Int.ofNat 613197372844, Int.negSucc 273045629751, Int.ofNat 66497225772, Int.ofNat 238483689965, Int.negSucc 212969613065, Int.ofNat 59863265649, Int.negSucc 96480719804,
    Int.negSucc 23872814493, Int.negSucc 18776953532, Int.negSucc 10664719743, Int.negSucc 2010496268, Int.negSucc 1653329654, Int.negSucc 127323761, Int.negSucc 131997293, Int.negSucc 4831163
],
  [
    Int.negSucc 4294296842809670, Int.ofNat 8049423764061343, Int.negSucc 6530811558362571, Int.ofNat 4315786184894622, Int.negSucc 1824327259602669, Int.negSucc 463991732017094, Int.ofNat 2116533068451839, Int.negSucc 2859890094020115,
    Int.ofNat 2666421477020934, Int.negSucc 1771744039840574, Int.ofNat 599765204991891, Int.ofNat 391962691384726, Int.negSucc 888433910872317, Int.ofNat 830291485022776, Int.negSucc 406877729668840, Int.negSucc 72672461649062,
    Int.ofNat 351459085951197, Int.negSucc 347210834020547, Int.ofNat 154025125740307, Int.ofNat 54759815895690, Int.negSucc 151427448578995, Int.ofNat 119016583113439, Int.negSucc 28690614466176, Int.negSucc 34409772670094,
    Int.ofNat 35900939057830, Int.ofNat 530306022518, Int.negSucc 27962086433842, Int.ofNat 21180660759131, Int.ofNat 9123873735226, Int.negSucc 34246413928182, Int.ofNat 33819840478544, Int.negSucc 11711721524095,
    Int.negSucc 13676520967721, Int.ofNat 25376702540138, Int.negSucc 19572465209493, Int.ofNat 5477071555418, Int.ofNat 6345176436339, Int.negSucc 10154034582448, Int.ofNat 7486532782757, Int.negSucc 3432962313974,
    Int.ofNat 346176595476, Int.ofNat 1569910289519, Int.negSucc 2973638859847, Int.ofNat 4110928394143, Int.negSucc 3274911077550, Int.negSucc 39567804378, Int.ofNat 3403701502464, Int.negSucc 4439568933781,
    Int.ofNat 2191699754318, Int.ofNat 1997289046690, Int.negSucc 4148387308872, Int.ofNat 2371427140880, Int.ofNat 1018113950152, Int.negSucc 3050914591434, Int.ofNat 2306952285603, Int.ofNat 542544246759,
    Int.negSucc 2662619830219, Int.ofNat 1802519674722, Int.ofNat 904806002345, Int.negSucc 2146155781340, Int.ofNat 783766520049, Int.ofNat 973407809953, Int.negSucc 1113806958506, Int.ofNat 247006147248,
    Int.ofNat 426094464399, Int.negSucc 606588414678, Int.ofNat 340698841814, Int.ofNat 174220839770, Int.negSucc 192673849768, Int.ofNat 144309646614, Int.negSucc 149198657052, Int.negSucc 14656526239,
    Int.negSucc 37375238572, Int.negSucc 17615709109, Int.negSucc 4823461188, Int.negSucc 3631493012, Int.negSucc 357606437, Int.negSucc 353408878, Int.negSucc 15629872, Int.negSucc 18580439
],
  [
    Int.negSucc 202574955277056, Int.ofNat 532702693914046, Int.negSucc 872190971026636, Int.ofNat 1304068857446747, Int.negSucc 1667463236758961, Int.ofNat 1807741587034867, Int.negSucc 1631654235482982, Int.ofNat 1146888790521169,
    Int.negSucc 472900963237616, Int.negSucc 193765209626947, Int.ofNat 650762983180077, Int.negSucc 774331180290036, Int.ofNat 575358301691660, Int.negSucc 193879581316895, Int.negSucc 169714812994270, Int.ofNat 356136586432577,
    Int.negSucc 319947726255725, Int.ofNat 138087077389487, Int.ofNat 54759815895690, Int.negSucc 151289045649852, Int.ofNat 129411038879950, Int.negSucc 43713148461821, Int.negSucc 28281272969074, Int.ofNat 43123138725633,
    Int.negSucc 12241157306659, Int.negSucc 22915433967807, Int.ofNat 28515964301537, Int.negSucc 3943361675079, Int.negSucc 26590826522983, Int.ofNat 37955103986882, Int.negSucc 23420716233001, Int.negSucc 2979726916595,
    Int.ofNat 22470094319030, Int.negSucc 24643172600011, Int.ofNat 12961780460653, Int.ofNat 1164376209550, Int.negSucc 9386564149547, Int.ofNat 9623347352892, Int.negSucc 5542421377952, Int.ofNat 1848355018913,
    Int.ofNat 562301661072, Int.negSucc 2148199107778, Int.ofNat 3427722170845, Int.negSucc 4144757684054, Int.ofNat 2387948314627, Int.ofNat 1374533677213, Int.negSucc 4204286144178, Int.ofNat 4163033360545,
    Int.negSucc 882043799901, Int.negSucc 3188329154230, Int.ofNat 4149800532126, Int.negSucc 1354802098089, Int.negSucc 2085861856936, Int.ofNat 3214261371245, Int.negSucc 1486461590939, Int.negSucc 1442635700344,
    Int.ofNat 2734107606412, Int.negSucc 1001732963599, Int.negSucc 1484446027135, Int.ofNat 1856151251399, Int.negSucc 320741783544, Int.negSucc 1031781698809, Int.ofNat 1086813127498, Int.negSucc 127340881718,
    Int.negSucc 688058940476, Int.ofNat 589549354282, Int.negSucc 60097651265, Int.negSucc 76796930175, Int.ofNat 230566021189, Int.negSucc 201628258444, Int.ofNat 18986249773, Int.negSucc 68131120753,
    Int.negSucc 24612610210, Int.negSucc 10750487875, Int.negSucc 7263153665, Int.negSucc 938691128, Int.negSucc 876941307, Int.negSucc 47381188, Int.negSucc 54729192, Int.negSucc 1359446
],
  [
    Int.ofNat 414998465704833, Int.negSucc 824356384916611, Int.ofNat 797166995198087, Int.negSucc 720938164743434, Int.ofNat 568118205940904, Int.negSucc 327917527168374, Int.ofNat 23832546158462, Int.ofNat 285297359217307,
    Int.negSucc 517631773330844, Int.ofNat 600435402596779, Int.negSucc 503310139267976, Int.ofNat 261718241541097, Int.ofNat 30614454168488, Int.negSucc 258661528748968, Int.ofNat 339572783705445, Int.negSucc 262967485113572,
    Int.ofNat 92525293962528, Int.ofNat 71579948383976, Int.negSucc 151427448578995, Int.ofNat 129411038879950, Int.negSucc 49230346250366, Int.negSucc 23657413321393, Int.ofNat 46304360832079, Int.negSucc 21159242340272,
    Int.negSucc 16379597657810, Int.ofNat 31505718444747, Int.negSucc 14097879758387, Int.negSucc 17598192043308, Int.ofNat 37554975434415, Int.negSucc 32169445117504, Int.ofNat 7894447573008, Int.ofNat 16414904298118,
    Int.negSucc 26539191842249, Int.ofNat 19902218803496, Int.negSucc 5150599698267, Int.negSucc 6654886947261, Int.ofNat 10809633428658, Int.negSucc 8180015321358, Int.ofNat 3599036615767, Int.negSucc 458866474449,
    Int.negSucc 1552186614701, Int.ofNat 2897788086731, Int.negSucc 3876843930067, Int.ofNat 3651493434419, Int.negSucc 891580717002, Int.negSucc 2822955686985, Int.ofNat 4555473110797, Int.negSucc 3096534794605,
    Int.negSucc 718214574446, Int.ofNat 3948412359109, Int.negSucc 3451647027539, Int.ofNat 48337231229, Int.ofNat 2687579448563, Int.negSucc 2836035250794, Int.ofNat 668414427080, Int.ofNat 2000559060390,
    Int.negSucc 2513027830252, Int.ofNat 396335130206, Int.ofNat 1841009452086, Int.negSucc 1771403567302, Int.negSucc 130745580850, Int.ofNat 1411826552737, Int.negSucc 836639611333, Int.negSucc 288272730395,
    Int.ofNat 638921253212, Int.negSucc 423030499370, Int.ofNat 148871881137, Int.ofNat 256647851361, Int.negSucc 227553191490, Int.ofNat 86048550137, Int.negSucc 112963719679, Int.negSucc 26323826798,
    Int.negSucc 22233127118, Int.negSucc 13100097131, Int.negSucc 2304216078, Int.negSucc 2013652548, Int.negSucc 134778952, Int.negSucc 150525369, Int.negSucc 4419448, Int.negSucc 5856797
],
  [
    Int.ofNat 55442226153522, Int.negSucc 123896030317526, Int.ofNat 161991230705133, Int.negSucc 222923070934478, Int.ofNat 297639951116335, Int.negSucc 369401052094897, Int.ofNat 412395385802623, Int.negSucc 400152122305422,
    Int.ofNat 314944145211064, Int.negSucc 161939356153906, Int.negSucc 26671338931287, Int.ofNat 196440807776263, Int.negSucc 291941315458449, Int.ofNat 281440925663037, Int.negSucc 175866179229418, Int.ofNat 26739933442022,
    Int.ofNat 98236565616210, Int.negSucc 148916149129952, Int.ofNat 119016583113439, Int.negSucc 43713148461821, Int.negSucc 23657413321393, Int.ofNat 47272286854794, Int.negSucc 26010208440783, Int.negSucc 11384651265576,
    Int.ofNat 31646310014190, Int.negSucc 21090059648268, Int.negSucc 9256274535429, Int.ofNat 34318012541810, Int.negSucc 36998864433123, Int.ofNat 17499567530740, Int.ofNat 8968850044079, Int.negSucc 25194978152246,
    Int.ofNat 24649665884892, Int.negSucc 11680389482446, Int.negSucc 2660046451557, Int.ofNat 10284509424936, Int.negSucc 10233857690712, Int.ofNat 5725727454032, Int.negSucc 1478658826947, Int.negSucc 793297919788,
    Int.ofNat 2240628941662, Int.negSucc 3282178286005, Int.ofNat 3786629479268, Int.negSucc 2756263166349, Int.negSucc 554983104192, Int.ofNat 3795446489569, Int.negSucc 4323233582274, Int.ofNat 1918910941292,
    Int.ofNat 2053350847480, Int.negSucc 4304015869778, Int.ofNat 2589770480974, Int.ofNat 1052737696460, Int.negSucc 3195235888484, Int.ofNat 2452312306535, Int.ofNat 304869635424, Int.negSucc 2599523793919,
    Int.ofNat 2161170488489, Int.ofNat 525999416168, Int.negSucc 2231942129724, Int.ofNat 1187759714810, Int.ofNat 740334923135, Int.negSucc 1263222364541, Int.ofNat 538394003907, Int.ofNat 341091138771,
    Int.negSucc 730170743280, Int.ofNat 438764932105, Int.ofNat 145865485320, Int.negSucc 189162623497, Int.ofNat 180389756123, Int.negSucc 168413918788, Int.negSucc 13120143637, Int.negSucc 42573207356,
    Int.negSucc 20939351969, Int.negSucc 5290512248, Int.negSucc 4266817291, Int.negSucc 360174561, Int.negSucc 386644681, Int.negSucc 13521576, Int.negSucc 17634686, Int.negSucc 259548
],
  [
    Int.negSucc 125205743572966, Int.ofNat 248885961443232, Int.negSucc 242616931279907, Int.ofNat 228602878134980, Int.negSucc 200891195151293, Int.ofNat 154055298514035, Int.negSucc 83796199578375, Int.negSucc 7056362557371,
    Int.ofNat 107676737816885, Int.negSucc 196667393735373, Int.ofNat 249288204985380, Int.negSucc 244706259101667, Int.ofNat 179364660470343, Int.negSucc 71155539455918, Int.negSucc 42478704626078, Int.ofNat 120776357670307,
    Int.negSucc 138023314413188, Int.ofNat 97249381762906, Int.negSucc 28690614466176, Int.negSucc 28281272969074, Int.ofNat 46304360832079, Int.negSucc 26010208440783, Int.negSucc 9686352828273, Int.ofNat 31483665814269,
    Int.negSucc 24871829992666, Int.negSucc 2852452576933, Int.ofNat 30654793933600, Int.negSucc 39175761963737, Int.ofNat 24941141676112, Int.ofNat 1117520538401, Int.negSucc 21991734405082, Int.ofNat 27037392448345,
    Int.negSucc 17670243027693, Int.ofNat 2523310953028, Int.ofNat 8415955509234, Int.negSucc 11199173690754, Int.ofNat 8150343945630, Int.negSucc 3210848398680, Int.negSucc 3582669765, Int.ofNat 1543826939417,
    Int.negSucc 2858848806965, Int.ofNat 3689642020627, Int.negSucc 3613886370240, Int.ofNat 1531171009938, Int.ofNat 2235371618776, Int.negSucc 4581472576756, Int.ofNat 3698793838757, Int.negSucc 247422602587,
    Int.negSucc 3440745054290, Int.ofNat 4178306487749, Int.negSucc 1201810529718, Int.negSucc 2333724215018, Int.ofNat 3252792271862, Int.negSucc 1449200986603, Int.negSucc 1296188500874, Int.ofNat 2709328477014,
    Int.negSucc 1340956626469, Int.negSucc 1222180044924, Int.ofNat 2080612318836, Int.negSucc 713474446792, Int.negSucc 988589308623, Int.ofNat 1342305908412, Int.negSucc 293243102146, Int.negSucc 711127646124,
    Int.ofNat 670970466650, Int.negSucc 140003410130, Int.negSucc 50923250190, Int.ofNat 267468891464, Int.negSucc 221145503271, Int.ofNat 27154232819, Int.negSucc 75211506249, Int.negSucc 28636550390,
    Int.negSucc 11359007712, Int.negSucc 8303888525, Int.negSucc 905066193, Int.negSucc 927204217, Int.negSucc 38993259, Int.negSucc 49886280, Int.negSucc 848901, Int.negSucc 1272636
],
  [
    Int.negSucc 21559256205258, Int.ofNat 47584198735016, Int.negSucc 61122685685640, Int.ofNat 83065660675358, Int.negSucc 112371736798860, Int.ofNat 145816928425940, Int.negSucc 178347371459200, Int.ofNat 201619966651111,
    Int.negSucc 206486190528443, Int.ofNat 184222008035749, Int.negSucc 132356842737132, Int.ofNat 56593718746189, Int.ofNat 26235003892090, Int.negSucc 93986307577061, Int.ofNat 125741087683223, Int.negSucc 113392160912406,
    Int.ofNat 65886973743533, Int.negSucc 7426772727937, Int.negSucc 34409772670094, Int.ofNat 43123138725633, Int.negSucc 21159242340272, Int.negSucc 11384651265576, Int.ofNat 31483665814269, Int.negSucc 25909890292387,
    Int.ofNat 171534822255, Int.ofNat 27773369406846, Int.negSucc 39991382478110, Int.ofNat 29662444035709, Int.negSucc 5339856752871, Int.negSucc 18104683289476, Int.ofNat 27976756111372, Int.negSucc 22128113303776,
    Int.ofNat 7796234856861, Int.ofNat 5710409542172, Int.negSucc 11539301221064, Int.ofNat 10117553584957, Int.negSucc 5352103345556, Int.ofNat 877446763797, Int.ofNat 1274047947741, Int.negSucc 2403960868978,
    Int.ofNat 3420827236328, Int.negSucc 3687320393128, Int.ofNat 2656001807002, Int.ofNat 236380455937, Int.negSucc 3611304897540, Int.ofNat 4510897352671, Int.negSucc 2250427072889, Int.negSucc 1423000880985,
    Int.ofNat 4081810013884, Int.negSucc 3298779960787, Int.negSucc 275523028243, Int.ofNat 2974331061848, Int.negSucc 2821014522616, Int.ofNat 564056136719, Int.ofNat 1999085342825, Int.negSucc 2617431044158,
    Int.ofNat 616649283442, Int.ofNat 1846604974005, Int.negSucc 2038984833881, Int.ofNat 43311650333, Int.ofNat 1494121053378, Int.negSucc 1012441765484, Int.negSucc 190243708992, Int.ofNat 677800638986,
    Int.negSucc 533846787157, Int.ofNat 194431674098, Int.ofNat 281689585851, Int.negSucc 245056497643, Int.ofNat 102640895973, Int.negSucc 121884238579, Int.negSucc 30654389788, Int.negSucc 22787926119,
    Int.negSucc 14726594177, Int.negSucc 2140009324, Int.negSucc 2073748983, Int.negSucc 106126500, Int.negSucc 132684225, Int.negSucc 2623188, Int.negSucc 3923146, Int.negSucc 25159
]
]

private def bx_LHB_4_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 82514894721940, Int.negSucc 165210023884628, Int.ofNat 165419881034031, Int.negSucc 164306513733038, Int.ofNat 159928594414552, Int.negSucc 149432620923528, Int.ofNat 130115446951446, Int.negSucc 99512482356310,
    Int.ofNat 57657606797717, Int.negSucc 7225727157580, Int.negSucc 44256860380606, Int.ofNat 86894874759434, Int.negSucc 109247056649219, Int.ofNat 104893685713009, Int.negSucc 74359749391288, Int.ofNat 29000049629450,
    Int.ofNat 14301931101985, Int.negSucc 38446216326118, Int.ofNat 35900939057830, Int.negSucc 12241157306659, Int.negSucc 16379597657810, Int.ofNat 31646310014190, Int.negSucc 24871829992666, Int.ofNat 171534822255,
    Int.ofNat 26574627219098, Int.negSucc 39802336493269, Int.ofNat 32325898412979, Int.negSucc 9657795605200, Int.negSucc 14296141483861, Int.ofNat 27541041085905, Int.negSucc 25076364082712, Int.ofNat 12064747646612,
    Int.ofNat 2338695267832, Int.negSucc 10952971767949, Int.ofNat 11397258832294, Int.negSucc 7133300801135, Int.ofNat 2246942365445, Int.ofNat 908110513369, Int.negSucc 1989697815918, Int.ofNat 2809876263456,
    Int.negSucc 3596780533351, Int.ofNat 3260593609054, Int.negSucc 1465193048132, Int.negSucc 1821109320398, Int.ofNat 4469778178432, Int.negSucc 3885912799712, Int.ofNat 731844721929, Int.ofNat 2851331716472,
    Int.negSucc 4339555863362, Int.ofNat 2133027712873, Int.ofNat 1683820540693, Int.negSucc 3481690967382, Int.ofNat 2186709131901, Int.ofNat 642540464436, Int.negSucc 2651266374210, Int.ofNat 2131218852182,
    Int.ofNat 492486738133, Int.negSucc 2293751706301, Int.ofNat 1365513242208, Int.ofNat 663838017732, Int.negSucc 1393294784687, Int.ofNat 707217555387, Int.ofNat 333782305963, Int.negSucc 836570039740,
    Int.ofNat 497259744893, Int.ofNat 148570998780, Int.negSucc 204078219130, Int.ofNat 206004415834, Int.negSucc 179484298000, Int.negSucc 17277529101, Int.negSucc 42651289298, Int.negSucc 23476841952,
    Int.negSucc 4763145402, Int.negSucc 4317375656, Int.negSucc 272913424, Int.negSucc 331944358, Int.negSucc 7669888, Int.negSucc 11425178, Int.negSucc 82816, Int.negSucc 142939
],
  [
    Int.negSucc 29522636402769, Int.ofNat 56946396898626, Int.negSucc 50280563866552, Int.ofNat 39135367719524, Int.negSucc 23128379941804, Int.ofNat 2713820603032, Int.ofNat 21333182809672, Int.negSucc 46806913875957,
    Int.ofNat 70374075067745, Int.negSucc 87549904439783, Int.ofNat 93532601863705, Int.negSucc 85203073112602, Int.ofNat 62232625799238, Int.negSucc 29578971100879, Int.negSucc 4362288460020, Int.ofNat 28466527876831,
    Int.negSucc 35282425189820, Int.ofNat 23065944386196, Int.ofNat 530306022518, Int.negSucc 22915433967807, Int.ofNat 31505718444747, Int.negSucc 21090059648268, Int.negSucc 2852452576933, Int.ofNat 27773369406846,
    Int.negSucc 39802336493269, Int.ofNat 33294589752971, Int.negSucc 12165652427585, Int.negSucc 11779369205926, Int.ofNat 26544860410933, Int.negSucc 27026246819559, Int.ofNat 15595721359937, Int.negSucc 903551225935,
    Int.negSucc 9467054704059, Int.ofNat 12298455770872, Int.negSucc 8843062891547, Int.ofNat 3843050864832, Int.ofNat 8837530779, Int.negSucc 1870644164655, Int.ofNat 2475163158322, Int.negSucc 3392934848937,
    Int.ofNat 3691257643687, Int.negSucc 2439561865195, Int.negSucc 247828438399, Int.ofNat 3548922535881, Int.negSucc 4737561340802, Int.ofNat 2517332842536, Int.ofNat 1264657022511, Int.negSucc 4012652243687,
    Int.ofNat 3722658012085, Int.negSucc 348554783290, Int.negSucc 2970587994766, Int.ofNat 3210984516534, Int.negSucc 917523092546, Int.negSucc 1626725224538, Int.ofNat 2660720181822, Int.negSucc 1245611504225,
    Int.negSucc 1279766670193, Int.ofNat 2214195080984, Int.negSucc 815154603247, Int.negSucc 1078915343657, Int.ofNat 1511472868440, Int.negSucc 332936024900, Int.negSucc 787838907106, Int.ofNat 740077758579,
    Int.negSucc 164418897712, Int.negSucc 64523881849, Int.ofNat 302574464780, Int.negSucc 236246734850, Int.ofNat 23835503642, Int.negSucc 74290148595, Int.negSucc 32779868480, Int.negSucc 9980666211,
    Int.negSucc 8340105412, Int.negSucc 663768674, Int.negSucc 781176671, Int.negSucc 21248569, Int.negSucc 31467642, Int.negSucc 258387, Int.negSucc 451687, Int.ofNat 0
],
  [
    Int.negSucc 26444625976106, Int.ofNat 53907699590058, Int.negSucc 57217983704743, Int.ofNat 61961685639859, Int.negSucc 67706075063523, Int.ofNat 72875192833856, Int.negSucc 76220946711012, Int.ofNat 75633561422520,
    Int.negSucc 69664238714236, Int.ofNat 57103513942307, Int.negSucc 38389782062654, Int.ofNat 15758565522010, Int.ofNat 6636489208536, Int.negSucc 23173457093257, Int.ofNat 29292927354624, Int.negSucc 22533511586883,
    Int.ofNat 5863519397868, Int.ofNat 14219564868497, Int.negSucc 27962086433842, Int.ofNat 28515964301537, Int.negSucc 14097879758387, Int.negSucc 9256274535429, Int.ofNat 30654793933600, Int.negSucc 39991382478110,
    Int.ofNat 32325898412979, Int.negSucc 12165652427585, Int.negSucc 11014446739807, Int.ofNat 26185271837872, Int.negSucc 27909425067462, Int.ofNat 18102128110908, Int.negSucc 3307451088025, Int.negSucc 8147168534031,
    Int.ofNat 12652763234088, Int.negSucc 10480250697865, Int.ofNat 5180049342559, Int.negSucc 810514785186, Int.negSucc 1720901405032, Int.ofNat 2574546748195, Int.negSucc 2991204845051, Int.ofNat 3589424010484,
    Int.negSucc 3000922418512, Int.ofNat 858711851684, Int.ofNat 2099381000127, Int.negSucc 4431419147377, Int.ofNat 3883647670850, Int.negSucc 551347042316, Int.negSucc 2817060216235, Int.ofNat 4158779051351,
    Int.negSucc 2431171769405, Int.negSucc 1281893719193, Int.ofNat 3463590190606, Int.negSucc 2475286603549, Int.negSucc 139112858999, Int.ofNat 2330391065554, Int.negSucc 2474824837028, Int.ofNat 340088464901,
    Int.ofNat 2037043249388, Int.negSucc 2089974483956, Int.negSucc 53930906344, Int.ofNat 1649697115904, Int.negSucc 1082470068538, Int.negSucc 235123336229, Int.ofNat 766449154140, Int.negSucc 589181147123,
    Int.ofNat 182962229100, Int.ofNat 328183830508, Int.negSucc 269124754358, Int.ofNat 101997340782, Int.negSucc 119941435406, Int.negSucc 37790345088, Int.negSucc 19683617018, Int.negSucc 14871291576,
    Int.negSucc 1528111536, Int.negSucc 1728701430, Int.negSucc 55845821, Int.negSucc 82041348, Int.negSucc 765223, Int.negSucc 1355063, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28079119445689, Int.negSucc 55600628667145, Int.ofNat 54421254780858, Int.negSucc 51761424056571, Int.ofNat 47809416819180, Int.negSucc 41563511963910, Int.ofNat 33286113360549, Int.negSucc 22453427030789,
    Int.ofNat 10151420757051, Int.ofNat 2798525887010, Int.negSucc 13964264029066, Int.ofNat 21222658982938, Int.negSucc 22120089867175, Int.ofNat 15733905191297, Int.negSucc 3173818233896, Int.negSucc 12144445914879,
    Int.ofNat 24441324050172, Int.negSucc 28667335121125, Int.ofNat 21180660759131, Int.negSucc 3943361675079, Int.negSucc 17598192043308, Int.ofNat 34318012541810, Int.negSucc 39175761963737, Int.ofNat 29662444035709,
    Int.negSucc 9657795605200, Int.negSucc 11779369205926, Int.ofNat 26185271837872, Int.negSucc 28048607595520, Int.ofNat 19039084093038, Int.negSucc 4969304631099, Int.negSucc 7153669065676, Int.ofNat 12482434979708,
    Int.negSucc 11362683962174, Int.ofNat 6410863007849, Int.negSucc 1448558958323, Int.negSucc 1283369690521, Int.ofNat 2453604193778, Int.negSucc 2763289825209, Int.ofNat 3169552864099, Int.negSucc 3399413231244,
    Int.ofNat 1916294740467, Int.ofNat 794776888088, Int.negSucc 3522671437818, Int.ofNat 4627781453062, Int.negSucc 2444791460539, Int.negSucc 1354187270002, Int.ofNat 3926902205889, Int.negSucc 3799182039058,
    Int.ofNat 775626928039, Int.ofNat 2779278093450, Int.negSucc 3591152294631, Int.ofNat 1374312373598, Int.ofNat 1485315742005, Int.negSucc 2772546194893, Int.ofNat 1702426337064, Int.ofNat 887271591171,
    Int.negSucc 2408010182163, Int.ofNat 1260417395913, Int.ofNat 861249907035, Int.negSucc 1532169889709, Int.ofNat 694717339181, Int.ofNat 455127906077, Int.negSucc 936314763288, Int.ofNat 499273630784,
    Int.ofNat 208260624450, Int.negSucc 245358675232, Int.ofNat 213470696100, Int.negSucc 178354700630, Int.negSucc 29612729190, Int.negSucc 36511840217, Int.negSucc 24267077176, Int.negSucc 3332171245,
    Int.negSucc 3594170081, Int.negSucc 139400063, Int.negSucc 202620426, Int.negSucc 2153961, Int.negSucc 3864439, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3857133153136, Int.ofNat 7009128605977, Int.negSucc 5388721461993, Int.ofNat 2455143984760, Int.ofNat 1129831561933, Int.negSucc 5550645842748, Int.ofNat 9774435488033, Int.negSucc 13600252905260,
    Int.ofNat 15561102383338, Int.negSucc 15243540416043, Int.ofNat 11355377296350, Int.negSucc 4260279716986, Int.negSucc 5713206822656, Int.ofNat 16176491683553, Int.negSucc 24472464064431, Int.ofNat 27173744524441,
    Int.negSucc 22018856137671, Int.ofNat 9040864347432, Int.ofNat 9123873735226, Int.negSucc 26590826522983, Int.ofNat 37554975434415, Int.negSucc 36998864433123, Int.ofNat 24941141676112, Int.negSucc 5339856752871,
    Int.negSucc 14296141483861, Int.ofNat 26544860410933, Int.negSucc 27909425067462, Int.ofNat 19039084093038, Int.negSucc 5654382923199, Int.negSucc 6284228278240, Int.ofNat 12399114561701, Int.negSucc 11813084734206,
    Int.ofNat 7529874382832, Int.negSucc 2368693876532, Int.negSucc 930076623794, Int.ofNat 2199725360720, Int.negSucc 2830841506048, Int.ofNat 3096995777889, Int.negSucc 3443187265129, Int.ofNat 2721783771046,
    Int.negSucc 169844087962, Int.negSucc 2723046363283, Int.ofNat 4563455363324, Int.negSucc 3754610789550, Int.ofNat 212894136242, Int.ofNat 3271669157540, Int.negSucc 4252165841550, Int.ofNat 2348471976842,
    Int.ofNat 1269212055130, Int.negSucc 3688078188828, Int.ofNat 2704908701886, Int.ofNat 212255298199, Int.negSucc 2292289423408, Int.ofNat 2440994576244, Int.negSucc 644915943996, Int.negSucc 1677762189991,
    Int.ofNat 2216952833817, Int.negSucc 541377599599, Int.negSucc 1353928435857, Int.ofNat 1573487296717, Int.negSucc 188186060434, Int.negSucc 957055578306, Int.ofNat 785673905222, Int.negSucc 98648838092,
    Int.negSucc 131179525000, Int.ofNat 330348014117, Int.negSucc 241714037475, Int.ofNat 4038348501, Int.negSucc 63621476125, Int.negSucc 35698568213, Int.negSucc 6885744700, Int.negSucc 7009763526,
    Int.negSucc 330822342, Int.negSucc 474292653, Int.negSucc 5769540, Int.negSucc 10489193, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4733799265090, Int.ofNat 9514626972670, Int.negSucc 9334529916186, Int.ofNat 9078404166743, Int.negSucc 8231111973384, Int.ofNat 6846270022251, Int.negSucc 4278719597838, Int.ofNat 693240550430,
    Int.ofNat 4399914469310, Int.negSucc 10285952161396, Int.ofNat 16788865928295, Int.negSucc 22224646047261, Int.ofNat 25565710067416, Int.negSucc 24670648867910, Int.ofNat 18820687447880, Int.negSucc 7564377784927,
    Int.negSucc 7291216259593, Int.ofNat 22626572904823, Int.negSucc 34246413928182, Int.ofNat 37955103986882, Int.negSucc 32169445117504, Int.ofNat 17499567530740, Int.ofNat 1117520538401, Int.negSucc 18104683289476,
    Int.ofNat 27541041085905, Int.negSucc 27026246819559, Int.ofNat 18102128110908, Int.negSucc 4969304631099, Int.negSucc 6284228278240, Int.ofNat 12461658457770, Int.negSucc 12313935091245, Int.ofNat 8084411592342,
    Int.negSucc 3098841961709, Int.negSucc 767277240197, Int.ofNat 2313668648825, Int.negSucc 2803981596324, Int.ofNat 3151481184909, Int.negSucc 3226686615865, Int.ofNat 2893080859057, Int.negSucc 1049320693791,
    Int.negSucc 1895086353564, Int.ofNat 4027274074334, Int.negSucc 4210381055329, Int.ofNat 1794857863334, Int.ofNat 2026477596700, Int.negSucc 4132446811740, Int.ofNat 3364956095898, Int.negSucc 509850526141,
    Int.negSucc 2745694001935, Int.ofNat 3599676177311, Int.negSucc 1406965541895, Int.negSucc 1369247381464, Int.ofNat 2685406122491, Int.negSucc 1902235677468, Int.negSucc 433225319502, Int.ofNat 2344222968967,
    Int.negSucc 1839817886967, Int.negSucc 493699719014, Int.ofNat 1882219167325, Int.negSucc 978936220016, Int.negSucc 486202669162, Int.ofNat 902145595231, Int.negSucc 548647203191, Int.ofNat 91783217352,
    Int.ofNat 395946747292, Int.negSucc 292973542145, Int.ofNat 75036292505, Int.negSucc 103927958573, Int.negSucc 45974989014, Int.negSucc 13488644857, Int.negSucc 12791555301, Int.negSucc 747131442,
    Int.negSucc 1052598075, Int.negSucc 14722276, Int.negSucc 27127225, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5287544692264, Int.ofNat 10868118411847, Int.negSucc 11713952147938, Int.ofNat 13121517431840, Int.negSucc 15053140985633, Int.ofNat 17373229935419, Int.negSucc 19965206959100, Int.ofNat 22354088230068,
    Int.negSucc 24238471197032, Int.ofNat 24676414285130, Int.negSucc 23266834972658, Int.ofNat 18878673013423, Int.negSucc 11624380305891, Int.ofNat 1129902763050, Int.ofNat 10961954607461, Int.negSucc 23309269310007,
    Int.ofNat 32702241987501, Int.negSucc 36941531675454, Int.ofNat 33819840478544, Int.negSucc 23420716233001, Int.ofNat 7894447573008, Int.ofNat 8968850044079, Int.negSucc 21991734405082, Int.ofNat 27976756111372,
    Int.negSucc 25076364082712, Int.ofNat 15595721359937, Int.negSucc 3307451088025, Int.negSucc 7153669065676, Int.ofNat 12399114561701, Int.negSucc 12313935091245, Int.ofNat 8167775925121, Int.negSucc 3192513742060,
    Int.negSucc 491968621657, Int.ofNat 2387754841816, Int.negSucc 2667265633432, Int.ofNat 2893912890618, Int.negSucc 3171353882900, Int.ofNat 2894465792761, Int.negSucc 1781513271967, Int.negSucc 838648258851,
    Int.ofNat 3510687118928, Int.negSucc 4360693835264, Int.ofNat 3022025122396, Int.ofNat 451642719958, Int.negSucc 3693738490511, Int.ofNat 4134244190357, Int.negSucc 1968355139760, Int.negSucc 1421929147352,
    Int.ofNat 3752051105133, Int.negSucc 2895769508396, Int.negSucc 177066962203, Int.ofNat 2539290166184, Int.negSucc 2589532896179, Int.ofNat 734573598549, Int.ofNat 1635589625385, Int.negSucc 2419420089200,
    Int.ofNat 747314298969, Int.ofNat 1352290375392, Int.negSucc 1596546686358, Int.ofNat 409347749968, Int.ofNat 721003483602, Int.negSucc 986742323992, Int.ofNat 406633438150, Int.ofNat 336164250225,
    Int.negSucc 305522431647, Int.ofNat 187172580443, Int.negSucc 158648553784, Int.negSucc 48339668872, Int.negSucc 25051768805, Int.negSucc 21751907667, Int.negSucc 1607117714, Int.negSucc 2214978180,
    Int.negSucc 35824206, Int.negSucc 66913822, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12284580486922, Int.negSucc 24651255929586, Int.ofNat 24466455383717, Int.negSucc 24313484210210, Int.ofNat 23656731803459, Int.negSucc 22626125818549, Int.ofNat 20625571875405, Int.negSucc 17620749040708,
    Int.ofNat 13108637175791, Int.negSucc 7047164746815, Int.negSucc 604357886826, Int.ofNat 9527503043922, Int.negSucc 18806215558515, Int.ofNat 27451662470596, Int.negSucc 33548966994387, Int.ofNat 35916196975153,
    Int.negSucc 32851708194805, Int.ofNat 24598805536075, Int.negSucc 11711721524095, Int.negSucc 2979726916595, Int.ofNat 16414904298118, Int.negSucc 25194978152246, Int.ofNat 27037392448345, Int.negSucc 22128113303776,
    Int.ofNat 12064747646612, Int.negSucc 903551225935, Int.negSucc 8147168534031, Int.ofNat 12482434979708, Int.negSucc 11813084734206, Int.ofNat 8084411592342, Int.negSucc 3192513742060, Int.negSucc 295986356152,
    Int.ofNat 2132659835675, Int.negSucc 2744819978174, Int.ofNat 2760278691885, Int.negSucc 3236057238725, Int.ofNat 3151941936695, Int.negSucc 2099788823217, Int.negSucc 54114444847, Int.ofNat 3021602683820,
    Int.negSucc 4536620535873, Int.ofNat 3669716515896, Int.negSucc 772997801599, Int.negSucc 2890558610787, Int.ofNat 4537342235609, Int.negSucc 2982191244572, Int.negSucc 258635211303, Int.ofNat 3141472608897,
    Int.negSucc 3666844227587, Int.ofNat 1194093687104, Int.ofNat 1854070262853, Int.negSucc 2788344989685, Int.ofNat 1644223487317, Int.ofNat 489343108323, Int.negSucc 2185444034919, Int.ofNat 1859709154558,
    Int.ofNat 180741290493, Int.negSucc 1727310763924, Int.ofNat 1394490223141, Int.ofNat 199479120641, Int.negSucc 1184247706143, Int.ofNat 747537376157, Int.ofNat 91468881107, Int.negSucc 247338625408,
    Int.ofNat 326106902082, Int.negSucc 225185598516, Int.negSucc 32014729910, Int.negSucc 44108502612, Int.negSucc 34245094364, Int.negSucc 3295318295, Int.negSucc 4418585521, Int.negSucc 83204608,
    Int.negSucc 157571259, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 3958360909908, Int.ofNat 7684245117913, Int.negSucc 6478490497610, Int.ofNat 4754373769170, Int.negSucc 1976113450259, Int.negSucc 1419961618508, Int.ofNat 5895906393077, Int.negSucc 10935194011082,
    Int.ofNat 16734167941801, Int.negSucc 22557235374996, Int.ofNat 28114635178628, Int.negSucc 32417471334065, Int.ofNat 34679698213016, Int.negSucc 34025889122490, Int.ofNat 29704852438980, Int.negSucc 21868267790870,
    Int.ofNat 10774796074288, Int.ofNat 1607855782899, Int.negSucc 13676520967721, Int.ofNat 22470094319030, Int.negSucc 26539191842249, Int.ofNat 24649665884892, Int.negSucc 17670243027693, Int.ofNat 7796234856861,
    Int.ofNat 2338695267832, Int.negSucc 9467054704059, Int.ofNat 12652763234088, Int.negSucc 11362683962174, Int.ofNat 7529874382832, Int.negSucc 3098841961709, Int.negSucc 491968621657, Int.ofNat 2132659835675,
    Int.negSucc 2864276192991, Int.ofNat 2977336191590, Int.negSucc 3115158429817, Int.ofNat 3240814621735, Int.negSucc 2192900525101, Int.ofNat 208310446063, Int.ofNat 2396464010089, Int.negSucc 4401665920949,
    Int.ofNat 4012975338786, Int.negSucc 1515027865446, Int.negSucc 1820082709203, Int.ofNat 4280027397945, Int.negSucc 3758297846133, Int.ofNat 830348615817, Int.ofNat 2158461804969, Int.negSucc 3669896796391,
    Int.ofNat 2494368884809, Int.ofNat 597053944739, Int.negSucc 2646178941813, Int.ofNat 2411736243799, Int.negSucc 635526530058, Int.negSucc 1505420612570, Int.ofNat 2422281244520, Int.negSucc 1085751996694,
    Int.negSucc 1238357441619, Int.ofNat 2012399444025, Int.negSucc 566710713573, Int.negSucc 945582348469, Int.ofNat 1004166915618, Int.negSucc 338427337028, Int.negSucc 90804562632, Int.ofNat 451621054196,
    Int.negSucc 294792059246, Int.ofNat 16376109800, Int.negSucc 73597190557, Int.negSucc 49371628545, Int.negSucc 6445758307, Int.negSucc 8351592100, Int.negSucc 184610224, Int.negSucc 354535333,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10601773899236, Int.ofNat 21372146380990, Int.negSucc 22411486196167, Int.ofNat 23711870961530, Int.negSucc 25737951297978, Int.ofNat 27754801178812, Int.negSucc 30122334218319, Int.ofNat 31925589467743,
    Int.negSucc 33379528279866, Int.ofNat 33416718761902, Int.negSucc 32157112955844, Int.ofNat 28625868234868, Int.negSucc 23095329660982, Int.ofNat 15205888257584, Int.negSucc 5760118236401, Int.negSucc 4467923269523,
    Int.ofNat 14100538952735, Int.negSucc 21427203013590, Int.ofNat 25376702540138, Int.negSucc 24643172600011, Int.ofNat 19902218803496, Int.negSucc 11680389482446, Int.ofNat 2523310953028, Int.ofNat 5710409542172,
    Int.negSucc 10952971767949, Int.ofNat 12298455770872, Int.negSucc 10480250697865, Int.ofNat 6410863007849, Int.negSucc 2368693876532, Int.negSucc 767277240197, Int.ofNat 2387754841816, Int.negSucc 2744819978174,
    Int.ofNat 2977336191590, Int.negSucc 2988099722975, Int.ofNat 3008258390846, Int.negSucc 2392850011556, Int.ofNat 456382669431, Int.ofNat 1869391315326, Int.negSucc 3936199806542, Int.ofNat 4347970953520,
    Int.negSucc 2227310091472, Int.negSucc 882914155705, Int.ofNat 3642282399080, Int.negSucc 4332951270828, Int.ofNat 2028484939515, Int.ofNat 1225282285100, Int.negSucc 3389240715448, Int.ofNat 3370175301553,
    Int.negSucc 822210400167, Int.negSucc 2162998771098, Int.ofNat 3015466934252, Int.negSucc 1526759162702, Int.negSucc 766334578140, Int.ofNat 2335566670333, Int.negSucc 1936751521808, Int.negSucc 270116990104,
    Int.ofNat 1951113542333, Int.negSucc 1350245934144, Int.negSucc 237499731338, Int.ofNat 1051480546643, Int.negSucc 860431700042, Int.ofNat 173126108877, Int.ofNat 499235792707, Int.negSucc 350951322101,
    Int.ofNat 108484429883, Int.negSucc 116289663161, Int.negSucc 63892421229, Int.negSucc 12036176761, Int.negSucc 14941547802, Int.negSucc 391597445, Int.negSucc 762788142, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16120718972251, Int.negSucc 32177722006000, Int.ofNat 32126965081305, Int.negSucc 31836742350751, Int.ofNat 31378060842310, Int.negSucc 30356888892759, Int.ofNat 28835241982200, Int.negSucc 26290537444089,
    Int.ofNat 22885076280207, Int.negSucc 18075045853581, Int.ofNat 12304828439418, Int.negSucc 5232121449479, Int.negSucc 2225246724515, Int.ofNat 9978878339908, Int.negSucc 16669131874917, Int.ofNat 21825178025229,
    Int.negSucc 24203718397849, Int.ofNat 23496879217269, Int.negSucc 19572465209493, Int.ofNat 12961780460653, Int.negSucc 5150599698267, Int.negSucc 2660046451557, Int.ofNat 8415955509234, Int.negSucc 11539301221064,
    Int.ofNat 11397258832294, Int.negSucc 8843062891547, Int.ofNat 5180049342559, Int.negSucc 1448558958323, Int.negSucc 930076623794, Int.ofNat 2313668648825, Int.negSucc 2667265633432, Int.ofNat 2760278691885,
    Int.negSucc 3115158429817, Int.ofNat 3008258390846, Int.negSucc 2537416062851, Int.ofNat 834760370115, Int.ofNat 1714154024541, Int.negSucc 3709398248724, Int.ofNat 4548914748521, Int.negSucc 2955682315889,
    Int.negSucc 302504876325, Int.ofNat 3209278285485, Int.negSucc 4530826156799, Int.ofNat 3041531673163, Int.ofNat 410377320813, Int.negSucc 3142650197823, Int.ofNat 3697189403729, Int.negSucc 1867513809066,
    Int.negSucc 1309688290139, Int.ofNat 3181612149552, Int.negSucc 2226260800272, Int.negSucc 35311793630, Int.ofNat 1815564863983, Int.negSucc 2234170785042, Int.ofNat 829919007586, Int.ofNat 1246967041790,
    Int.negSucc 1874861997928, Int.ofNat 745307548742, Int.ofNat 799788835840, Int.negSucc 1294001924184, Int.ofNat 521071974847, Int.ofNat 397130486918, Int.negSucc 369749001702, Int.ofNat 246941768908,
    Int.negSucc 173794641355, Int.negSucc 71138291534, Int.negSucc 21470447357, Int.negSucc 25261496857, Int.negSucc 794712463, Int.negSucc 1570446176, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8859328749049, Int.ofNat 17480069032322, Int.negSucc 16614832056935, Int.ofNat 15224289586254, Int.negSucc 13159196905040, Int.ofNat 10463632930059, Int.negSucc 7079676009189, Int.ofNat 3024784629490,
    Int.ofNat 1536310979791, Int.negSucc 6553106414410, Int.ofNat 11508830018101, Int.negSucc 16285273180925, Int.ofNat 20002503075617, Int.negSucc 22570426751160, Int.ofNat 23009466713664, Int.negSucc 21546319388169,
    Int.ofNat 17652903985819, Int.negSucc 12164696636877, Int.ofNat 5477071555418, Int.ofNat 1164376209550, Int.negSucc 6654886947261, Int.ofNat 10284509424936, Int.negSucc 11199173690754, Int.ofNat 10117553584957,
    Int.negSucc 7133300801135, Int.ofNat 3843050864832, Int.negSucc 810514785186, Int.negSucc 1283369690521, Int.ofNat 2199725360720, Int.negSucc 2803981596324, Int.ofNat 2893912890618, Int.negSucc 3236057238725,
    Int.ofNat 3240814621735, Int.negSucc 2392850011556, Int.ofNat 834760370115, Int.ofNat 1737246644768, Int.negSucc 3835322692806, Int.ofNat 4474306575200, Int.negSucc 3261822392953, Int.ofNat 118528203654,
    Int.ofNat 3012906419697, Int.negSucc 4389326924879, Int.ofNat 3506487522438, Int.negSucc 425953172250, Int.negSucc 2750201051701, Int.ofNat 3708651414414, Int.negSucc 2446748602019, Int.negSucc 251821328053,
    Int.ofNat 2754253820521, Int.negSucc 2798987859762, Int.ofNat 827958652887, Int.ofNat 1167791280135, Int.negSucc 2204050072525, Int.ofNat 1703265554908, Int.ofNat 255075998790, Int.negSucc 1942163429877,
    Int.ofNat 1646534564411, Int.ofNat 245159826349, Int.negSucc 1432957008571, Int.ofNat 890864050478, Int.ofNat 97876666249, Int.negSucc 323397058379, Int.ofNat 416874237670, Int.negSucc 245198175247,
    Int.negSucc 60495602225, Int.negSucc 36612392454, Int.negSucc 40258920941, Int.negSucc 1544012785, Int.negSucc 3096022461, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3161379679530, Int.ofNat 6456168434762, Int.negSucc 7349175224888, Int.ofNat 8479001088021, Int.negSucc 10277684899390, Int.ofNat 12199757378192, Int.negSucc 14558039771119, Int.ofNat 16789397500818,
    Int.negSucc 19018197036862, Int.ofNat 20706972628733, Int.negSucc 21757755243383, Int.ofNat 21793201915346, Int.negSucc 20556944637701, Int.ofNat 18074549673110, Int.negSucc 14108863467440, Int.ofNat 9326531660258,
    Int.negSucc 3681418629397, Int.negSucc 1571011080613, Int.ofNat 6345176436339, Int.negSucc 9386564149547, Int.ofNat 10809633428658, Int.negSucc 10233857690712, Int.ofNat 8150343945630, Int.negSucc 5352103345556,
    Int.ofNat 2246942365445, Int.ofNat 8837530779, Int.negSucc 1720901405032, Int.ofNat 2453604193778, Int.negSucc 2830841506048, Int.ofNat 3151481184909, Int.negSucc 3171353882900, Int.ofNat 3151941936695,
    Int.negSucc 2192900525101, Int.ofNat 456382669431, Int.ofNat 1714154024541, Int.negSucc 3835322692806, Int.ofNat 4375184512461, Int.negSucc 3166897965079, Int.ofNat 537013616834, Int.ofNat 2675484567258,
    Int.negSucc 4246878113792, Int.ofNat 3630628007338, Int.negSucc 1228014696275, Int.negSucc 2051121817415, Int.ofNat 3699267332933, Int.negSucc 2906631625848, Int.ofNat 683786230112, Int.ofNat 2005573101336,
    Int.negSucc 3166997219510, Int.ofNat 1805687029814, Int.ofNat 550484597655, Int.negSucc 2116102095384, Int.ofNat 2175980241234, Int.negSucc 610219605872, Int.negSucc 1532859038108, Int.ofNat 2132440674458,
    Int.negSucc 507784962786, Int.negSucc 1145608329405, Int.ofNat 1189437936607, Int.negSucc 385880252681, Int.negSucc 187247005319, Int.ofNat 580161880356, Int.negSucc 325604470902, Int.negSucc 18263697700,
    Int.negSucc 59724291390, Int.negSucc 60241616996, Int.negSucc 2873579351, Int.negSucc 5848042427, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9771020525255, Int.negSucc 19470902137427, Int.ofNat 19796155701731, Int.negSucc 19917826507770, Int.ofNat 20327609706504, Int.negSucc 20354922146389, Int.ofNat 20458164726561, Int.negSucc 19913167022901,
    Int.ofNat 19165399055411, Int.negSucc 17511339240494, Int.ofNat 15419255449906, Int.negSucc 12355347562331, Int.ofNat 8846546348910, Int.negSucc 4714201971976, Int.ofNat 514563252045, Int.ofNat 3479548223133,
    Int.negSucc 6866567181144, Int.ofNat 9068092914094, Int.negSucc 10154034582448, Int.ofNat 9623347352892, Int.negSucc 8180015321358, Int.ofNat 5725727454032, Int.negSucc 3210848398680, Int.ofNat 877446763797,
    Int.ofNat 908110513369, Int.negSucc 1870644164655, Int.ofNat 2574546748195, Int.negSucc 2763289825209, Int.ofNat 3096995777889, Int.negSucc 3226686615865, Int.ofNat 2894465792761, Int.negSucc 2099788823217,
    Int.ofNat 208310446063, Int.ofNat 1869391315326, Int.negSucc 3709398248724, Int.ofNat 4474306575200, Int.negSucc 3166897965079, Int.ofNat 739870028103, Int.ofNat 2273066321892, Int.negSucc 4297371855386,
    Int.ofNat 3872535515769, Int.negSucc 1738617582669, Int.negSucc 1363583755921, Int.ofNat 3699213177784, Int.negSucc 3450163622237, Int.ofNat 1296266532158, Int.ofNat 1397585532299, Int.negSucc 3201357587338,
    Int.ofNat 2604339266879, Int.negSucc 67776728783, Int.negSucc 1995729517255, Int.ofNat 2315199969720, Int.negSucc 1161516041324, Int.negSucc 815946031060, Int.ofNat 2083516185676, Int.negSucc 1271205853303,
    Int.negSucc 460782652357, Int.ofNat 1317090078598, Int.negSucc 961401650604, Int.ofNat 50852899471, Int.ofNat 677501946071, Int.negSucc 405050644624, Int.ofNat 69401321379, Int.negSucc 93266644098,
    Int.negSucc 84108181829, Int.negSucc 5125844248, Int.negSucc 10589698449, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8005061448428, Int.ofNat 15858410529883, Int.negSucc 15617276076225, Int.ofNat 15033600480226, Int.negSucc 14320819556618, Int.ofNat 13165864526613, Int.negSucc 11833883176279, Int.ofNat 9956207524737,
    Int.negSucc 7909743543226, Int.ofNat 5306160028325, Int.negSucc 2680586034179, Int.negSucc 315001424368, Int.ofNat 3003254265892, Int.negSucc 5639556064119, Int.ofNat 7546047762492, Int.negSucc 8880256741609,
    Int.ofNat 9242090968450, Int.negSucc 8726087189334, Int.ofNat 7486532782757, Int.negSucc 5542421377952, Int.ofNat 3599036615767, Int.negSucc 1478658826947, Int.negSucc 3582669765, Int.ofNat 1274047947741,
    Int.negSucc 1989697815918, Int.ofNat 2475163158322, Int.negSucc 2991204845051, Int.ofNat 3169552864099, Int.negSucc 3443187265129, Int.ofNat 2893080859057, Int.negSucc 1781513271967, Int.negSucc 54114444847,
    Int.ofNat 2396464010089, Int.negSucc 3936199806542, Int.ofNat 4548914748521, Int.negSucc 3261822392953, Int.ofNat 537013616834, Int.ofNat 2273066321892, Int.negSucc 4367669269721, Int.ofNat 4192929699910,
    Int.negSucc 1880030411529, Int.negSucc 1094650359797, Int.ofNat 3562455259363, Int.negSucc 3846551004710, Int.ofNat 1678607653656, Int.ofNat 1079295456770, Int.negSucc 2933867952960, Int.ofNat 2955570722175,
    Int.negSucc 751528641040, Int.negSucc 1667834296981, Int.ofNat 2313887354548, Int.negSucc 1510888397159, Int.negSucc 51950567013, Int.ofNat 1655180250713, Int.negSucc 1844796323719, Int.ofNat 420821456143,
    Int.ofNat 1202339135077, Int.negSucc 1470571538793, Int.ofNat 381665943026, Int.ofNat 641906748624, Int.negSucc 468387524178, Int.ofNat 211313960460, Int.negSucc 139539825426, Int.negSucc 108420072601,
    Int.negSucc 8767891477, Int.negSucc 18392634149, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2322478249543, Int.negSucc 4542722953416, Int.ofNat 4124764758248, Int.negSucc 3496043926075, Int.ofNat 2584118147183, Int.negSucc 1454205655817, Int.ofNat 130337048015, Int.ofNat 1389305270816,
    Int.negSucc 2922326552548, Int.ofNat 4567325797701, Int.negSucc 5941158070328, Int.ofNat 7279737110647, Int.negSucc 8014543343635, Int.ofNat 8564732864238, Int.negSucc 8281624301140, Int.ofNat 7776191011559,
    Int.negSucc 6500414494491, Int.ofNat 5143904028427, Int.negSucc 3432962313974, Int.ofNat 1848355018913, Int.negSucc 458866474449, Int.negSucc 793297919788, Int.ofNat 1543826939417, Int.negSucc 2403960868978,
    Int.ofNat 2809876263456, Int.negSucc 3392934848937, Int.ofNat 3589424010484, Int.negSucc 3399413231244, Int.ofNat 2721783771046, Int.negSucc 1049320693791, Int.negSucc 838648258851, Int.ofNat 3021602683820,
    Int.negSucc 4401665920949, Int.ofNat 4347970953520, Int.negSucc 2955682315889, Int.ofNat 118528203654, Int.ofNat 2675484567258, Int.negSucc 4297371855386, Int.ofNat 4192929699910, Int.negSucc 1873518608942,
    Int.negSucc 1150665540953, Int.ofNat 3305637429377, Int.negSucc 3853398625128, Int.ofNat 2034417619253, Int.ofNat 803976503586, Int.negSucc 2598712868985, Int.ofNat 2947552055895, Int.negSucc 1436913037275,
    Int.negSucc 1055856373287, Int.ofNat 2309484655550, Int.negSucc 1876450633390, Int.ofNat 552418773262, Int.ofNat 1152149509044, Int.negSucc 2101382611340, Int.ofNat 1214893330238, Int.ofNat 834087736410,
    Int.negSucc 1744227898922, Int.ofNat 769974617231, Int.ofNat 422635848048, Int.negSucc 496639164152, Int.ofNat 404793180234, Int.negSucc 200194701139, Int.negSucc 126564698884, Int.negSucc 14388334731,
    Int.negSucc 30654390248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 2251382863898, Int.negSucc 4429067362850, Int.ofNat 4792964956925, Int.negSucc 4994805463611, Int.ofNat 5587103578397, Int.negSucc 5973628046897, Int.ofNat 6648937846841, Int.negSucc 7051489678407,
    Int.ofNat 7583106525338, Int.negSucc 7775443215385, Int.ofNat 7897818086308, Int.negSucc 7666094666093, Int.ofNat 7179490465063, Int.negSucc 6440798936635, Int.ofNat 5349395458601, Int.negSucc 4249111244321,
    Int.ofNat 2825891447065, Int.negSucc 1688991010499, Int.ofNat 346176595476, Int.ofNat 562301661072, Int.negSucc 1552186614701, Int.ofNat 2240628941662, Int.negSucc 2858848806965, Int.ofNat 3420827236328,
    Int.negSucc 3596780533351, Int.ofNat 3691257643687, Int.negSucc 3000922418512, Int.ofNat 1916294740467, Int.negSucc 169844087962, Int.negSucc 1895086353564, Int.ofNat 3510687118928, Int.negSucc 4536620535873,
    Int.ofNat 4012975338786, Int.negSucc 2227310091472, Int.negSucc 302504876325, Int.ofNat 3012906419697, Int.negSucc 4246878113792, Int.ofNat 3872535515769, Int.negSucc 1880030411529, Int.negSucc 1150665540953,
    Int.ofNat 3169646725832, Int.negSucc 3665542805720, Int.ofNat 2382036864248, Int.ofNat 377579925985, Int.negSucc 2428030733646, Int.ofNat 2937060935437, Int.negSucc 1948863747815, Int.negSucc 366406485017,
    Int.ofNat 2292419484380, Int.negSucc 2320960340737, Int.ofNat 943375966364, Int.ofNat 805099947055, Int.negSucc 2042301605465, Int.ofNat 1701350232346, Int.ofNat 275265594100, Int.negSucc 1677464506352,
    Int.ofNat 1157688927077, Int.ofNat 12019445976, Int.negSucc 470022634110, Int.ofNat 630112442781, Int.negSucc 275698623220, Int.negSucc 128406650779, Int.negSucc 22661627202, Int.negSucc 49047024398,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3583306817919, Int.ofNat 7065246211709, Int.negSucc 7189997256973, Int.ofNat 7092471026881, Int.negSucc 7204107685673, Int.ofNat 7040468491732, Int.negSucc 7055407162050, Int.ofNat 6727412005083,
    Int.negSucc 6542094237440, Int.ofNat 5966043846459, Int.negSucc 5503763873158, Int.ofNat 4667636669754, Int.negSucc 3930224245442, Int.ofNat 2933671305895, Int.negSucc 2019659465958, Int.ofNat 1046846980797,
    Int.negSucc 100113909937, Int.negSucc 690719151782, Int.ofNat 1569910289519, Int.negSucc 2148199107778, Int.ofNat 2897788086731, Int.negSucc 3282178286005, Int.ofNat 3689642020627, Int.negSucc 3687320393128,
    Int.ofNat 3260593609054, Int.negSucc 2439561865195, Int.ofNat 858711851684, Int.ofNat 794776888088, Int.negSucc 2723046363283, Int.ofNat 4027274074334, Int.negSucc 4360693835264, Int.ofNat 3669716515896,
    Int.negSucc 1515027865446, Int.negSucc 882914155705, Int.ofNat 3209278285485, Int.negSucc 4389326924879, Int.ofNat 3630628007338, Int.negSucc 1738617582669, Int.negSucc 1094650359797, Int.ofNat 3305637429377,
    Int.negSucc 3665542805720, Int.ofNat 2537237564417, Int.negSucc 2805547313, Int.negSucc 2440063867160, Int.ofNat 3130777421270, Int.negSucc 2172786659357, Int.ofNat 74971690281, Int.ofNat 2172689713529,
    Int.negSucc 2684651253053, Int.ofNat 1208224640842, Int.ofNat 624397596843, Int.negSucc 1789289126211, Int.ofNat 1841572805422, Int.negSucc 352275290912, Int.negSucc 1287932402130, Int.ofNat 1475850160393,
    Int.negSucc 537453647259, Int.negSucc 372279109917, Int.ofNat 848906880327, Int.negSucc 364894072023, Int.negSucc 100886215472, Int.negSucc 34268802111, Int.negSucc 75364939928, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2721981950599, Int.negSucc 5387795829348, Int.ofNat 5351073667954, Int.negSucc 5187647989170, Int.ofNat 5054077593124, Int.negSucc 4754283753189, Int.ofNat 4509718521403, Int.negSucc 4044942548552,
    Int.ofNat 3681094712393, Int.negSucc 3045271555874, Int.ofNat 2574348661817, Int.negSucc 1801083326425, Int.ofNat 1255108805209, Int.negSucc 415171555185, Int.negSucc 176304350612, Int.ofNat 997646608801,
    Int.negSucc 1626621767669, Int.ofNat 2338714411721, Int.negSucc 2973638859847, Int.ofNat 3427722170845, Int.negSucc 3876843930067, Int.ofNat 3786629479268, Int.negSucc 3613886370240, Int.ofNat 2656001807002,
    Int.negSucc 1465193048132, Int.negSucc 247828438399, Int.ofNat 2099381000127, Int.negSucc 3522671437818, Int.ofNat 4563455363324, Int.negSucc 4210381055329, Int.ofNat 3022025122396, Int.negSucc 772997801599,
    Int.negSucc 1820082709203, Int.ofNat 3642282399080, Int.negSucc 4530826156799, Int.ofNat 3506487522438, Int.negSucc 1228014696275, Int.negSucc 1363583755921, Int.ofNat 3562455259363, Int.negSucc 3853398625128,
    Int.ofNat 2382036864248, Int.negSucc 2805547313, Int.negSucc 2476757390386, Int.ofNat 3365414849519, Int.negSucc 2178976971830, Int.ofNat 152882380536, Int.ofNat 1924278236715, Int.negSucc 2773737137714,
    Int.ofNat 1468605568127, Int.ofNat 447835635707, Int.negSucc 1514585322620, Int.ofNat 1783613350030, Int.negSucc 909271466095, Int.negSucc 719587758402, Int.ofNat 1663286770092, Int.negSucc 1118016707266,
    Int.negSucc 195405717257, Int.ofNat 1009226141258, Int.negSucc 464802176288, Int.negSucc 29913267859, Int.negSucc 49771355447, Int.negSucc 111253006561, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1548341735599, Int.ofNat 3163856415389, Int.negSucc 2986892613230, Int.ofNat 2934525979261, Int.negSucc 2653783207877, Int.ofNat 2467852289279, Int.negSucc 2090018729594, Int.ofNat 1755669151021,
    Int.negSucc 1293821525880, Int.ofNat 801228943773, Int.negSucc 278173309471, Int.negSucc 369460964567, Int.ofNat 920466953897, Int.negSucc 1690894274454, Int.ofNat 2218795026003, Int.negSucc 3014041786960,
    Int.ofNat 3420189072726, Int.negSucc 4018643732457, Int.ofNat 4110928394143, Int.negSucc 4144757684054, Int.ofNat 3651493434419, Int.negSucc 2756263166349, Int.ofNat 1531171009938, Int.ofNat 236380455937,
    Int.negSucc 1821109320398, Int.ofNat 3548922535881, Int.negSucc 4431419147377, Int.ofNat 4627781453062, Int.negSucc 3754610789550, Int.ofNat 1794857863334, Int.ofNat 451642719958, Int.negSucc 2890558610787,
    Int.ofNat 4280027397945, Int.negSucc 4332951270828, Int.ofNat 3041531673163, Int.negSucc 425953172250, Int.negSucc 2051121817415, Int.ofNat 3699213177784, Int.negSucc 3846551004710, Int.ofNat 2034417619253,
    Int.ofNat 377579925985, Int.negSucc 2440063867160, Int.ofNat 3365414849519, Int.negSucc 2149208574617, Int.ofNat 64269155423, Int.ofNat 1656918201951, Int.negSucc 2597159174208, Int.ofNat 1765492860749,
    Int.ofNat 134224923690, Int.negSucc 1348796122655, Int.ofNat 1746450876875, Int.negSucc 1290795362014, Int.negSucc 180243474465, Int.ofNat 1686355764180, Int.negSucc 1597821584580, Int.ofNat 56484988234,
    Int.ofNat 1057978489134, Int.negSucc 570781763940, Int.ofNat 96426618553, Int.negSucc 69448402949, Int.negSucc 157824032564, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 274233057747, Int.negSucc 666788936740, Int.ofNat 420469291196, Int.negSucc 413079845771, Int.ofNat 37335425821, Int.ofNat 94090760039, Int.negSucc 594260636113, Int.ofNat 845983131403,
    Int.negSucc 1449021401564, Int.ofNat 1807269922525, Int.negSucc 2459617944047, Int.ofNat 2884510430382, Int.negSucc 3480027221885, Int.ofNat 3879298221778, Int.negSucc 4240257424738, Int.ofNat 4441642876073,
    Int.negSucc 4326489496194, Int.ofNat 4085878577658, Int.negSucc 3274911077550, Int.ofNat 2387948314627, Int.negSucc 891580717002, Int.negSucc 554983104192, Int.ofNat 2235371618776, Int.negSucc 3611304897540,
    Int.ofNat 4469778178432, Int.negSucc 4737561340802, Int.ofNat 3883647670850, Int.negSucc 2444791460539, Int.ofNat 212894136242, Int.ofNat 2026477596700, Int.negSucc 3693738490511, Int.ofNat 4537342235609,
    Int.negSucc 3758297846133, Int.ofNat 2028484939515, Int.ofNat 410377320813, Int.negSucc 2750201051701, Int.ofNat 3699267332933, Int.negSucc 3450163622237, Int.ofNat 1678607653656, Int.ofNat 803976503586,
    Int.negSucc 2428030733646, Int.ofNat 3130777421270, Int.negSucc 2178976971830, Int.ofNat 64269155423, Int.ofNat 1540646923452, Int.negSucc 2390260245556, Int.ofNat 2025771939504, Int.negSucc 274811260913,
    Int.negSucc 1321278312839, Int.ofNat 1862646166053, Int.negSucc 1464704668469, Int.ofNat 159145563605, Int.ofNat 1552603503641, Int.negSucc 1869698300571, Int.ofNat 365426707766, Int.ofNat 958336077638,
    Int.negSucc 677056973392, Int.ofNat 283844905556, Int.negSucc 93123994864, Int.negSucc 215214589860, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1239993061022, Int.negSucc 2468003853789, Int.ofNat 2594707388097, Int.negSucc 2684770712900, Int.ofNat 2925093456038, Int.negSucc 3090193055746, Int.ofNat 3423858660411, Int.negSucc 3617112803246,
    Int.ofNat 3993255825288, Int.negSucc 4139465263921, Int.ofNat 4461684925101, Int.negSucc 4451098075917, Int.ofNat 4568022189015, Int.negSucc 4263981114881, Int.ofNat 3986163939502, Int.negSucc 3266989196562,
    Int.ofNat 2441837252085, Int.negSucc 1296911354792, Int.negSucc 39567804378, Int.ofNat 1374533677213, Int.negSucc 2822955686985, Int.ofNat 3795446489569, Int.negSucc 4581472576756, Int.ofNat 4510897352671,
    Int.negSucc 3885912799712, Int.ofNat 2517332842536, Int.negSucc 551347042316, Int.negSucc 1354187270002, Int.ofNat 3271669157540, Int.negSucc 4132446811740, Int.ofNat 4134244190357, Int.negSucc 2982191244572,
    Int.ofNat 830348615817, Int.ofNat 1225282285100, Int.negSucc 3142650197823, Int.ofNat 3708651414414, Int.negSucc 2906631625848, Int.ofNat 1296266532158, Int.ofNat 1079295456770, Int.negSucc 2598712868985,
    Int.ofNat 2937060935437, Int.negSucc 2172786659357, Int.ofNat 152882380536, Int.ofNat 1656918201951, Int.negSucc 2390260245556, Int.ofNat 2131262662091, Int.negSucc 573686232376, Int.negSucc 1367915886125,
    Int.ofNat 2093560898410, Int.negSucc 1477587135874, Int.ofNat 247370346721, Int.ofNat 1312372472748, Int.negSucc 1896957513384, Int.ofNat 700775027981, Int.ofNat 706502723589, Int.negSucc 777501956692,
    Int.ofNat 528021139641, Int.negSucc 120026482269, Int.negSucc 282170240039, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2212899038321, Int.ofNat 4495668035646, Int.negSucc 4456785038799, Int.ofNat 4542711173345, Int.negSucc 4523665931193, Int.ofNat 4582977599397, Int.negSucc 4546158742361, Int.ofNat 4506393477041,
    Int.negSucc 4387253992861, Int.ofNat 4149415421588, Int.negSucc 3861965598030, Int.ofNat 3319526510033, Int.negSucc 2778338618000, Int.ofNat 1865173511925, Int.negSucc 1035640544427, Int.negSucc 191337186178,
    Int.ofNat 1214354433784, Int.negSucc 2482546571803, Int.ofNat 3403701502464, Int.negSucc 4204286144178, Int.ofNat 4555473110797, Int.negSucc 4323233582274, Int.ofNat 3698793838757, Int.negSucc 2250427072889,
    Int.ofNat 731844721929, Int.ofNat 1264657022511, Int.negSucc 2817060216235, Int.ofNat 3926902205889, Int.negSucc 4252165841550, Int.ofNat 3364956095898, Int.negSucc 1968355139760, Int.negSucc 258635211303,
    Int.ofNat 2158461804969, Int.negSucc 3389240715448, Int.ofNat 3697189403729, Int.negSucc 2446748602019, Int.ofNat 683786230112, Int.ofNat 1397585532299, Int.negSucc 2933867952960, Int.ofNat 2947552055895,
    Int.negSucc 1948863747815, Int.ofNat 74971690281, Int.ofNat 1924278236715, Int.negSucc 2597159174208, Int.ofNat 2025771939504, Int.negSucc 573686232376, Int.negSucc 1397337509837, Int.ofNat 2278935991967,
    Int.negSucc 1424095109478, Int.ofNat 167165047156, Int.ofNat 1046258979290, Int.negSucc 1732908430605, Int.ofNat 1023336484132, Int.ofNat 340786806293, Int.negSucc 866470779461, Int.ofNat 812305690771,
    Int.negSucc 148728467160, Int.negSucc 355779867875, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1882618139000, Int.negSucc 3893404112956, Int.ofNat 3676699555188, Int.negSucc 3710277729608, Int.ofNat 3388157355629, Int.negSucc 3297126918495, Int.ofNat 2836713722354, Int.negSucc 2572881592242,
    Int.ofNat 1940632006432, Int.negSucc 1454657912564, Int.ofNat 644195931946, Int.ofNat 80432931479, Int.negSucc 1006997637063, Int.ofNat 1902488991609, Int.negSucc 2770942639982, Int.ofNat 3632995403286,
    Int.negSucc 4145389731586, Int.ofNat 4627204242814, Int.negSucc 4439568933781, Int.ofNat 4163033360545, Int.negSucc 3096534794605, Int.ofNat 1918910941292, Int.negSucc 247422602587, Int.negSucc 1423000880985,
    Int.ofNat 2851331716472, Int.negSucc 4012652243687, Int.ofNat 4158779051351, Int.negSucc 3799182039058, Int.ofNat 2348471976842, Int.negSucc 509850526141, Int.negSucc 1421929147352, Int.ofNat 3141472608897,
    Int.negSucc 3669896796391, Int.ofNat 3370175301553, Int.negSucc 1867513809066, Int.negSucc 251821328053, Int.ofNat 2005573101336, Int.negSucc 3201357587338, Int.ofNat 2955570722175, Int.negSucc 1436913037275,
    Int.negSucc 366406485017, Int.ofNat 2172689713529, Int.negSucc 2773737137714, Int.ofNat 1765492860749, Int.negSucc 274811260913, Int.negSucc 1367915886125, Int.ofNat 2278935991967, Int.negSucc 1394104175135,
    Int.ofNat 69780409632, Int.ofNat 841520784195, Int.negSucc 1500697252818, Int.ofNat 1291697281036, Int.negSucc 62534803819, Int.negSucc 939435049854, Int.ofNat 1108166958515, Int.negSucc 177208386403,
    Int.negSucc 431477712104, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 157352420734, Int.ofNat 334442063464, Int.negSucc 153315030113, Int.ofNat 22216713591, Int.ofNat 330856099385, Int.negSucc 600592553394, Int.ofNat 1127096313283, Int.negSucc 1510155187002,
    Int.ofNat 2182310125249, Int.negSucc 2620861856286, Int.ofNat 3352961368974, Int.negSucc 3735573284823, Int.ofNat 4358047617510, Int.negSucc 4512166114013, Int.ofNat 4773916694772, Int.negSucc 4497938073204,
    Int.ofNat 4134842899897, Int.negSucc 3295865542578, Int.ofNat 2191699754318, Int.negSucc 882043799901, Int.negSucc 718214574446, Int.ofNat 2053350847480, Int.negSucc 3440745054290, Int.ofNat 4081810013884,
    Int.negSucc 4339555863362, Int.ofNat 3722658012085, Int.negSucc 2431171769405, Int.ofNat 775626928039, Int.ofNat 1269212055130, Int.negSucc 2745694001935, Int.ofNat 3752051105133, Int.negSucc 3666844227587,
    Int.ofNat 2494368884809, Int.negSucc 822210400167, Int.negSucc 1309688290139, Int.ofNat 2754253820521, Int.negSucc 3166997219510, Int.ofNat 2604339266879, Int.negSucc 751528641040, Int.negSucc 1055856373287,
    Int.ofNat 2292419484380, Int.negSucc 2684651253053, Int.ofNat 1468605568127, Int.ofNat 134224923690, Int.negSucc 1321278312839, Int.ofNat 2093560898410, Int.negSucc 1424095109478, Int.ofNat 69780409632,
    Int.ofNat 764954329865, Int.negSucc 1339211486215, Int.ofNat 1469424886321, Int.negSucc 407543036429, Int.negSucc 993263891865, Int.ofNat 1378956293647, Int.negSucc 203051276087, Int.negSucc 503390664121,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1859134931720, Int.ofNat 3853306832098, Int.negSucc 3816708841761, Int.ofNat 4036460342369, Int.negSucc 4085553848203, Int.ofNat 4346779134930, Int.negSucc 4439787346511, Int.ofNat 4662870261236,
    Int.negSucc 4723608009270, Int.ofNat 4788815387305, Int.negSucc 4706418925033, Int.ofNat 4466263834178, Int.negSucc 4113368953822, Int.ofNat 3438005584576, Int.negSucc 2722160785780, Int.ofNat 1587959259688,
    Int.negSucc 539172139707, Int.negSucc 859317579997, Int.ofNat 1997289046690, Int.negSucc 3188329154230, Int.ofNat 3948412359109, Int.negSucc 4304015869778, Int.ofNat 4178306487749, Int.negSucc 3298779960787,
    Int.ofNat 2133027712873, Int.negSucc 348554783290, Int.negSucc 1281893719193, Int.ofNat 2779278093450, Int.negSucc 3688078188828, Int.ofNat 3599676177311, Int.negSucc 2895769508396, Int.ofNat 1194093687104,
    Int.ofNat 597053944739, Int.negSucc 2162998771098, Int.ofNat 3181612149552, Int.negSucc 2798987859762, Int.ofNat 1805687029814, Int.negSucc 67776728783, Int.negSucc 1667834296981, Int.ofNat 2309484655550,
    Int.negSucc 2320960340737, Int.ofNat 1208224640842, Int.ofNat 447835635707, Int.negSucc 1348796122655, Int.ofNat 1862646166053, Int.negSucc 1477587135874, Int.ofNat 167165047156, Int.ofNat 841520784195,
    Int.negSucc 1339211486215, Int.ofNat 1531614390519, Int.negSucc 606295541024, Int.negSucc 1026127451375, Int.ofNat 1586541500866, Int.negSucc 223770794055, Int.negSucc 565030337279, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2195941994972, Int.negSucc 4489067874205, Int.ofNat 4333945971533, Int.negSucc 4368918391616, Int.ofNat 4132261308250, Int.negSucc 4072080836814, Int.ofNat 3708507178116, Int.negSucc 3496899826316,
    Int.ofNat 2953724022425, Int.negSucc 2527276842106, Int.ofNat 1772458758653, Int.negSucc 1093805231248, Int.ofNat 159326431633, Int.ofNat 731618519377, Int.negSucc 1701245442336, Int.ofNat 2633158170631,
    Int.negSucc 3359942421638, Int.ofNat 4015110818217, Int.negSucc 4148387308872, Int.ofNat 4149800532126, Int.negSucc 3451647027539, Int.ofNat 2589770480974, Int.negSucc 1201810529718, Int.negSucc 275523028243,
    Int.ofNat 1683820540693, Int.negSucc 2970587994766, Int.ofNat 3463590190606, Int.negSucc 3591152294631, Int.ofNat 2704908701886, Int.negSucc 1406965541895, Int.negSucc 177066962203, Int.ofNat 1854070262853,
    Int.negSucc 2646178941813, Int.ofNat 3015466934252, Int.negSucc 2226260800272, Int.ofNat 827958652887, Int.ofNat 550484597655, Int.negSucc 1995729517255, Int.ofNat 2313887354548, Int.negSucc 1876450633390,
    Int.ofNat 943375966364, Int.ofNat 624397596843, Int.negSucc 1514585322620, Int.ofNat 1746450876875, Int.negSucc 1464704668469, Int.ofNat 247370346721, Int.ofNat 1046258979290, Int.negSucc 1500697252818,
    Int.ofNat 1469424886321, Int.negSucc 606295541024, Int.negSucc 1037162118734, Int.ofNat 1699300395975, Int.negSucc 237197041699, Int.negSucc 610232764261, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 479042216788, Int.ofNat 956405911563, Int.negSucc 812971777024, Int.ofNat 675049287651, Int.negSucc 375084413187, Int.ofNat 109237833595, Int.ofNat 353387740974, Int.negSucc 728437993703,
    Int.ofNat 1336535642040, Int.negSucc 1773769411425, Int.ofNat 2460939129255, Int.negSucc 2866155834096, Int.ofNat 3492563340452, Int.negSucc 3718040084537, Int.ofNat 4069052254414, Int.negSucc 3941030671318,
    Int.ofNat 3779429883998, Int.negSucc 3178273130686, Int.ofNat 2371427140880, Int.negSucc 1354802098089, Int.ofNat 48337231229, Int.ofNat 1052737696460, Int.negSucc 2333724215018, Int.ofNat 2974331061848,
    Int.negSucc 3481690967382, Int.ofNat 3210984516534, Int.negSucc 2475286603549, Int.ofNat 1374312373598, Int.ofNat 212255298199, Int.negSucc 1369247381464, Int.ofNat 2539290166184, Int.negSucc 2788344989685,
    Int.ofNat 2411736243799, Int.negSucc 1526759162702, Int.negSucc 35311793630, Int.ofNat 1167791280135, Int.negSucc 2116102095384, Int.ofNat 2315199969720, Int.negSucc 1510888397159, Int.ofNat 552418773262,
    Int.ofNat 805099947055, Int.negSucc 1789289126211, Int.ofNat 1783613350030, Int.negSucc 1290795362014, Int.ofNat 159145563605, Int.ofNat 1312372472748, Int.negSucc 1732908430605, Int.ofNat 1291697281036,
    Int.negSucc 407543036429, Int.negSucc 1026127451375, Int.ofNat 1699300395975, Int.negSucc 241847964085, Int.negSucc 634163460899, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1376744008750, Int.ofNat 2911677609985, Int.negSucc 2840647938200, Int.ofNat 3075166793600, Int.negSucc 3081834730968, Int.ofNat 3358335135640, Int.negSucc 3411737353925, Int.ofNat 3666034881451,
    Int.negSucc 3710263765554, Int.ofNat 3844342918780, Int.negSucc 3798711996966, Int.ofNat 3689179747937, Int.negSucc 3461181632741, Int.ofNat 2993228874151, Int.negSucc 2513568294180, Int.ofNat 1648442111215,
    Int.negSucc 928652760875, Int.negSucc 208897411135, Int.ofNat 1018113950152, Int.negSucc 2085861856936, Int.ofNat 2687579448563, Int.negSucc 3195235888484, Int.ofNat 3252792271862, Int.negSucc 2821014522616,
    Int.ofNat 2186709131901, Int.negSucc 917523092546, Int.negSucc 139112858999, Int.ofNat 1485315742005, Int.negSucc 2292289423408, Int.ofNat 2685406122491, Int.negSucc 2589532896179, Int.ofNat 1644223487317,
    Int.negSucc 635526530058, Int.negSucc 766334578140, Int.ofNat 1815564863983, Int.negSucc 2204050072525, Int.ofNat 2175980241234, Int.negSucc 1161516041324, Int.negSucc 51950567013, Int.ofNat 1152149509044,
    Int.negSucc 2042301605465, Int.ofNat 1841572805422, Int.negSucc 909271466095, Int.negSucc 180243474465, Int.ofNat 1552603503641, Int.negSucc 1896957513384, Int.ofNat 1023336484132, Int.negSucc 62534803819,
    Int.negSucc 993263891865, Int.ofNat 1586541500866, Int.negSucc 237197041699, Int.negSucc 634163460899, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1737301140559, Int.negSucc 3575909964776, Int.ofNat 3437746996972, Int.negSucc 3505521786994, Int.ofNat 3306104033334, Int.negSucc 3321749445156, Int.ofNat 3020118871336, Int.negSucc 2946062765807,
    Int.ofNat 2495537884678, Int.negSucc 2284803637357, Int.ofNat 1654090640869, Int.negSucc 1270557748670, Int.ofNat 476776220715, Int.ofNat 72413269703, Int.negSucc 925870007920, Int.ofNat 1553343177474,
    Int.negSucc 2256923563640, Int.ofNat 2776542691281, Int.negSucc 3050914591434, Int.ofNat 3214261371245, Int.negSucc 2836035250794, Int.ofNat 2452312306535, Int.negSucc 1449200986603, Int.ofNat 564056136719,
    Int.ofNat 642540464436, Int.negSucc 1626725224538, Int.ofNat 2330391065554, Int.negSucc 2772546194893, Int.ofNat 2440994576244, Int.negSucc 1902235677468, Int.ofNat 734573598549, Int.ofNat 489343108323,
    Int.negSucc 1505420612570, Int.ofNat 2335566670333, Int.negSucc 2234170785042, Int.ofNat 1703265554908, Int.negSucc 610219605872, Int.negSucc 815946031060, Int.ofNat 1655180250713, Int.negSucc 2101382611340,
    Int.ofNat 1701350232346, Int.negSucc 352275290912, Int.negSucc 719587758402, Int.ofNat 1686355764180, Int.negSucc 1869698300571, Int.ofNat 700775027981, Int.ofNat 340786806293, Int.negSucc 939435049854,
    Int.ofNat 1378956293647, Int.negSucc 223770794055, Int.negSucc 610232764261, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 541774757849, Int.ofNat 958347550214, Int.negSucc 975361226986, Int.ofNat 749474435989, Int.negSucc 646851201619, Int.ofNat 326892418463, Int.negSucc 93171686340, Int.negSucc 305792588960,
    Int.ofNat 670577960431, Int.negSucc 1110846405871, Int.ofNat 1576791213074, Int.negSucc 1983335185533, Int.ofNat 2470273698410, Int.negSucc 2725251904133, Int.ofNat 3092809213808, Int.negSucc 3054613785661,
    Int.ofNat 3123195628609, Int.negSucc 2684281203671, Int.ofNat 2306952285603, Int.negSucc 1486461590939, Int.ofNat 668414427080, Int.ofNat 304869635424, Int.negSucc 1296188500874, Int.ofNat 1999085342825,
    Int.negSucc 2651266374210, Int.ofNat 2660720181822, Int.negSucc 2474824837028, Int.ofNat 1702426337064, Int.negSucc 644915943996, Int.negSucc 433225319502, Int.ofNat 1635589625385, Int.negSucc 2185444034919,
    Int.ofNat 2422281244520, Int.negSucc 1936751521808, Int.ofNat 829919007586, Int.ofNat 255075998790, Int.negSucc 1532859038108, Int.ofNat 2083516185676, Int.negSucc 1844796323719, Int.ofNat 1214893330238,
    Int.ofNat 275265594100, Int.negSucc 1287932402130, Int.ofNat 1663286770092, Int.negSucc 1597821584580, Int.ofNat 365426707766, Int.ofNat 706502723589, Int.negSucc 866470779461, Int.ofNat 1108166958515,
    Int.negSucc 203051276087, Int.negSucc 565030337279, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1065620845577, Int.ofNat 2266257625655, Int.negSucc 2201827087098, Int.ofNat 2407658669613, Int.negSucc 2398753203272, Int.ofNat 2657989319852, Int.negSucc 2674046195470, Int.ofNat 2945720223574,
    Int.negSucc 2938575379470, Int.ofNat 3152475878502, Int.negSucc 3057348769310, Int.ofNat 3115628997527, Int.negSucc 2861849012982, Int.ofNat 2658330025970, Int.negSucc 2196265836670, Int.ofNat 1662734270758,
    Int.negSucc 1007051099423, Int.ofNat 183769719379, Int.ofNat 542544246759, Int.negSucc 1442635700344, Int.ofNat 2000559060390, Int.negSucc 2599523793919, Int.ofNat 2709328477014, Int.negSucc 2617431044158,
    Int.ofNat 2131218852182, Int.negSucc 1245611504225, Int.ofNat 340088464901, Int.ofNat 887271591171, Int.negSucc 1677762189991, Int.ofNat 2344222968967, Int.negSucc 2419420089200, Int.ofNat 1859709154558,
    Int.negSucc 1085751996694, Int.negSucc 270116990104, Int.ofNat 1246967041790, Int.negSucc 1942163429877, Int.ofNat 2132440674458, Int.negSucc 1271205853303, Int.ofNat 420821456143, Int.ofNat 834087736410,
    Int.negSucc 1677464506352, Int.ofNat 1475850160393, Int.negSucc 1118016707266, Int.ofNat 56484988234, Int.ofNat 958336077638, Int.negSucc 777501956692, Int.ofNat 812305690771, Int.negSucc 177208386403,
    Int.negSucc 503390664121, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r1_e0_M : List (List Int) := bx_LHB_4_r1_e0_p0 ++ bx_LHB_4_r1_e0_p1 ++ bx_LHB_4_r1_e0_p2 ++ bx_LHB_4_r1_e0_p3 ++ bx_LHB_4_r1_e0_p4 ++ bx_LHB_4_r1_e0_p5 ++ bx_LHB_4_r1_e0_p6
private def bx_LHB_4_r1_e0 : List (List Int) × Nat := (bx_LHB_4_r1_e0_M, 1236811738594887)
private def bx_LHB_4_r1 : List (List (List Int) × Nat) := [bx_LHB_4_r1_e0]

private def bx_LHB_4_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 97231184035123355, Int.negSucc 141152492765938315, Int.ofNat 9999162479760861, Int.ofNat 129667518368759532, Int.negSucc 208130964884327164, Int.ofNat 193501867634211606, Int.negSucc 105369818997589807, Int.negSucc 1901067744326750,
    Int.ofNat 72998886032073545, Int.negSucc 80752192180933286, Int.ofNat 34709401709569731, Int.ofNat 31730349425700978, Int.negSucc 83859417263850710, Int.ofNat 103111937554644021, Int.negSucc 91225577648244097, Int.ofNat 62733238797948829,
    Int.negSucc 33548898276905490, Int.ofNat 13116089503970822, Int.negSucc 2964675468362353, Int.negSucc 164304363367308, Int.ofNat 307880304641658, Int.ofNat 31156834856502, Int.negSucc 93269055117516, Int.ofNat 1068163362993,
    Int.ofNat 37315212869455, Int.negSucc 1946094900745, Int.negSucc 30885427619849, Int.ofNat 22468839664647, Int.ofNat 5022811003449, Int.negSucc 19035372661445, Int.ofNat 13749538889540, Int.negSucc 3141106415547,
    Int.negSucc 1464022141330, Int.ofNat 1143384585846, Int.negSucc 1782204242113, Int.ofNat 4689420679459, Int.negSucc 6471222761858, Int.ofNat 3937139179913, Int.ofNat 1643930077985, Int.negSucc 5955327602957,
    Int.ofNat 6040701448000, Int.negSucc 2248273510067, Int.negSucc 2269858741027, Int.ofNat 4338648125093, Int.negSucc 3246622033159, Int.ofNat 449077234868, Int.ofNat 1912130262097, Int.negSucc 2388232589012,
    Int.ofNat 1223138730821, Int.ofNat 301167664097, Int.negSucc 1231687286669, Int.ofNat 1157935840154, Int.negSucc 284302096254, Int.negSucc 543427689305, Int.ofNat 758360364768, Int.negSucc 425442258514,
    Int.negSucc 151126388575, Int.ofNat 555902122657, Int.negSucc 437301633126, Int.negSucc 94953538772, Int.ofNat 480131591947, Int.negSucc 296626269582, Int.negSucc 165502466396, Int.ofNat 330369270496,
    Int.negSucc 110367248318, Int.negSucc 118185316482, Int.ofNat 150320669113, Int.negSucc 73515597695, Int.negSucc 18431071690, Int.ofNat 94148657861, Int.negSucc 43948573679, Int.ofNat 9730139961,
    Int.negSucc 2355133504, Int.negSucc 28732876493, Int.ofNat 4674694256, Int.negSucc 13287165095, Int.ofNat 1493637702, Int.negSucc 2744623064, Int.ofNat 219399809, Int.negSucc 327629263
],
  [
    Int.negSucc 141152492765938315, Int.ofNat 185261542839385257, Int.ofNat 51708767679021877, Int.negSucc 298579920647938332, Int.ofNat 425980549336966505, Int.negSucc 377506865877671942, Int.ofNat 194594404056544337, Int.ofNat 16715021499468827,
    Int.negSucc 151157574911677552, Int.ofNat 159533424722074784, Int.negSucc 63844678708836714, Int.negSucc 68875398484105827, Int.ofNat 170745281024210345, Int.negSucc 206550754029363051, Int.ofNat 181030208314329244, Int.negSucc 123545807173674465,
    Int.ofNat 65539627362434838, Int.negSucc 25323953438183953, Int.ofNat 5554686021089786, Int.ofNat 417252267317025, Int.negSucc 611466481917792, Int.negSucc 71943946902158, Int.ofNat 185974270596540, Int.ofNat 692957880378,
    Int.negSucc 74725254038745, Int.ofNat 2590100901096, Int.ofNat 62189555988423, Int.negSucc 44196371117845, Int.negSucc 10833519166540, Int.ofNat 38248186998531, Int.negSucc 27204590556942, Int.ofNat 5972700841475,
    Int.ofNat 3066436383270, Int.negSucc 2353090407900, Int.ofNat 3615197757207, Int.negSucc 9412887743597, Int.ofNat 12850428118455, Int.negSucc 7705986716684, Int.negSucc 3434423337201, Int.ofNat 11929479179198,
    Int.negSucc 11949849684169, Int.ofNat 4352705667935, Int.ofNat 4622517923964, Int.negSucc 8615246540732, Int.ofNat 6379960977597, Int.negSucc 835019036612, Int.negSucc 3807352813416, Int.ofNat 4683510059537,
    Int.negSucc 2415483761889, Int.negSucc 561251357793, Int.ofNat 2414932940146, Int.negSucc 2304368900328, Int.ofNat 645894699190, Int.ofNat 1064158414417, Int.negSucc 1581329263274, Int.ofNat 896167602380,
    Int.ofNat 326951601968, Int.negSucc 1197356703934, Int.ofNat 875746547582, Int.ofNat 307536667519, Int.negSucc 945689028239, Int.ofNat 490096553333, Int.ofNat 298238414626, Int.negSucc 584730547583,
    Int.ofNat 279278229487, Int.ofNat 202799900582, Int.negSucc 368721715123, Int.ofNat 141532383746, Int.ofNat 107456809463, Int.negSucc 108907815238, Int.ofNat 121019890966, Int.negSucc 39070281131,
    Int.negSucc 43712744974, Int.ofNat 8749379473, Int.negSucc 44592906884, Int.ofNat 5992395456, Int.negSucc 12983294979, Int.ofNat 1226130271, Int.negSucc 2000956514, Int.ofNat 135405519
],
  [
    Int.ofNat 9999162479760861, Int.ofNat 51708767679021877, Int.negSucc 221922406784140072, Int.ofNat 384092297290167274, Int.negSucc 435993666076087731, Int.ofNat 340726506212338779, Int.negSucc 145035990098989485, Int.negSucc 53195275341256628,
    Int.ofNat 163850072466972834, Int.negSucc 151802951450439812, Int.ofNat 46577921098521402, Int.ofNat 84787058827133508, Int.negSucc 179191780823139522, Int.ofNat 207015023362374111, Int.negSucc 176522230521081867, Int.ofNat 117767105532438032,
    Int.negSucc 60958930695342823, Int.ofNat 22703653046686054, Int.negSucc 4499283953085763, Int.negSucc 653143068998174, Int.ofNat 591300798572357, Int.ofNat 100287038880353, Int.negSucc 183236432744917, Int.negSucc 9198435214677,
    Int.ofNat 74709473364773, Int.ofNat 1584402599594, Int.negSucc 63570334932735, Int.ofNat 42233120990222, Int.ofNat 12990070511054, Int.negSucc 38635265026008, Int.ofNat 26423228240512, Int.negSucc 5305728091087,
    Int.negSucc 3188225259203, Int.ofNat 2303398304236, Int.negSucc 3772049582335, Int.ofNat 9642705083526, Int.negSucc 12895031606303, Int.ofNat 7434147239404, Int.ofNat 3804582942705, Int.negSucc 12128999471222,
    Int.ofNat 11891983558220, Int.negSucc 4092342932131, Int.negSucc 4848478248928, Int.ofNat 8718167018876, Int.negSucc 6316420713951, Int.ofNat 671769718825, Int.ofNat 3944228548024, Int.negSucc 4746850942886,
    Int.ofNat 2337011598781, Int.ofNat 700915260889, Int.negSucc 2498236924189, Int.ofNat 2281184655976, Int.negSucc 503824821072, Int.negSucc 1128878472242, Int.ofNat 1513609788572, Int.negSucc 816188501296,
    Int.negSucc 339637139763, Int.ofNat 1121432226817, Int.negSucc 848656828814, Int.negSucc 220778866965, Int.ofNat 963305848658, Int.negSucc 572860286002, Int.negSucc 348340853775, Int.ofNat 660437585672,
    Int.negSucc 208429333384, Int.negSucc 246339862882, Int.ofNat 299713042517, Int.negSucc 139924053233, Int.negSucc 40545087483, Int.ofNat 188493882122, Int.negSucc 86899468300, Int.ofNat 17140101952,
    Int.negSucc 4046105055, Int.negSucc 57477809999, Int.ofNat 9312131972, Int.negSucc 26152868699, Int.ofNat 2924561390, Int.negSucc 5346618357, Int.ofNat 424815968, Int.negSucc 632310097
],
  [
    Int.ofNat 129667518368759532, Int.negSucc 298579920647938332, Int.ofNat 384092297290167274, Int.negSucc 441294093509236771, Int.ofNat 404297653798052257, Int.negSucc 261123795486832643, Int.ofNat 63287143538679201, Int.ofNat 104968182232600918,
    Int.negSucc 175809493938973348, Int.ofNat 133472946640196688, Int.negSucc 16526676653322050, Int.negSucc 109924435197135086, Int.ofNat 191116608446750446, Int.negSucc 206140053982892642, Int.ofNat 168280505767195518, Int.negSucc 108137367196909259,
    Int.ofNat 53656695801715840, Int.negSucc 18681642056741946, Int.ofNat 2959486452680427, Int.ofNat 953103293807353, Int.negSucc 536123471129939, Int.negSucc 145709397503803, Int.ofNat 176021045678810, Int.ofNat 23123036672525,
    Int.negSucc 73826684220889, Int.negSucc 8472283762703, Int.ofNat 65316380480010, Int.negSucc 38525229973861, Int.negSucc 16609832453414, Int.ofNat 39174611669528, Int.negSucc 24982621427947, Int.ofNat 4062284486654,
    Int.ofNat 3542006782978, Int.negSucc 2388473700211, Int.ofNat 4046921685401, Int.negSucc 9934201002110, Int.ofNat 12727730460449, Int.negSucc 6803304849170, Int.negSucc 4464062637760, Int.ofNat 12344217672302,
    Int.negSucc 11548016857214, Int.ofNat 3536097774904, Int.ofNat 5232542207345, Int.negSucc 8683522934454, Int.ofNat 6014215645776, Int.negSucc 378990180524, Int.negSucc 4042945016099, Int.ofNat 4615117848930,
    Int.negSucc 2188493503398, Int.negSucc 758608440364, Int.ofNat 2478143715949, Int.negSucc 2226156660990, Int.ofNat 514738425027, Int.ofNat 1140288022328, Int.negSucc 1569748153239, Int.ofNat 828776804986,
    Int.ofNat 396152342257, Int.negSucc 1215217043901, Int.ofNat 829463406417, Int.ofNat 368959131162, Int.negSucc 957425075540, Int.ofNat 447091743417, Int.ofNat 338022216938, Int.negSucc 580288912015,
    Int.ofNat 250941434220, Int.ofNat 218435050610, Int.negSucc 365496993618, Int.ofNat 131375424641, Int.ofNat 117116160503, Int.negSucc 110251420479, Int.ofNat 116124068676, Int.negSucc 36736383574,
    Int.negSucc 45785464750, Int.ofNat 9115358569, Int.negSucc 43746286849, Int.ofNat 5822060241, Int.negSucc 12435762076, Int.ofNat 1161201819, Int.negSucc 1880076815, Int.ofNat 125565966
],
  [
    Int.negSucc 208130964884327164, Int.ofNat 425980549336966505, Int.negSucc 435993666076087731, Int.ofNat 404297653798052257, Int.negSucc 300865942559284635, Int.ofNat 136120200056714945, Int.ofNat 38009998760727295, Int.negSucc 155665262831679150,
    Int.ofNat 174539359119821248, Int.negSucc 98708679021889379, Int.negSucc 26441293452678129, Int.ofNat 141417045672607825, Int.negSucc 203245685519578911, Int.ofNat 201745153513246051, Int.negSucc 155521654781228285, Int.ofNat 94842343539342096,
    Int.negSucc 44185982231561452, Int.ofNat 13757086690973922, Int.negSucc 1226826394660880, Int.negSucc 1205081478020864, Int.ofNat 426478894875683, Int.ofNat 202021969853032, Int.negSucc 160213828084508, Int.negSucc 41787269549421,
    Int.ofNat 70760058310370, Int.ofNat 18281570363702, Int.negSucc 67037982572483, Int.ofNat 33130208442064, Int.ofNat 21315053544274, Int.negSucc 39501415609580, Int.ofNat 22911995522225, Int.negSucc 2545280199707,
    Int.negSucc 3792983839222, Int.ofNat 2349299659002, Int.negSucc 4437849050150, Int.ofNat 10386774407102, Int.negSucc 12634123593558, Int.ofNat 6040218069279, Int.ofNat 5316229457558, Int.negSucc 12673919026564,
    Int.ofNat 11231374565915, Int.negSucc 2864497146919, Int.negSucc 5721308299597, Int.ofNat 8772702375046, Int.negSucc 5750202571638, Int.ofNat 1292341366, Int.ofNat 4269931245597, Int.negSucc 4628481697395,
    Int.ofNat 2001153705700, Int.ofNat 986627743706, Int.negSucc 2586289817426, Int.ofNat 2165690227098, Int.negSucc 309606858572, Int.negSucc 1246868278559, Int.ofNat 1496303609831, Int.negSucc 708957565178,
    Int.negSucc 449136810239, Int.ofNat 1144238072299, Int.negSucc 766716681828, Int.negSucc 311637603336, Int.ofNat 967212479271, Int.negSucc 509149763422, Int.negSucc 398052820973, Int.ofNat 656290881733,
    Int.negSucc 170989147636, Int.negSucc 274790867244, Int.ofNat 295755786791, Int.negSucc 118314509018, Int.negSucc 51205095356, Int.ofNat 188450747695, Int.negSucc 83748823861, Int.ofNat 10298854060,
    Int.negSucc 2135615799, Int.negSucc 57394008167, Int.ofNat 9178619878, Int.negSucc 24900447708, Int.ofNat 2740580136, Int.negSucc 4935357892, Int.ofNat 384983820, Int.negSucc 567499706
],
  [
    Int.ofNat 193501867634211606, Int.negSucc 377506865877671942, Int.ofNat 340726506212338779, Int.negSucc 261123795486832643, Int.ofNat 136120200056714945, Int.ofNat 9976957569176901, Int.negSucc 131236498386916862, Int.ofNat 182984959580654606,
    Int.negSucc 147331202034078463, Int.ofNat 44148212163530297, Int.ofNat 79523613224476831, Int.negSucc 174216941403280825, Int.ofNat 211225977726963188, Int.negSucc 191455736832630911, Int.ofNat 137736845774651531, Int.negSucc 78447854516998103,
    Int.ofNat 33385381589623797, Int.negSucc 8573605389235929, Int.negSucc 365439807096191, Int.ofNat 1301167565288735, Int.negSucc 254702781555160, Int.negSucc 257460392353364, Int.ofNat 131692093060182, Int.ofNat 63292408219460,
    Int.negSucc 63815210902035, Int.negSucc 30519970303960, Int.ofNat 67600786338219, Int.negSucc 25435891289896, Int.negSucc 26985778746506, Int.ofNat 39394879528556, Int.negSucc 20055136706631, Int.ofNat 616480698081,
    Int.ofNat 4153829265316, Int.negSucc 2466639180324, Int.ofNat 4992506949883, Int.negSucc 10870918092785, Int.ofNat 12244779756246, Int.negSucc 4862726140942, Int.negSucc 6433971805744, Int.ofNat 12950899221877,
    Int.negSucc 10567074669250, Int.ofNat 1882177495342, Int.ofNat 6340846923723, Int.negSucc 8686210773714, Int.ofNat 5216814733624, Int.ofNat 511688381007, Int.negSucc 4445534062948, Int.ofNat 4422030398726,
    Int.negSucc 1720567716639, Int.negSucc 1133093625925, Int.ofNat 2572468714620, Int.negSucc 2047593291668, Int.ofNat 252233924592, Int.ofNat 1276583152019, Int.negSucc 1529902915211, Int.ofNat 687290228981,
    Int.ofNat 528523459220, Int.negSucc 1237503350679, Int.ofNat 729058187408, Int.ofNat 486513650559, Int.negSucc 970592552879, Int.ofNat 357566149958, Int.ofNat 413211935980, Int.negSucc 565872170851,
    Int.ofNat 192748824908, Int.ofNat 247157815805, Int.negSucc 356013577968, Int.ofNat 110661342125, Int.ofNat 135161175604, Int.negSucc 112138013435, Int.ofNat 105943960468, Int.negSucc 32138456360,
    Int.negSucc 49546179318, Int.ofNat 9735316689, Int.negSucc 41989878175, Int.ofNat 5478698121, Int.negSucc 11384967875, Int.ofNat 1038833179, Int.negSucc 1656084087, Int.ofNat 107681106
],
  [
    Int.negSucc 105369818997589807, Int.ofNat 194594404056544337, Int.negSucc 145035990098989485, Int.ofNat 63287143538679201, Int.ofNat 38009998760727295, Int.negSucc 131236498386916862, Int.ofNat 182183333770292049, Int.negSucc 167161479722508865,
    Int.ofNat 87766391984118555, Int.ofNat 27321773899530228, Int.negSucc 135623870236083691, Int.ofNat 201281756810101623, Int.negSucc 210428516948474780, Int.ofNat 173480102762356952, Int.negSucc 115161696811359425, Int.ofNat 60058522144332851,
    Int.negSucc 22350279379135772, Int.ofNat 3830374515468043, Int.ofNat 1516166092707082, Int.negSucc 1175940155510066, Int.ofNat 36821905465158, Int.ofNat 294020749523352, Int.negSucc 87315464317957, Int.negSucc 84288857367294,
    Int.ofNat 51215812784657, Int.ofNat 44564769811753, Int.negSucc 66060275069779, Int.ofNat 15614177870818, Int.ofNat 32891976904712, Int.negSucc 38306477326843, Int.ofNat 16448929050479, Int.ofNat 1359391731251,
    Int.negSucc 4274721320223, Int.ofNat 2476372035451, Int.negSucc 5673772419629, Int.ofNat 11422813379440, Int.negSucc 11799652489135, Int.ofNat 3516062452794, Int.ofNat 7660127531613, Int.negSucc 13203804009065,
    Int.ofNat 9847784350098, Int.negSucc 802555489239, Int.negSucc 6979449760199, Int.ofNat 8642000957592, Int.negSucc 4704986758601, Int.negSucc 1072301969363, Int.ofNat 4694968421436, Int.negSucc 4338591660553,
    Int.ofNat 1422494953132, Int.ofNat 1424692685672, Int.negSucc 2677739784001, Int.ofNat 1938216228076, Int.ofNat 10025491781, Int.negSucc 1414994395522, Int.ofNat 1441739450290, Int.negSucc 521827894775,
    Int.negSucc 620993379852, Int.ofNat 1161828837930, Int.negSucc 618094526549, Int.negSucc 455675801665, Int.ofNat 956466854221, Int.negSucc 395723165974, Int.negSucc 472523653296, Int.ofNat 638793809426,
    Int.negSucc 107471179929, Int.negSucc 317003359773, Int.ofNat 285415144846, Int.negSucc 81659676662, Int.negSucc 67587400912, Int.ofNat 186333558192, Int.negSucc 78034569784, Int.negSucc 651155783,
    Int.ofNat 772285106, Int.negSucc 56876453294, Int.ofNat 8891010515, Int.negSucc 22860120354, Int.ofNat 2448483758, Int.negSucc 4303612192, Int.ofNat 325294585, Int.negSucc 471993554
],
  [
    Int.negSucc 1901067744326750, Int.ofNat 16715021499468827, Int.negSucc 53195275341256628, Int.ofNat 104968182232600918, Int.negSucc 155665262831679150, Int.ofNat 182984959580654606, Int.negSucc 167161479722508865, Int.ofNat 102056152335363039,
    Int.negSucc 1468761817549142, Int.negSucc 104778629316604533, Int.ofNat 183899602970819668, Int.negSucc 215019475973675964, Int.ofNat 197325150703090852, Int.negSucc 147486435230885363, Int.ofNat 89127596938355488, Int.negSucc 41323287544108642,
    Int.ofNat 12299826228799494, Int.negSucc 150154046232569, Int.negSucc 2034211364088894, Int.ofNat 834006243001812, Int.ofNat 186285489954865, Int.negSucc 292928212291397, Int.ofNat 28516745726369, Int.ofNat 99431002246229,
    Int.negSucc 31601804107273, Int.negSucc 58666231389025, Int.ofNat 60919880505696, Int.negSucc 3446501962231, Int.negSucc 38540204860291, Int.ofNat 35992869627680, Int.negSucc 12121962895012, Int.negSucc 3394548405925,
    Int.ofNat 4363263072354, Int.negSucc 2721012107489, Int.ofNat 6571290716469, Int.negSucc 11921068961843, Int.ofNat 10926987935138, Int.negSucc 1707086137577, Int.negSucc 9073950720774, Int.ofNat 13287461809336,
    Int.negSucc 8706887391276, Int.negSucc 580344569579, Int.ofNat 7690069273270, Int.negSucc 8368843843258, Int.ofNat 3892137061766, Int.ofNat 1765015738346, Int.negSucc 4871571848755, Int.ofNat 4004267828305,
    Int.negSucc 1000157173361, Int.negSucc 1635163185574, Int.ofNat 2634091539709, Int.negSucc 1731385612164, Int.negSucc 134674993514, Int.ofNat 1438663977511, Int.negSucc 1430662192905, Int.ofNat 462264829329,
    Int.ofNat 708915252010, Int.negSucc 1237198208226, Int.ofNat 561730121243, Int.ofNat 646638536739, Int.negSucc 964597289310, Int.ofNat 217009706596, Int.ofNat 513326481987, Int.negSucc 531105268625,
    Int.ofNat 103142840296, Int.ofNat 283424245785, Int.negSucc 334618697686, Int.ofNat 79049173848, Int.ofNat 158807637503, Int.negSucc 113046462903, Int.ofNat 89916699270, Int.negSucc 25478722144,
    Int.negSucc 54231620778, Int.ofNat 10402609188, Int.negSucc 39231797126, Int.ofNat 4963295981, Int.negSucc 9919980388, Int.ofNat 873389867, Int.negSucc 1361344192, Int.ofNat 84908584
]
]

private def bx_LHB_4_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 72998886032073545, Int.negSucc 151157574911677552, Int.ofNat 163850072466972834, Int.negSucc 175809493938973348, Int.ofNat 174539359119821248, Int.negSucc 147331202034078463, Int.ofNat 87766391984118555, Int.negSucc 1468761817549142,
    Int.negSucc 93214041961353071, Int.ofNat 171497168734928193, Int.negSucc 212792462896033693, Int.ofNat 209825287185183286, Int.negSucc 171034243181846929, Int.ofNat 115219881504422526, Int.negSucc 62080122967971065, Int.ofNat 24205562479873388,
    Int.negSucc 4337033473814990, Int.negSucc 2071876258074234, Int.ofNat 1898895094076008, Int.negSucc 357862367178154, Int.negSucc 357605153887464, Int.ofNat 241431168113853, Int.ofNat 37526103944014, Int.negSucc 102585807316664,
    Int.ofNat 5104119641041, Int.ofNat 70470841503385, Int.negSucc 51193424839488, Int.negSucc 10171770187029, Int.ofNat 42751819802190, Int.negSucc 31929660300742, Int.ofNat 7258531509304, Int.ofNat 5081862110979,
    Int.negSucc 4127385254940, Int.ofNat 2944741535718, Int.negSucc 7567901771997, Int.ofNat 12293952823173, Int.negSucc 9813600273306, Int.negSucc 267898914540, Int.ofNat 10422281100781, Int.negSucc 13137920847360,
    Int.ofNat 7420918233788, Int.ofNat 1996924916902, Int.negSucc 8277532972479, Int.ofNat 8023732923161, Int.negSucc 3092781825164, Int.negSucc 2435545577666, Int.ofNat 5035724174256, Int.negSucc 3761997985495,
    Int.ofNat 600077930274, Int.ofNat 1943871073253, Int.negSucc 2691210923723, Int.ofNat 1558189449006, Int.ofNat 436762936545, Int.negSucc 1586162516196, Int.ofNat 1315169190341, Int.negSucc 249518038150,
    Int.negSucc 833426259546, Int.ofNat 1143753470993, Int.negSucc 390734919398, Int.negSucc 636765494443, Int.ofNat 906343490704, Int.negSucc 226125356153, Int.negSucc 556988247273, Int.ofNat 593217849238,
    Int.negSucc 18382014290, Int.negSucc 364146910017, Int.ofNat 263739000853, Int.negSucc 30107671493, Int.negSucc 87361951754, Int.ofNat 179344622429, Int.negSucc 69277795708, Int.negSucc 14862961985,
    Int.ofNat 4260747874, Int.negSucc 55438114040, Int.ofNat 8376480887, Int.negSucc 20124350792, Int.ofNat 2071781880, Int.negSucc 3525554356, Int.ofNat 254533444, Int.negSucc 361481206
],
  [
    Int.negSucc 80752192180933286, Int.ofNat 159533424722074784, Int.negSucc 151802951450439812, Int.ofNat 133472946640196688, Int.negSucc 98708679021889379, Int.ofNat 44148212163530297, Int.ofNat 27321773899530228, Int.negSucc 104778629316604533,
    Int.ofNat 171497168734928193, Int.negSucc 211070559036320642, Int.ofNat 214562097731023742, Int.negSucc 184649861636085591, Int.ofNat 134254880249250345, Int.negSucc 80437745868500215, Int.ofNat 37119414638613123, Int.negSucc 10526973147225402,
    Int.negSucc 838893140174316, Int.ofNat 2784400573951430, Int.negSucc 1272427412579526, Int.negSucc 116099124561755, Int.ofNat 426002904071668, Int.negSucc 142402018831785, Int.negSucc 96580336248364, Int.ofNat 88153790314760,
    Int.ofNat 26083745499409, Int.negSucc 76681445622795, Int.ofNat 36106769216337, Int.ofNat 24389126079747, Int.negSucc 44756744892780, Int.ofNat 26201617684815, Int.negSucc 2252223585220, Int.negSucc 6332849506376,
    Int.ofNat 3828982928539, Int.negSucc 3555076717684, Int.ofNat 8771105137047, Int.negSucc 12434371476428, Int.ofNat 8135465326757, Int.ofNat 2668239564928, Int.negSucc 11783429022420, Int.ofNat 12671797631491,
    Int.negSucc 5679918238423, Int.negSucc 3643457000070, Int.ofNat 8838032703034, Int.negSucc 7404238978641, Int.ofNat 1990450061615, Int.ofNat 3210083471576, Int.negSucc 5102259224029, Int.ofNat 3249264212308,
    Int.negSucc 49178996903, Int.negSucc 2172516467860, Int.ofNat 2572382479829, Int.negSucc 1240723045848, Int.negSucc 618421449699, Int.ofNat 1571253600725, Int.negSucc 1232640788750, Int.ofNat 149741854800,
    Int.ofNat 907954039031, Int.negSucc 1175066090310, Int.ofNat 316141298424, Int.ofNat 822513575397, Int.negSucc 909845270871, Int.ofNat 25097347517, Int.ofNat 619048185908, Int.negSucc 462710826342,
    Int.negSucc 16527754610, Int.ofNat 318146832264, Int.negSucc 294129093016, Int.ofNat 37126672044, Int.ofNat 183449083846, Int.negSucc 110949749158, Int.ofNat 67721546765, Int.negSucc 17192689064,
    Int.negSucc 58739971006, Int.ofNat 10853648423, Int.negSucc 35414092991, Int.ofNat 4290794753, Int.negSucc 8172738658, Int.ofNat 684584835, Int.negSucc 1036823869, Int.ofNat 61003435
],
  [
    Int.ofNat 34709401709569731, Int.negSucc 63844678708836714, Int.ofNat 46577921098521402, Int.negSucc 16526676653322050, Int.negSucc 26441293452678129, Int.ofNat 79523613224476831, Int.negSucc 135623870236083691, Int.ofNat 183899602970819668,
    Int.negSucc 212792462896033693, Int.ofNat 214562097731023742, Int.negSucc 189013835235822147, Int.ofNat 144119381972823234, Int.negSucc 92875156356157898, Int.ofNat 47972251466289064, Int.negSucc 17137483361437256, Int.ofNat 1430577812600923,
    Int.ofNat 3150614244346978, Int.negSucc 2301394402288756, Int.ofNat 448645244819415, Int.ofNat 446657256498727, Int.negSucc 369441456308978, Int.ofNat 17466922262410, Int.ofNat 131844389503965, Int.negSucc 54586818806665,
    Int.negSucc 56709093835542, Int.ofNat 74079130041479, Int.negSucc 16207457711685, Int.negSucc 37126274890069, Int.ofNat 43334406389534, Int.negSucc 18738601963913, Int.negSucc 2501808648052, Int.ofNat 6847373679490,
    Int.negSucc 3346136658121, Int.ofNat 4292593047129, Int.negSucc 9918303325782, Int.ofNat 12130502586242, Int.negSucc 6037947512967, Int.negSucc 5113035377854, Int.ofNat 12791544853389, Int.negSucc 11729418358745,
    Int.ofNat 3749985941686, Int.ofNat 5183792196734, Int.negSucc 9083414825030, Int.ofNat 6590517951702, Int.negSucc 921670414892, Int.negSucc 3854087434796, Int.ofNat 5043389971355, Int.negSucc 2794386878173,
    Int.negSucc 416505947256, Int.ofNat 2425382364898, Int.negSucc 2523488107761, Int.ofNat 995106402618, Int.ofNat 923451202298, Int.negSucc 1690463913394, Int.ofNat 1078250566020, Int.ofNat 100761115486,
    Int.negSucc 1046341822154, Int.ofNat 1050309354055, Int.negSucc 80765660926, Int.negSucc 823780394844, Int.ofNat 786731056522, Int.negSucc 550911710, Int.negSucc 627799111220, Int.ofNat 502421286307,
    Int.ofNat 91426093951, Int.negSucc 402584018412, Int.ofNat 225418069913, Int.ofNat 34044620920, Int.negSucc 106960301619, Int.ofNat 164249726288, Int.negSucc 57223316553, Int.negSucc 30893295224,
    Int.ofNat 7766540060, Int.negSucc 52562320860, Int.ofNat 7578295982, Int.negSucc 16855388272, Int.ofNat 1644730705, Int.negSucc 2691486393, Int.ofNat 182581744, Int.negSucc 252511657
],
  [
    Int.ofNat 31730349425700978, Int.negSucc 68875398484105827, Int.ofNat 84787058827133508, Int.negSucc 109924435197135086, Int.ofNat 141417045672607825, Int.negSucc 174216941403280825, Int.ofNat 201281756810101623, Int.negSucc 215019475973675964,
    Int.ofNat 209825287185183286, Int.negSucc 184649861636085591, Int.ofNat 144119381972823234, Int.negSucc 97251062654572637, Int.ofNat 54132271493805204, Int.negSucc 22177997411022799, Int.ofNat 3875362028835880, Int.ofNat 2998425256630754,
    Int.negSucc 3171375774480366, Int.ofNat 1195007044817570, Int.ofNat 254267953413520, Int.negSucc 546671072524068, Int.ofNat 211407736953510, Int.ofNat 96305526793425, Int.negSucc 129332036734308, Int.ofNat 6174014949757,
    Int.ofNat 79694557519470, Int.negSucc 60480791173252, Int.negSucc 6664540372719, Int.ofNat 46441668339458, Int.negSucc 38189718847724, Int.ofNat 10396026292543, Int.ofNat 6276434962580, Int.negSucc 6605213380591,
    Int.ofNat 3030613980926, Int.negSucc 5546642374551, Int.ofNat 11076372648551, Int.negSucc 11325698387052, Int.ofNat 3345593670064, Int.ofNat 7757291555835, Int.negSucc 13524582438445, Int.ofNat 10353449192593,
    Int.negSucc 1451615599553, Int.negSucc 6773554748050, Int.ofNat 9172967406597, Int.negSucc 5506158883261, Int.negSucc 383323889861, Int.ofNat 4535652446298, Int.negSucc 4871889537807, Int.ofNat 2087584229624,
    Int.ofNat 1038272928736, Int.negSucc 2602512827146, Int.ofNat 2286327287373, Int.negSucc 564852592895, Int.negSucc 1134877279702, Int.ofNat 1600461027842, Int.negSucc 900932450069, Int.negSucc 236547670322,
    Int.ofNat 1077516224489, Int.negSucc 1005666763779, Int.negSucc 6977623799, Int.ofNat 969546917338, Int.negSucc 772640357016, Int.negSucc 206792843916, Int.ofNat 700172733976, Int.negSucc 348548095362,
    Int.negSucc 157934833473, Int.ofNat 338760982412, Int.negSucc 227973238572, Int.negSucc 12482040124, Int.ofNat 202596893459, Int.negSucc 103741490453, Int.ofNat 39843972264, Int.negSucc 8039188132,
    Int.negSucc 61749557900, Int.ofNat 10827861562, Int.negSucc 30588831831, Int.ofNat 3499652716, Int.negSucc 6309067358, Int.ofNat 494695359, Int.negSucc 724134800, Int.ofNat 39408424
],
  [
    Int.negSucc 83859417263850710, Int.ofNat 170745281024210345, Int.negSucc 179191780823139522, Int.ofNat 191116608446750446, Int.negSucc 203245685519578911, Int.ofNat 211225977726963188, Int.negSucc 210428516948474780, Int.ofNat 197325150703090852,
    Int.negSucc 171034243181846929, Int.ofNat 134254880249250345, Int.negSucc 92875156356157898, Int.ofNat 54132271493805204, Int.negSucc 24058179882903880, Int.ofNat 5447174226699636, Int.ofNat 2643991591719106, Int.negSucc 3737029909830990,
    Int.ofNat 1910764223725414, Int.negSucc 84801401886829, Int.negSucc 615713604667141, Int.ofNat 421843446969247, Int.negSucc 15804326684357, Int.negSucc 161015816335970, Int.ofNat 86778633582131, Int.ofNat 45382421923402,
    Int.negSucc 87259213308588, Int.ofNat 36081126968915, Int.ofNat 29028967466769, Int.negSucc 49969866120626, Int.ofNat 29173618442532, Int.negSucc 1872129828969, Int.negSucc 8735596528202, Int.ofNat 5695630750516,
    Int.negSucc 2982252874794, Int.ofNat 6974512603004, Int.negSucc 11787997918062, Int.ofNat 9700829193003, Int.negSucc 207033919306, Int.negSucc 10128493139843, Int.ofNat 13543064169292, Int.negSucc 8324222583674,
    Int.negSucc 959940141990, Int.ofNat 8034290076433, Int.negSucc 8751477812823, Int.ofNat 4145885294468, Int.ofNat 1588782417497, Int.negSucc 4951292370960, Int.ofNat 4457982354325, Int.negSucc 1411157364726,
    Int.negSucc 1491319856100, Int.ofNat 2705557833164, Int.negSucc 2075202856226, Int.ofNat 257199535209, Int.ofNat 1381498314378, Int.negSucc 1641909326111, Int.ofNat 704045090468, Int.ofNat 496450850398,
    Int.negSucc 1197418786940, Int.ofNat 841021067543, Int.ofNat 293843830319, Int.negSucc 966531073918, Int.ofNat 571068766959, Int.ofNat 265038334206, Int.negSucc 652949236477, Int.ofNat 352592980879,
    Int.ofNat 209557341693, Int.negSucc 414436671583, Int.ofNat 166877566157, Int.ofNat 104735239612, Int.negSucc 121722859761, Int.ofNat 138303608416, Int.negSucc 42184383331, Int.negSucc 46633137925,
    Int.ofNat 10649005986, Int.negSucc 47866868987, Int.ofNat 6488967640, Int.negSucc 13294356150, Int.ofNat 1209802666, Int.negSucc 1893638885, Int.ofNat 118374612, Int.negSucc 158728210
],
  [
    Int.ofNat 103111937554644021, Int.negSucc 206550754029363051, Int.ofNat 207015023362374111, Int.negSucc 206140053982892642, Int.ofNat 201745153513246051, Int.negSucc 191455736832630911, Int.ofNat 173480102762356952, Int.negSucc 147486435230885363,
    Int.ofNat 115219881504422526, Int.negSucc 80437745868500215, Int.ofNat 47972251466289064, Int.negSucc 22177997411022799, Int.ofNat 5447174226699636, Int.ofNat 2470160873244572, Int.negSucc 3996812945333228, Int.ofNat 2411843362235800,
    Int.negSucc 432204393522246, Int.negSucc 588389069341880, Int.ofNat 592031185984238, Int.negSucc 167781002219151, Int.negSucc 138307821029620, Int.ofNat 154924361231419, Int.negSucc 16751179501923, Int.negSucc 84628339949748,
    Int.ofNat 75043910042227, Int.negSucc 4662464401081, Int.negSucc 46380383337123, Int.ofNat 46505957662019, Int.negSucc 17576403294157, Int.negSucc 5290545419484, Int.ofNat 9303539194375, Int.negSucc 4378112611530,
    Int.ofNat 3510194675609, Int.negSucc 8748731481194, Int.ofNat 12038602033256, Int.negSucc 7355082158908, Int.negSucc 3264180440884, Int.ofNat 12216782827813, Int.negSucc 12954812789128, Int.ofNat 5890986327583,
    Int.ofNat 3455938198478, Int.negSucc 9054004798050, Int.ofNat 8061994611750, Int.negSucc 2620504865497, Int.negSucc 2864372344069, Int.ofNat 5300772429452, Int.negSucc 3948376057920, Int.ofNat 568613452494,
    Int.ofNat 2067451728208, Int.negSucc 2745504582279, Int.ofNat 1698721295864, Int.ofNat 248488859011, Int.negSucc 1573133170776, Int.ofNat 1447075392240, Int.negSucc 425741299733, Int.negSucc 651412516302,
    Int.ofNat 1151352699592, Int.negSucc 691716739093, Int.negSucc 380953928929, Int.ofNat 1025931650213, Int.negSucc 526326475391, Int.negSucc 447583270821, Int.ofNat 717118794622, Int.negSucc 184261128091,
    Int.negSucc 301752893310, Int.ofNat 330881639236, Int.negSucc 133578345627, Int.negSucc 64171668647, Int.ofNat 208520723248, Int.negSucc 89908711943, Int.ofNat 8140530033, Int.ofNat 890398794,
    Int.negSucc 61955179744, Int.ofNat 10144019642, Int.negSucc 24982478398, Int.ofNat 2654986321, Int.negSucc 4508954106, Int.ofNat 324602675, Int.negSucc 457225466, Int.ofNat 22464097
],
  [
    Int.negSucc 91225577648244097, Int.ofNat 181030208314329244, Int.negSucc 176522230521081867, Int.ofNat 168280505767195518, Int.negSucc 155521654781228285, Int.ofNat 137736845774651531, Int.negSucc 115161696811359425, Int.ofNat 89127596938355488,
    Int.negSucc 62080122967971065, Int.ofNat 37119414638613123, Int.negSucc 17137483361437256, Int.ofNat 3875362028835880, Int.ofNat 2643991591719106, Int.negSucc 3996812945333228, Int.ofNat 2589839617210960, Int.negSucc 647702498261472,
    Int.negSucc 526924626931451, Int.ofNat 698437570676952, Int.negSucc 311941111745170, Int.negSucc 77862189408655, Int.ofNat 193954159558514, Int.negSucc 85766466818824, Int.negSucc 54775235297649, Int.ofNat 97266602970095,
    Int.negSucc 43944364053059, Int.negSucc 27059505588346, Int.ofNat 54613178498319, Int.negSucc 36101283136976, Int.ofNat 5125242011833, Int.ofNat 10177499562441, Int.negSucc 8340208978089, Int.ofNat 3266163694259,
    Int.negSucc 4757816790595, Int.ofNat 10334188228744, Int.negSucc 11255132000717, Int.ofNat 4016938559751, Int.ofNat 6860583992564, Int.negSucc 13533309910848, Int.ofNat 11378975892898, Int.negSucc 2853972254471,
    Int.negSucc 5817062257821, Int.ofNat 9494746987958, Int.negSucc 6760156405128, Int.ofNat 842565052011, Int.ofNat 3929159800095, Int.negSucc 5264448999406, Int.ofNat 3120633078228, Int.ofNat 252795001649,
    Int.negSucc 2388893490518, Int.ofNat 2607731391929, Int.negSucc 1296764561490, Int.negSucc 576802583737, Int.ofNat 1681144947685, Int.negSucc 1360473584157, Int.ofNat 198853556930, Int.ofNat 869218522966,
    Int.negSucc 1206775124374, Int.ofNat 491547625950, Int.ofNat 678833986543, Int.negSucc 998562312969, Int.ofNat 251807200734, Int.ofNat 530034867159, Int.negSucc 597736529130, Int.ofNat 142349616703,
    Int.ofNat 314195716307, Int.negSucc 380801762046, Int.ofNat 89064035816, Int.ofNat 171112670887, Int.negSucc 126643176861, Int.ofNat 100550818390, Int.negSucc 25321691337, Int.negSucc 59467563659,
    Int.ofNat 12319798639, Int.negSucc 41282689295, Int.ofNat 5173326651, Int.negSucc 9745611939, Int.ofNat 811184411, Int.negSucc 1209580803, Int.ofNat 68018182, Int.negSucc 88100153
],
  [
    Int.ofNat 62733238797948829, Int.negSucc 123545807173674465, Int.ofNat 117767105532438032, Int.negSucc 108137367196909259, Int.ofNat 94842343539342096, Int.negSucc 78447854516998103, Int.ofNat 60058522144332851, Int.negSucc 41323287544108642,
    Int.ofNat 24205562479873388, Int.negSucc 10526973147225402, Int.ofNat 1430577812600923, Int.ofNat 2998425256630754, Int.negSucc 3737029909830990, Int.ofNat 2411843362235800, Int.negSucc 647702498261472, Int.negSucc 497136598963784,
    Int.ofNat 745668166798875, Int.negSucc 411343821541413, Int.negSucc 11757516304567, Int.ofNat 204983934530931, Int.negSucc 143840815216738, Int.negSucc 10895235339356, Int.ofNat 99724410363753, Int.negSucc 78035635713911,
    Int.ofNat 2520346716469, Int.ofNat 50529759427691, Int.negSucc 51249032786385, Int.ofNat 20845546150508, Int.ofNat 5562988055551, Int.negSucc 11791107966343, Int.ofNat 6078249122556, Int.negSucc 2760258075243,
    Int.ofNat 6602455409446, Int.negSucc 11505168237003, Int.ofNat 9437381581318, Int.negSucc 108795761595, Int.negSucc 10089277068340, Int.ofNat 13926444627939, Int.negSucc 9020319968357, Int.negSucc 281950444469,
    Int.ofNat 7777989933329, Int.negSucc 9376036945911, Int.ofNat 5177933966434, Int.ofNat 859737619924, Int.negSucc 4807513178611, Int.ofNat 5049230782649, Int.negSucc 2269214840207, Int.negSucc 1072522121174,
    Int.ofNat 2754308175374, Int.negSucc 2433467745414, Int.ofNat 807051782677, Int.ofNat 1065954214471, Int.negSucc 1784121517043, Int.ofNat 1055526722984, Int.ofNat 152327024335, Int.negSucc 1009208907906,
    Int.ofNat 1056934975338, Int.negSucc 228584676762, Int.negSucc 740635638324, Int.ofNat 924603260360, Int.negSucc 169653800027, Int.negSucc 642560520299, Int.ofNat 629576963874, Int.ofNat 18390482005,
    Int.negSucc 416192257411, Int.ofNat 282391738823, Int.negSucc 16505587126, Int.negSucc 109244817565, Int.ofNat 193993283029, Int.negSucc 69350729373, Int.negSucc 23863146376, Int.ofNat 8312664423,
    Int.negSucc 58419231951, Int.ofNat 8773463371, Int.negSucc 19016004303, Int.ofNat 1840719769, Int.negSucc 2936527318, Int.ofNat 189481543, Int.negSucc 255934067, Int.ofNat 10999502
]
]

private def bx_LHB_4_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 33548898276905490, Int.ofNat 65539627362434838, Int.negSucc 60958930695342823, Int.ofNat 53656695801715840, Int.negSucc 44185982231561452, Int.ofNat 33385381589623797, Int.negSucc 22350279379135772, Int.ofNat 12299826228799494,
    Int.negSucc 4337033473814990, Int.negSucc 838893140174316, Int.ofNat 3150614244346978, Int.negSucc 3171375774480366, Int.ofNat 1910764223725414, Int.negSucc 432204393522246, Int.negSucc 526924626931451, Int.ofNat 745668166798875,
    Int.negSucc 446493898097979, Int.ofNat 30120791468031, Int.ofNat 201665351648450, Int.negSucc 182138478023527, Int.ofNat 32044782155798, Int.ofNat 88208694310098, Int.negSucc 100552781007573, Int.ofNat 33872648417518,
    Int.ofNat 36409007910441, Int.negSucc 59321133290059, Int.ofNat 37487670838406, Int.negSucc 4539049335899, Int.negSucc 12358679836480, Int.ofNat 10444013907444, Int.negSucc 3824784032539, Int.ofNat 3519811897593,
    Int.negSucc 8856993428920, Int.ofNat 11622791034140, Int.negSucc 6227320614507, Int.negSucc 4351629432959, Int.ofNat 12708600821537, Int.negSucc 13099948924369, Int.ofNat 5770398890631, Int.ofNat 3606916169254,
    Int.negSucc 9227344695861, Int.ofNat 8543507000070, Int.negSucc 3104522631615, Int.negSucc 2640730463702, Int.ofNat 5357396105570, Int.negSucc 4418349553272, Int.ofNat 1124409305242, Int.ofNat 1856047027899,
    Int.negSucc 2814188998093, Int.ofNat 2011632496206, Int.negSucc 246937973524, Int.negSucc 1338912377773, Int.ofNat 1678137017448, Int.negSucc 812422110182, Int.negSucc 374684118317, Int.ofNat 1115929782331,
    Int.negSucc 997679348174, Int.ofNat 18502727618, Int.ofNat 977072246144, Int.negSucc 853397438825, Int.negSucc 139983744430, Int.ofNat 726567022217, Int.negSucc 437829028573, Int.negSucc 106643055031,
    Int.ofNat 376071010873, Int.negSucc 288566376596, Int.ofNat 55727546, Int.ofNat 218239283608, Int.negSucc 117843010348, Int.ofNat 53190725041, Int.negSucc 8679535523, Int.negSucc 66768145119,
    Int.ofNat 12415798420, Int.negSucc 33186135669, Int.ofNat 3768040786, Int.negSucc 6529716542, Int.ofNat 485282130, Int.negSucc 687387312, Int.ofNat 33694713, Int.negSucc 42028378
],
  [
    Int.ofNat 13116089503970822, Int.negSucc 25323953438183953, Int.ofNat 22703653046686054, Int.negSucc 18681642056741946, Int.ofNat 13757086690973922, Int.negSucc 8573605389235929, Int.ofNat 3830374515468043, Int.negSucc 150154046232569,
    Int.negSucc 2071876258074234, Int.ofNat 2784400573951430, Int.negSucc 2301394402288756, Int.ofNat 1195007044817570, Int.negSucc 84801401886829, Int.negSucc 588389069341880, Int.ofNat 698437570676952, Int.negSucc 411343821541413,
    Int.ofNat 30120791468031, Int.ofNat 198688413514049, Int.negSucc 200432422519286, Int.ofNat 62145560221329, Int.ofNat 72436922650161, Int.negSucc 111921950130496, Int.ofNat 60207286078241, Int.ofNat 17242130489925,
    Int.negSucc 59608841088583, Int.ofNat 51220103701588, Int.negSucc 17536981122287, Int.negSucc 8693032027201, Int.ofNat 14124738480319, Int.negSucc 7082751660721, Int.ofNat 2385341383969, Int.negSucc 5357527441117,
    Int.ofNat 10653944977720, Int.negSucc 10230175357288, Int.ofNat 1920007243859, Int.ofNat 8547625466311, Int.negSucc 13977419064522, Int.ofNat 10926141090250, Int.negSucc 1985850455253, Int.negSucc 6434870890210,
    Int.ofNat 9752626265656, Int.negSucc 6986642969620, Int.ofNat 917272075473, Int.ofNat 4008358545389, Int.negSucc 5453920120272, Int.ofNat 3544168809199, Int.negSucc 86816029365, Int.negSucc 2413321543586,
    Int.ofNat 2806169998143, Int.negSucc 1595181696575, Int.negSucc 265122576995, Int.ofNat 1669899309679, Int.negSucc 1622124511630, Int.ofNat 435807134828, Int.ofNat 723690548043, Int.negSucc 1190443883865,
    Int.ofNat 743384388277, Int.ofNat 325731560239, Int.negSucc 981159822171, Int.ofNat 621672822238, Int.ofNat 251670056250, Int.negSucc 720683873517, Int.ofNat 414555008455, Int.ofNat 225095253928,
    Int.negSucc 461673087802, Int.ofNat 189834130619, Int.ofNat 106356391105, Int.negSucc 137399740048, Int.ofNat 155158328072, Int.negSucc 44037459849, Int.negSucc 51282316698, Int.ofNat 13066542495,
    Int.negSucc 50956563184, Int.ofNat 6878064437, Int.negSucc 13252454222, Int.ofNat 1140397923, Int.negSucc 1706563269, Int.ofNat 95645196, Int.negSucc 123552747, Int.ofNat 4445105
],
  [
    Int.negSucc 2964675468362353, Int.ofNat 5554686021089786, Int.negSucc 4499283953085763, Int.ofNat 2959486452680427, Int.negSucc 1226826394660880, Int.negSucc 365439807096191, Int.ofNat 1516166092707082, Int.negSucc 2034211364088894,
    Int.ofNat 1898895094076008, Int.negSucc 1272427412579526, Int.ofNat 448645244819415, Int.ofNat 254267953413520, Int.negSucc 615713604667141, Int.ofNat 592031185984238, Int.negSucc 311941111745170, Int.negSucc 11757516304567,
    Int.ofNat 201665351648450, Int.negSucc 200432422519286, Int.ofNat 72708212427548, Int.ofNat 62007778180716, Int.negSucc 115912601643253, Int.ofNat 78308512323305, Int.negSucc 744173255429, Int.negSucc 54687097749264,
    Int.ofNat 60476738935370, Int.negSucc 30712268512978, Int.negSucc 1686302522725, Int.ofNat 15396107450927, Int.negSucc 11381009613974, Int.ofNat 3562298368204, Int.negSucc 2847156974763, Int.ofNat 8054207416747,
    Int.negSucc 11445587634386, Int.ofNat 7123489777302, Int.ofNat 3161579797291, Int.negSucc 12073236497030, Int.ofNat 13831788755064, Int.negSucc 7590309293083, Int.negSucc 1996369626943, Int.ofNat 8723688073240,
    Int.negSucc 9461847829610, Int.ofNat 4880067457799, Int.ofNat 1345835124459, Int.negSucc 5159573889927, Int.ofNat 5178050071133, Int.negSucc 2390776896707, Int.negSucc 1077271912091, Int.ofNat 2902446229338,
    Int.negSucc 2524431135610, Int.ofNat 946082010954, Int.ofNat 863189568602, Int.negSucc 1791246355985, Int.ofNat 1274683806439, Int.negSucc 59990864626, Int.negSucc 886652031610, Int.ofNat 1122016969312,
    Int.negSucc 537411802642, Int.negSucc 495835019357, Int.ofNat 1063813650523, Int.negSucc 498175270467, Int.negSucc 520318141560, Int.ofNat 771961189225, Int.negSucc 178502493628, Int.negSucc 343085557196,
    Int.ofNat 366704774994, Int.negSucc 140004820574, Int.negSucc 84231784594, Int.ofNat 230621864629, Int.negSucc 94502440299, Int.ofNat 2328537199, Int.ofNat 5188579331, Int.negSucc 66690147798,
    Int.ofNat 10954629990, Int.negSucc 24405726732, Int.ofNat 2449928208, Int.negSucc 3912647926, Int.ofNat 251587441, Int.negSucc 337891483, Int.ofNat 13817770, Int.negSucc 16557282
],
  [
    Int.negSucc 164304363367308, Int.ofNat 417252267317025, Int.negSucc 653143068998174, Int.ofNat 953103293807353, Int.negSucc 1205081478020864, Int.ofNat 1301167565288735, Int.negSucc 1175940155510066, Int.ofNat 834006243001812,
    Int.negSucc 357862367178154, Int.negSucc 116099124561755, Int.ofNat 446657256498727, Int.negSucc 546671072524068, Int.ofNat 421843446969247, Int.negSucc 167781002219151, Int.negSucc 77862189408655, Int.ofNat 204983934530931,
    Int.negSucc 182138478023527, Int.ofNat 62145560221329, Int.ofNat 62007778180716, Int.negSucc 116547842582588, Int.ofNat 87107583378491, Int.negSucc 13206154369504, Int.negSucc 48607303981133, Int.ofNat 65154148726202,
    Int.negSucc 41627719161368, Int.ofNat 6462713851759, Int.ofNat 14384202237339, Int.negSucc 15156170088033, Int.ofNat 6517289784284, Int.negSucc 1785877608797, Int.ofNat 5080486813095, Int.negSucc 10350164598317,
    Int.ofNat 10130416305533, Int.negSucc 2262629485463, Int.negSucc 8242965489611, Int.ofNat 14035161501737, Int.negSucc 11735955462548, Int.ofNat 3225955931435, Int.ofNat 5741832507742, Int.negSucc 9880476214518,
    Int.ofNat 8022996988707, Int.negSucc 2241806550759, Int.negSucc 3385431359266, Int.ofNat 5612541546322, Int.negSucc 4321230441228, Int.ofNat 1042040015909, Int.ofNat 1984445193869, Int.negSucc 2967552735572,
    Int.ofNat 2072533416249, Int.negSucc 350749601150, Int.negSucc 1250560789094, Int.ofNat 1815132570092, Int.negSucc 1022843764622, Int.negSucc 298231451678, Int.ofNat 1117693159356, Int.negSucc 1076147081657,
    Int.ofNat 223360534776, Int.ofNat 831381703344, Int.negSucc 981886106998, Int.ofNat 138378377196, Int.ofNat 632710994158, Int.negSucc 619820239700, Int.ofNat 90831759493, Int.ofNat 380868759249,
    Int.negSucc 404556630627, Int.ofNat 64959391040, Int.ofNat 207436396160, Int.negSucc 140159020685, Int.ofNat 94727741399, Int.negSucc 18031106901, Int.negSucc 69029978555, Int.ofNat 14528358155,
    Int.negSucc 40385457917, Int.ofNat 4781014683, Int.negSucc 8267651269, Int.ofNat 612796139, Int.negSucc 859910427, Int.ofNat 40062676, Int.negSucc 49398701, Int.ofNat 1390640
],
  [
    Int.ofNat 307880304641658, Int.negSucc 611466481917792, Int.ofNat 591300798572357, Int.negSucc 536123471129939, Int.ofNat 426478894875683, Int.negSucc 254702781555160, Int.ofNat 36821905465158, Int.ofNat 186285489954865,
    Int.negSucc 357605153887464, Int.ofNat 426002904071668, Int.negSucc 369441456308978, Int.ofNat 211407736953510, Int.negSucc 15804326684357, Int.negSucc 138307821029620, Int.ofNat 193954159558514, Int.negSucc 143840815216738,
    Int.ofNat 32044782155798, Int.ofNat 72436922650161, Int.negSucc 115912601643253, Int.ofNat 87107583378491, Int.negSucc 17737997840823, Int.negSucc 44481147668737, Int.ofNat 66930633963590, Int.negSucc 48921353767719,
    Int.ofNat 14012686326435, Int.ofNat 11856791750039, Int.negSucc 17484717709497, Int.ofNat 9860132020999, Int.negSucc 2308311145920, Int.ofNat 2620944697425, Int.negSucc 8271205401459, Int.ofNat 11149325492757,
    Int.negSucc 6643613661129, Int.negSucc 3455123983537, Int.ofNat 12269168878374, Int.negSucc 13969431053767, Int.ofNat 8126930259627, Int.ofNat 1384771015984, Int.negSucc 8549585699920, Int.ofNat 9835024615249,
    Int.negSucc 5833479739325, Int.negSucc 406765191261, Int.ofNat 4898992596949, Int.negSucc 5573066507538, Int.ofNat 3204424410273, Int.ofNat 271619482556, Int.negSucc 2733408048573, Int.ofNat 2938056361789,
    Int.negSucc 1488613228235, Int.negSucc 342464721729, Int.ofNat 1686224793674, Int.negSucc 1706410601770, Int.ofNat 502493106177, Int.ofNat 707371428875, Int.negSucc 1160363086602, Int.ofNat 813065699003,
    Int.ofNat 109785463697, Int.negSucc 897583899949, Int.ofNat 836795319544, Int.ofNat 21779728210, Int.negSucc 760414370244, Int.ofNat 603179132526, Int.ofNat 128160264114, Int.negSucc 492488405010,
    Int.ofNat 272919181307, Int.ofNat 38885448794, Int.negSucc 143281024334, Int.ofNat 198659708802, Int.negSucc 60378464389, Int.negSucc 42764168295, Int.ofNat 14026148418, Int.negSucc 59024712698,
    Int.ofNat 8382414351, Int.negSucc 16046297605, Int.ofNat 1379709933, Int.negSucc 2036020246, Int.ofNat 108404075, Int.negSucc 137895083, Int.ofNat 4397659, Int.negSucc 5052695
],
  [
    Int.ofNat 31156834856502, Int.negSucc 71943946902158, Int.ofNat 100287038880353, Int.negSucc 145709397503803, Int.ofNat 202021969853032, Int.negSucc 257460392353364, Int.ofNat 294020749523352, Int.negSucc 292928212291397,
    Int.ofNat 241431168113853, Int.negSucc 142402018831785, Int.ofNat 17466922262410, Int.ofNat 96305526793425, Int.negSucc 161015816335970, Int.ofNat 154924361231419, Int.negSucc 85766466818824, Int.negSucc 10895235339356,
    Int.ofNat 88208694310098, Int.negSucc 111921950130496, Int.ofNat 78308512323305, Int.negSucc 13206154369504, Int.negSucc 44481147668737, Int.ofNat 67430637825176, Int.negSucc 52643854980208, Int.ofNat 19138542085198,
    Int.ofNat 9020735436763, Int.negSucc 18735209376987, Int.ofNat 12848310138077, Int.negSucc 3914387448347, Int.ofNat 1346441696017, Int.negSucc 5898218474686, Int.ofNat 10766074009982, Int.negSucc 9300105411007,
    Int.ofNat 1002635382848, Int.ofNat 9199662962720, Int.negSucc 14427852001511, Int.ofNat 11668168005310, Int.negSucc 3205843201574, Int.negSucc 5788377019671, Int.ofNat 10189334402091, Int.negSucc 8487601362931,
    Int.ofNat 2902102085452, Int.ofNat 2993545808398, Int.negSucc 5845574843208, Int.ofNat 4824370296705, Int.negSucc 1664554991184, Int.negSucc 1596996632466, Int.ofNat 3143765576145, Int.negSucc 2437852812024,
    Int.ofNat 705649631449, Int.ofNat 945102652689, Int.negSucc 1796139141110, Int.ofNat 1350924065191, Int.negSucc 94466060527, Int.negSucc 925724354614, Int.ofNat 1156839185329, Int.negSucc 614274881548,
    Int.negSucc 387585750563, Int.ofNat 1086472880834, Int.negSucc 664864166253, Int.negSucc 403048636291, Int.ofNat 826510795597, Int.negSucc 328484294009, Int.negSucc 262609381647, Int.ofNat 426823971057,
    Int.negSucc 238502301313, Int.negSucc 63102210695, Int.ofNat 255852838587, Int.negSucc 115411987865, Int.ofNat 23720718723, Int.ofNat 3535447535, Int.negSucc 73675848385, Int.ofNat 12938573911,
    Int.negSucc 28447009280, Int.ofNat 2862465527, Int.negSucc 4481089821, Int.ofNat 273781243, Int.negSucc 360403805, Int.ofNat 13048022, Int.negSucc 15336550, Int.ofNat 299460
],
  [
    Int.negSucc 93269055117516, Int.ofNat 185974270596540, Int.negSucc 183236432744917, Int.ofNat 176021045678810, Int.negSucc 160213828084508, Int.ofNat 131692093060182, Int.negSucc 87315464317957, Int.ofNat 28516745726369,
    Int.ofNat 37526103944014, Int.negSucc 96580336248364, Int.ofNat 131844389503965, Int.negSucc 129332036734308, Int.ofNat 86778633582131, Int.negSucc 16751179501923, Int.negSucc 54775235297649, Int.ofNat 99724410363753,
    Int.negSucc 100552781007573, Int.ofNat 60207286078241, Int.negSucc 744173255429, Int.negSucc 48607303981133, Int.ofNat 66930633963590, Int.negSucc 52643854980208, Int.ofNat 20833633484521, Int.ofNat 7381098352125,
    Int.negSucc 19126846202977, Int.ofNat 15071954499143, Int.negSucc 5514053844057, Int.ofNat 914234343841, Int.negSucc 3796184415675, Int.ofNat 9442057752366, Int.negSucc 10652526256884, Int.ofNat 4535383196956,
    Int.ofNat 5496859334130, Int.negSucc 13274525046312, Int.ofNat 13793833757621, Int.negSucc 7236225773805, Int.negSucc 2056054338278, Int.ofNat 8987439385633, Int.negSucc 10041262310669, Int.ofNat 5911130290904,
    Int.ofNat 194122525622, Int.negSucc 4887282642526, Int.ofNat 5814404841102, Int.negSucc 3531173091434, Int.ofNat 139681103168, Int.ofNat 2515502413977, Int.negSucc 3117277174023, Int.ofNat 1848685407776,
    Int.negSucc 8570212422, Int.negSucc 1414659909969, Int.ofNat 1856669786925, Int.negSucc 1005721686236, Int.negSucc 416922601821, Int.ofNat 1203171620630, Int.negSucc 1039243847077, Int.ofNat 223376178025,
    Int.ofNat 747565874591, Int.negSucc 999739105729, Int.ofNat 297485804722, Int.ofNat 552608104462, Int.negSucc 734316850446, Int.ofNat 228236120688, Int.ofNat 383990482927, Int.negSucc 484452711566,
    Int.ofNat 112162152920, Int.ofNat 198600186301, Int.negSucc 159925044343, Int.ofNat 125901880188, Int.negSucc 23644697574, Int.negSucc 72406601763, Int.ofNat 16847086331, Int.negSucc 45647168738,
    Int.ofNat 5443549406, Int.negSucc 9151992007, Int.ofNat 645083312, Int.negSucc 882228162, Int.ofNat 36359370, Int.negSucc 43785831, Int.ofNat 965354, Int.negSucc 1062002
],
  [
    Int.ofNat 1068163362993, Int.ofNat 692957880378, Int.negSucc 9198435214677, Int.ofNat 23123036672525, Int.negSucc 41787269549421, Int.ofNat 63292408219460, Int.negSucc 84288857367294, Int.ofNat 99431002246229,
    Int.negSucc 102585807316664, Int.ofNat 88153790314760, Int.negSucc 54586818806665, Int.ofNat 6174014949757, Int.ofNat 45382421923402, Int.negSucc 84628339949748, Int.ofNat 97266602970095, Int.negSucc 78035635713911,
    Int.ofNat 33872648417518, Int.ofNat 17242130489925, Int.negSucc 54687097749264, Int.ofNat 65154148726202, Int.negSucc 48921353767719, Int.ofNat 19138542085198, Int.ofNat 7381098352125, Int.negSucc 19084525441973,
    Int.ofNat 16070686904863, Int.negSucc 6755952101138, Int.ofNat 868700775898, Int.negSucc 2514641988183, Int.ofNat 8046874374144, Int.negSucc 11099581250776, Int.ofNat 7167846002682, Int.ofNat 2160748879389,
    Int.negSucc 11241676534398, Int.ofNat 14730979245048, Int.negSucc 10520717178124, Int.ofNat 1705381202173, Int.ofNat 6708618840304, Int.negSucc 10536338516768, Int.ofNat 8408313347249, Int.negSucc 2713794532202,
    Int.negSucc 3037025027935, Int.ofNat 6009307050851, Int.negSucc 5135231745016, Int.ofNat 1921023267995, Int.ofNat 1358782761520, Int.negSucc 3189287345760, Int.ofNat 2824853094918, Int.negSucc 982713383189,
    Int.negSucc 790050305850, Int.ofNat 1782557346274, Int.negSucc 1616206322667, Int.ofNat 370158721026, Int.ofNat 840065723146, Int.negSucc 1184046380947, Int.ofNat 757663264268, Int.ofNat 100449007118,
    Int.negSucc 868095326324, Int.ofNat 912757766148, Int.negSucc 76042810663, Int.negSucc 787788609405, Int.ofNat 707574401546, Int.ofNat 74839662289, Int.negSucc 515498967286, Int.ofNat 331899792324,
    Int.negSucc 3702867671, Int.negSucc 155193262076, Int.ofNat 231620069882, Int.negSucc 70663217284, Int.negSucc 40437907789, Int.ofNat 16445871388, Int.negSucc 65265740863, Int.ofNat 9405083596,
    Int.negSucc 17295705279, Int.ofNat 1416352458, Int.negSucc 2022511380, Int.ofNat 95222220, Int.negSucc 117696815, Int.ofNat 2935446, Int.negSucc 3286239, Int.ofNat 33293
]
]

private def bx_LHB_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 37315212869455, Int.negSucc 74725254038745, Int.ofNat 74709473364773, Int.negSucc 73826684220889, Int.ofNat 70760058310370, Int.negSucc 63815210902035, Int.ofNat 51215812784657, Int.negSucc 31601804107273,
    Int.ofNat 5104119641041, Int.ofNat 26083745499409, Int.negSucc 56709093835542, Int.ofNat 79694557519470, Int.negSucc 87259213308588, Int.ofNat 75043910042227, Int.negSucc 43944364053059, Int.ofNat 2520346716469,
    Int.ofNat 36409007910441, Int.negSucc 59608841088583, Int.ofNat 60476738935370, Int.negSucc 41627719161368, Int.ofNat 14012686326435, Int.ofNat 9020735436763, Int.negSucc 19126846202977, Int.ofNat 16070686904863,
    Int.negSucc 7311963418009, Int.ofNat 1086127260495, Int.negSucc 1762125667213, Int.ofNat 7028974816420, Int.negSucc 10848098809947, Int.ofNat 8744897319827, Int.negSucc 486273157090, Int.negSucc 9123294814426,
    Int.ofNat 14531712409446, Int.negSucc 12772038222242, Int.ofNat 4982399787441, Int.ofNat 4085909324019, Int.negSucc 9877153047602, Int.ofNat 10044006241301, Int.negSucc 5306564635800, Int.negSucc 838684648306,
    Int.ofNat 5209905935878, Int.negSucc 6064325435036, Int.ofNat 3575582769538, Int.negSucc 57630448402, Int.negSucc 2531617626749, Int.ofNat 3264827251047, Int.negSucc 2013990192738, Int.ofNat 79690126548,
    Int.ofNat 1316455345445, Int.negSucc 1802447428067, Int.ofNat 1206966419311, Int.ofNat 102008844228, Int.negSucc 1104359473848, Int.ofNat 1167412063003, Int.negSucc 492143959567, Int.negSucc 456486505313,
    Int.ofNat 1081192686335, Int.negSucc 680138967831, Int.negSucc 376868792480, Int.ofNat 858086000747, Int.negSucc 403642679629, Int.negSucc 232922690510, Int.ofNat 479351498908, Int.negSucc 297606516468,
    Int.negSucc 62886913504, Int.ofNat 281868302666, Int.negSucc 130467604491, Int.ofNat 32508843076, Int.ofNat 5818670653, Int.negSucc 80682546120, Int.ofNat 14533684628, Int.negSucc 30107579746,
    Int.ofNat 2891593625, Int.negSucc 4339889819, Int.ofNat 234461752, Int.negSucc 298085029, Int.ofNat 8430478, Int.negSucc 9611244, Int.ofNat 109590, Int.negSucc 115322
],
  [
    Int.negSucc 1946094900745, Int.ofNat 2590100901096, Int.ofNat 1584402599594, Int.negSucc 8472283762703, Int.ofNat 18281570363702, Int.negSucc 30519970303960, Int.ofNat 44564769811753, Int.negSucc 58666231389025,
    Int.ofNat 70470841503385, Int.negSucc 76681445622795, Int.ofNat 74079130041479, Int.negSucc 60480791173252, Int.ofNat 36081126968915, Int.negSucc 4662464401081, Int.negSucc 27059505588346, Int.ofNat 50529759427691,
    Int.negSucc 59321133290059, Int.ofNat 51220103701588, Int.negSucc 30712268512978, Int.ofNat 6462713851759, Int.ofNat 11856791750039, Int.negSucc 18735209376987, Int.ofNat 15071954499143, Int.negSucc 6755952101138,
    Int.ofNat 1086127260495, Int.negSucc 1428107860373, Int.ofNat 6354406212137, Int.negSucc 10591062559503, Int.ofNat 9517665091350, Int.negSucc 2524277262204, Int.negSucc 7126707704720, Int.ofNat 13787576414773,
    Int.negSucc 13978234090261, Int.ofNat 7786024610862, Int.ofNat 1379010501589, Int.negSucc 8484026456142, Int.ofNat 10680683451826, Int.negSucc 7571632519924, Int.ofNat 1535034890654, Int.ofNat 3757879665753,
    Int.negSucc 6172409499972, Int.ofNat 5052630075432, Int.negSucc 1702834609797, Int.negSucc 1487646720630, Int.ofNat 3171032415765, Int.negSucc 2913219380954, Int.ofNat 1163042421267, Int.ofNat 717939657584,
    Int.negSucc 1731119083159, Int.ofNat 1728930117147, Int.negSucc 702067311965, Int.negSucc 717524052224, Int.ofNat 1331790285658, Int.negSucc 906816714103, Int.ofNat 35930567238, Int.ofNat 786995907149,
    Int.negSucc 963946381689, Int.ofNat 298837143489, Int.ofNat 560464072886, Int.negSucc 798679682144, Int.ofNat 271170925043, Int.ofNat 422247207943, Int.negSucc 540537867656, Int.ofNat 125332778071,
    Int.ofNat 213600189504, Int.negSucc 180146132594, Int.ofNat 140943902759, Int.negSucc 21844253053, Int.negSucc 80387809859, Int.ofNat 19477180597, Int.negSucc 47925752391, Int.ofNat 5469728891,
    Int.negSucc 8706475304, Int.ofNat 542774855, Int.negSucc 711655773, Int.ofNat 22892212, Int.negSucc 26599830, Int.ofNat 341923, Int.negSucc 364417, Int.ofNat 0
],
  [
    Int.negSucc 30885427619849, Int.ofNat 62189555988423, Int.negSucc 63570334932735, Int.ofNat 65316380480010, Int.negSucc 67037982572483, Int.ofNat 67600786338219, Int.negSucc 66060275069779, Int.ofNat 60919880505696,
    Int.negSucc 51193424839488, Int.ofNat 36106769216337, Int.negSucc 16207457711685, Int.negSucc 6664540372719, Int.ofNat 29028967466769, Int.negSucc 46380383337123, Int.ofNat 54613178498319, Int.negSucc 51249032786385,
    Int.ofNat 37487670838406, Int.negSucc 17536981122287, Int.negSucc 1686302522725, Int.ofNat 14384202237339, Int.negSucc 17484717709497, Int.ofNat 12848310138077, Int.negSucc 5514053844057, Int.ofNat 868700775898,
    Int.negSucc 1762125667213, Int.ofNat 6354406212137, Int.negSucc 10572659031761, Int.ofNat 9957918223099, Int.negSucc 3645611937359, Int.negSucc 5603699918164, Int.ofNat 13106938240391, Int.negSucc 14648719318894,
    Int.ofNat 9843000062641, Int.negSucc 1137762016295, Int.negSucc 6980873055944, Int.ofNat 10729961431331, Int.negSucc 9243546147451, Int.ofNat 3864513970239, Int.ofNat 2147061802145, Int.negSucc 5779354129477,
    Int.ofNat 6019124941927, Int.negSucc 3338974892246, Int.negSucc 317439132879, Int.ofNat 2776013171111, Int.negSucc 3341602092842, Int.ofNat 2149277254103, Int.negSucc 40534193532, Int.negSucc 1459757482188,
    Int.ofNat 1843012876467, Int.negSucc 1277421014192, Int.negSucc 16260665375, Int.ofNat 1098997862671, Int.negSucc 1195365561289, Int.ofNat 556157478843, Int.ofNat 292028550271, Int.negSucc 910976027553,
    Int.ofNat 863264666844, Int.negSucc 11537891263, Int.negSucc 849936389736, Int.ofNat 735504158441, Int.ofNat 105076857906, Int.negSucc 565590228502, Int.ofNat 359627938476, Int.ofNat 1654617325,
    Int.negSucc 182214612984, Int.ofNat 253923576995, Int.negSucc 70504771331, Int.negSucc 50077616855, Int.ofNat 21010374201, Int.negSucc 68920931096, Int.ofNat 9531023304, Int.negSucc 16297975138,
    Int.ofNat 1180845696, Int.negSucc 1601937925, Int.ofNat 58825724, Int.negSucc 69733048, Int.ofNat 1012619, Int.negSucc 1093252, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22468839664647, Int.negSucc 44196371117845, Int.ofNat 42233120990222, Int.negSucc 38525229973861, Int.ofNat 33130208442064, Int.negSucc 25435891289896, Int.ofNat 15614177870818, Int.negSucc 3446501962231,
    Int.negSucc 10171770187029, Int.ofNat 24389126079747, Int.negSucc 37126274890069, Int.ofNat 46441668339458, Int.negSucc 49969866120626, Int.ofNat 46505957662019, Int.negSucc 36101283136976, Int.ofNat 20845546150508,
    Int.negSucc 4539049335899, Int.negSucc 8693032027201, Int.ofNat 15396107450927, Int.negSucc 15156170088033, Int.ofNat 9860132020999, Int.negSucc 3914387448347, Int.ofNat 914234343841, Int.negSucc 2514641988183,
    Int.ofNat 7028974816420, Int.negSucc 10591062559503, Int.ofNat 9957918223099, Int.negSucc 3920572764894, Int.negSucc 4932408896965, Int.ofNat 12495250483365, Int.negSucc 14965724518686, Int.ofNat 11050079878595,
    Int.negSucc 3000581281899, Int.negSucc 5469148149235, Int.ofNat 10454328432127, Int.negSucc 10164869324118, Int.ofNat 5722304729926, Int.ofNat 432578471684, Int.negSucc 5063401177573, Int.ofNat 6339255092275,
    Int.negSucc 4586162995772, Int.ofNat 1034321149944, Int.ofNat 2082634191328, Int.negSucc 3316210370840, Int.ofNat 2800688464806, Int.negSucc 1005935705797, Int.negSucc 876846777506, Int.ofNat 1759901866521,
    Int.negSucc 1632353496327, Int.ofNat 742376809230, Int.ofNat 533670504004, Int.negSucc 1318636352102, Int.ofNat 1060370093744, Int.negSucc 177151678243, Int.negSucc 670467046952, Int.ofNat 1057034798620,
    Int.negSucc 546350104125, Int.negSucc 482622987582, Int.ofNat 895344991719, Int.negSucc 377826386572, Int.negSucc 292636642632, Int.ofNat 530744389825, Int.negSucc 302660996825, Int.negSucc 98284782848,
    Int.ofNat 316084454370, Int.negSucc 135462195933, Int.ofNat 21185856696, Int.ofNat 13669087004, Int.negSucc 87592606480, Int.ofNat 15151628085, Int.negSucc 28380083035, Int.ofNat 2411917373,
    Int.negSucc 3399572977, Int.ofNat 143151303, Int.negSucc 173313518, Int.ofNat 2850336, Int.negSucc 3117795, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5022811003449, Int.negSucc 10833519166540, Int.ofNat 12990070511054, Int.negSucc 16609832453414, Int.ofNat 21315053544274, Int.negSucc 26985778746506, Int.ofNat 32891976904712, Int.negSucc 38540204860291,
    Int.ofNat 42751819802190, Int.negSucc 44756744892780, Int.ofNat 43334406389534, Int.negSucc 38189718847724, Int.ofNat 29173618442532, Int.negSucc 17576403294157, Int.ofNat 5125242011833, Int.ofNat 5562988055551,
    Int.negSucc 12358679836480, Int.ofNat 14124738480319, Int.negSucc 11381009613974, Int.ofNat 6517289784284, Int.negSucc 2308311145920, Int.ofNat 1346441696017, Int.negSucc 3796184415675, Int.ofNat 8046874374144,
    Int.negSucc 10848098809947, Int.ofNat 9517665091350, Int.negSucc 3645611937359, Int.negSucc 4932408896965, Int.ofNat 12183931909176, Int.negSucc 14945062738387, Int.ofNat 11806284696099, Int.negSucc 4227465532015,
    Int.negSucc 4095098585841, Int.ofNat 9870800476999, Int.negSucc 10709828106587, Int.ofNat 7079543146776, Int.negSucc 1295460300598, Int.negSucc 4006136286584, Int.ofNat 6343910979933, Int.negSucc 5448958465154,
    Int.ofNat 2438294530854, Int.ofNat 1052672035844, Int.negSucc 3114209396241, Int.ofNat 3226884459109, Int.negSucc 1923933548384, Int.negSucc 57243891284, Int.ofNat 1582892207611, Int.negSucc 1893771980235,
    Int.ofNat 1270655031742, Int.negSucc 83897585438, Int.negSucc 1129207772495, Int.ofNat 1377838821945, Int.negSucc 602671596016, Int.negSucc 325589743775, Int.ofNat 909121788703, Int.negSucc 850045891984,
    Int.ofNat 120929662782, Int.ofNat 671370312032, Int.negSucc 801151765128, Int.ofNat 191851546110, Int.ofNat 513933707286, Int.negSucc 570027237735, Int.ofNat 85695879408, Int.ofNat 266831239266,
    Int.negSucc 197898834129, Int.ofNat 131427236423, Int.negSucc 9496519220, Int.negSucc 93913713957, Int.ofNat 21599030219, Int.negSucc 45750813226, Int.ofNat 4617134887, Int.negSucc 6798344552,
    Int.ofNat 330058420, Int.negSucc 408663879, Int.ofNat 7634830, Int.negSucc 8462587, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19035372661445, Int.ofNat 38248186998531, Int.negSucc 38635265026008, Int.ofNat 39174611669528, Int.negSucc 39501415609580, Int.ofNat 39394879528556, Int.negSucc 38306477326843, Int.ofNat 35992869627680,
    Int.negSucc 31929660300742, Int.ofNat 26201617684815, Int.negSucc 18738601963913, Int.ofNat 10396026292543, Int.negSucc 1872129828969, Int.negSucc 5290545419484, Int.ofNat 10177499562441, Int.negSucc 11791107966343,
    Int.ofNat 10444013907444, Int.negSucc 7082751660721, Int.ofNat 3562298368204, Int.negSucc 1785877608797, Int.ofNat 2620944697425, Int.negSucc 5898218474686, Int.ofNat 9442057752366, Int.negSucc 11099581250776,
    Int.ofNat 8744897319827, Int.negSucc 2524277262204, Int.negSucc 5603699918164, Int.ofNat 12495250483365, Int.negSucc 14945062738387, Int.ofNat 12130625587980, Int.negSucc 4962633792739, Int.negSucc 3312459859931,
    Int.ofNat 9335401475988, Int.negSucc 11081645924413, Int.ofNat 8155645924885, Int.negSucc 2633375079328, Int.negSucc 2899890384909, Int.ofNat 6213724305600, Int.negSucc 6126533309150, Int.ofNat 3535222769859,
    Int.negSucc 35021645073, Int.negSucc 2757632751487, Int.ofNat 3532109140171, Int.negSucc 2541147028049, Int.ofNat 710788605465, Int.ofNat 1176089209044, Int.negSucc 1994733440346, Int.ofNat 1573888229832,
    Int.negSucc 576593432696, Int.negSucc 628973364619, Int.ofNat 1352242892139, Int.negSucc 1029557666977, Int.ofNat 143139327586, Int.ofNat 621531619344, Int.negSucc 942407271949, Int.ofNat 655773352697,
    Int.ofNat 214357997882, Int.negSucc 935575267959, Int.ofNat 663853173688, Int.ofNat 246281973216, Int.negSucc 648180075094, Int.ofNat 334176206537, Int.ofNat 75275089562, Int.negSucc 224326877753,
    Int.ofNat 256845203126, Int.negSucc 54304275665, Int.negSucc 74413334373, Int.ofNat 26664241994, Int.negSucc 67760823827, Int.ofNat 8260424182, Int.negSucc 12799095566, Int.ofNat 721239330,
    Int.negSucc 914697160, Int.ofNat 19481981, Int.negSucc 21886003, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13749538889540, Int.negSucc 27204590556942, Int.ofNat 26423228240512, Int.negSucc 24982621427947, Int.ofNat 22911995522225, Int.negSucc 20055136706631, Int.ofNat 16448929050479, Int.negSucc 12121962895012,
    Int.ofNat 7258531509304, Int.negSucc 2252223585220, Int.negSucc 2501808648052, Int.ofNat 6276434962580, Int.negSucc 8735596528202, Int.ofNat 9303539194375, Int.negSucc 8340208978089, Int.ofNat 6078249122556,
    Int.negSucc 3824784032539, Int.ofNat 2385341383969, Int.negSucc 2847156974763, Int.ofNat 5080486813095, Int.negSucc 8271205401459, Int.ofNat 10766074009982, Int.negSucc 10652526256884, Int.ofNat 7167846002682,
    Int.negSucc 486273157090, Int.negSucc 7126707704720, Int.ofNat 13106938240391, Int.negSucc 14965724518686, Int.ofNat 11806284696099, Int.negSucc 4962633792739, Int.negSucc 3122031236882, Int.ofNat 9148115848407,
    Int.negSucc 11135923456778, Int.ofNat 8834045598757, Int.negSucc 3503950032837, Int.negSucc 2080758367053, Int.ofNat 5831369759482, Int.negSucc 6535126686665, Int.ofNat 4299791386868, Int.negSucc 919372868788,
    Int.negSucc 2124025722121, Int.ofNat 3575764542481, Int.negSucc 2964731158630, Int.ofNat 1324133400819, Int.ofNat 526063062427, Int.negSucc 1800802543029, Int.ofNat 1833678546804, Int.negSucc 1018749422323,
    Int.negSucc 60240514906, Int.ofNat 1057658606811, Int.negSucc 1361546667862, Int.ofNat 690309344062, Int.ofNat 318128198278, Int.negSucc 919568071823, Int.ofNat 927510867725, Int.negSucc 240115113345,
    Int.negSucc 703161587200, Int.ofNat 900060840074, Int.negSucc 210223144539, Int.negSucc 453046152443, Int.ofNat 556415920057, Int.negSucc 226089536505, Int.negSucc 175539434211, Int.ofNat 350411132811,
    Int.negSucc 120857342558, Int.negSucc 16365034153, Int.ofNat 26080556720, Int.negSucc 91034269093, Int.ofNat 13750343211, Int.negSucc 22650956421, Int.ofNat 1493758305, Int.negSucc 1944153654,
    Int.ofNat 47406155, Int.negSucc 53985474, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3141106415547, Int.ofNat 5972700841475, Int.negSucc 5305728091087, Int.ofNat 4062284486654, Int.negSucc 2545280199707, Int.ofNat 616480698081, Int.ofNat 1359391731251, Int.negSucc 3394548405925,
    Int.ofNat 5081862110979, Int.negSucc 6332849506376, Int.ofNat 6847373679490, Int.negSucc 6605213380591, Int.ofNat 5695630750516, Int.negSucc 4378112611530, Int.ofNat 3266163694259, Int.negSucc 2760258075243,
    Int.ofNat 3519811897593, Int.negSucc 5357527441117, Int.ofNat 8054207416747, Int.negSucc 10350164598317, Int.ofNat 11149325492757, Int.negSucc 9300105411007, Int.ofNat 4535383196956, Int.ofNat 2160748879389,
    Int.negSucc 9123294814426, Int.ofNat 13787576414773, Int.negSucc 14648719318894, Int.ofNat 11050079878595, Int.negSucc 4227465532015, Int.negSucc 3312459859931, Int.ofNat 9148115848407, Int.negSucc 11067839427573,
    Int.ofNat 9040960616941, Int.negSucc 4143488266285, Int.negSucc 1475063456712, Int.ofNat 5368327599803, Int.negSucc 6611863984586, Int.ofNat 4971904003480, Int.negSucc 1693043452932, Int.negSucc 1406175006286,
    Int.ofNat 3336331413379, Int.negSucc 3372783070883, Int.ofNat 1923801181841, Int.negSucc 105709199404, Int.negSucc 1419849538067, Int.ofNat 2047832865295, Int.negSucc 1484698796407, Int.ofNat 365003722358,
    Int.ofNat 721161585512, Int.negSucc 1425691417449, Int.ofNat 1131833334490, Int.negSucc 41513628070, Int.negSucc 785636104655, Int.ofNat 966465205824, Int.negSucc 564933406128, Int.negSucc 233684349989,
    Int.ofNat 825166544356, Int.negSucc 676133982349, Int.negSucc 36029753475, Int.ofNat 636098446741, Int.negSucc 534701767125, Int.negSucc 25801836545, Int.ofNat 354227026328, Int.negSucc 198287786490,
    Int.ofNat 84918874861, Int.ofNat 13513216309, Int.negSucc 108353895710, Int.ofNat 21143250870, Int.negSucc 37591715295, Int.ofNat 2931474223, Int.negSucc 3924751523, Int.ofNat 110104619,
    Int.negSucc 127127085, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 1464022141330, Int.ofNat 3066436383270, Int.negSucc 3188225259203, Int.ofNat 3542006782978, Int.negSucc 3792983839222, Int.ofNat 4153829265316, Int.negSucc 4274721320223, Int.ofNat 4363263072354,
    Int.negSucc 4127385254940, Int.ofNat 3828982928539, Int.negSucc 3346136658121, Int.ofNat 3030613980926, Int.negSucc 2982252874794, Int.ofNat 3510194675609, Int.negSucc 4757816790595, Int.ofNat 6602455409446,
    Int.negSucc 8856993428920, Int.ofNat 10653944977720, Int.negSucc 11445587634386, Int.ofNat 10130416305533, Int.negSucc 6643613661129, Int.ofNat 1002635382848, Int.ofNat 5496859334130, Int.negSucc 11241676534398,
    Int.ofNat 14531712409446, Int.negSucc 13978234090261, Int.ofNat 9843000062641, Int.negSucc 3000581281899, Int.negSucc 4095098585841, Int.ofNat 9335401475988, Int.negSucc 11135923456778, Int.ofNat 9040960616941,
    Int.negSucc 4427958269281, Int.negSucc 1044643682553, Int.ofNat 5168587962714, Int.negSucc 6630495977455, Int.ofNat 5490004995982, Int.negSucc 2413952727712, Int.negSucc 903378331626, Int.ofNat 3078335358279,
    Int.negSucc 3648146972184, Int.ofNat 2507753879611, Int.negSucc 553319491585, Int.negSucc 1086405490278, Int.ofNat 2043331335284, Int.negSucc 1845476476552, Int.ofNat 699598037433, Int.ofNat 436179765751,
    Int.negSucc 1216731126032, Int.ofNat 1317471345960, Int.negSucc 503356438447, Int.negSucc 475211295417, Int.ofNat 919038656946, Int.negSucc 790477814194, Int.ofNat 238536122721, Int.ofNat 543395767837,
    Int.negSucc 948089062256, Int.ofNat 431690923708, Int.ofNat 491142464111, Int.negSucc 715060261310, Int.ofNat 214434107026, Int.ofNat 225661161806, Int.negSucc 261782409183, Int.ofNat 217894423359,
    Int.negSucc 18266231827, Int.negSucc 108541278579, Int.ofNat 29664360832, Int.negSucc 58293558752, Int.ofNat 5447915622, Int.negSucc 7525219074, Int.ofNat 244294623, Int.negSucc 286035941,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1143384585846, Int.negSucc 2353090407900, Int.ofNat 2303398304236, Int.negSucc 2388473700211, Int.ofNat 2349299659002, Int.negSucc 2466639180324, Int.ofNat 2476372035451, Int.negSucc 2721012107489,
    Int.ofNat 2944741535718, Int.negSucc 3555076717684, Int.ofNat 4292593047129, Int.negSucc 5546642374551, Int.ofNat 6974512603004, Int.negSucc 8748731481194, Int.ofNat 10334188228744, Int.negSucc 11505168237003,
    Int.ofNat 11622791034140, Int.negSucc 10230175357288, Int.ofNat 7123489777302, Int.negSucc 2262629485463, Int.negSucc 3455123983537, Int.ofNat 9199662962720, Int.negSucc 13274525046312, Int.ofNat 14730979245048,
    Int.negSucc 12772038222242, Int.ofNat 7786024610862, Int.negSucc 1137762016295, Int.negSucc 5469148149235, Int.ofNat 9870800476999, Int.negSucc 11081645924413, Int.ofNat 8834045598757, Int.negSucc 4143488266285,
    Int.negSucc 1044643682553, Int.ofNat 5162253534437, Int.negSucc 6732336204855, Int.ofNat 5662194601649, Int.negSucc 2863825540369, Int.negSucc 557508604180, Int.ofNat 2932041251060, Int.negSucc 3658292865206,
    Int.ofNat 2879866230444, Int.negSucc 957307964075, Int.negSucc 814605957121, Int.ofNat 1826682113615, Int.negSucc 1971901164448, Int.ofNat 1092289186823, Int.ofNat 102540328673, Int.negSucc 939731027235,
    Int.ofNat 1308689305652, Int.negSucc 959814070455, Int.negSucc 15483555991, Int.ofNat 850969569039, Int.negSucc 979646270056, Int.ofNat 555595751197, Int.ofNat 225510198038, Int.negSucc 924084457613,
    Int.ofNat 761335204855, Int.ofNat 131855646489, Int.negSucc 668720062451, Int.ofNat 486019337813, Int.negSucc 32983674796, Int.negSucc 275620336852, Int.ofNat 350218387130, Int.negSucc 74597029737,
    Int.negSucc 78298976108, Int.ofNat 37109815772, Int.negSucc 83991364884, Int.ofNat 9577187486, Int.negSucc 13700731917, Int.ofNat 518200716, Int.negSucc 615410662, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1782204242113, Int.ofNat 3615197757207, Int.negSucc 3772049582335, Int.ofNat 4046921685401, Int.negSucc 4437849050150, Int.ofNat 4992506949883, Int.negSucc 5673772419629, Int.ofNat 6571290716469,
    Int.negSucc 7567901771997, Int.ofNat 8771105137047, Int.negSucc 9918303325782, Int.ofNat 11076372648551, Int.negSucc 11787997918062, Int.ofNat 12038602033256, Int.negSucc 11255132000717, Int.ofNat 9437381581318,
    Int.negSucc 6227320614507, Int.ofNat 1920007243859, Int.ofNat 3161579797291, Int.negSucc 8242965489611, Int.ofNat 12269168878374, Int.negSucc 14427852001511, Int.ofNat 13793833757621, Int.negSucc 10520717178124,
    Int.ofNat 4982399787441, Int.ofNat 1379010501589, Int.negSucc 6980873055944, Int.ofNat 10454328432127, Int.negSucc 10709828106587, Int.ofNat 8155645924885, Int.negSucc 3503950032837, Int.negSucc 1475063456712,
    Int.ofNat 5168587962714, Int.negSucc 6732336204855, Int.ofNat 5653824880890, Int.negSucc 2983043065226, Int.negSucc 211389609361, Int.ofNat 2755333870049, Int.negSucc 3596164663569, Int.ofNat 3034187263912,
    Int.negSucc 1419834428751, Int.negSucc 465845685991, Int.ofNat 1634101283742, Int.negSucc 1974562277296, Int.ofNat 1492536640190, Int.negSucc 324219381596, Int.negSucc 758155594391, Int.ofNat 1283050324055,
    Int.negSucc 1230538218246, Int.ofNat 425681459547, Int.ofNat 691760763619, Int.negSucc 1099081286871, Int.ofNat 731589887931, Int.negSucc 40097371795, Int.negSucc 665712893774, Int.ofNat 864890771927,
    Int.negSucc 325838643767, Int.negSucc 396235809994, Int.ofNat 692649391934, Int.negSucc 359478891943, Int.negSucc 204467714040, Int.ofNat 432967195308, Int.negSucc 154786132816, Int.negSucc 6567052622,
    Int.ofNat 39332610389, Int.negSucc 111431260574, Int.ofNat 15898046689, Int.negSucc 23672799231, Int.ofNat 1051642630, Int.negSucc 1267021952, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4689420679459, Int.negSucc 9412887743597, Int.ofNat 9642705083526, Int.negSucc 9934201002110, Int.ofNat 10386774407102, Int.negSucc 10870918092785, Int.ofNat 11422813379440, Int.negSucc 11921068961843,
    Int.ofNat 12293952823173, Int.negSucc 12434371476428, Int.ofNat 12130502586242, Int.negSucc 11325698387052, Int.ofNat 9700829193003, Int.negSucc 7355082158908, Int.ofNat 4016938559751, Int.negSucc 108795761595,
    Int.negSucc 4351629432959, Int.ofNat 8547625466311, Int.negSucc 12073236497030, Int.ofNat 14035161501737, Int.negSucc 13969431053767, Int.ofNat 11668168005310, Int.negSucc 7236225773805, Int.ofNat 1705381202173,
    Int.ofNat 4085909324019, Int.negSucc 8484026456142, Int.ofNat 10729961431331, Int.negSucc 10164869324118, Int.ofNat 7079543146776, Int.negSucc 2633375079328, Int.negSucc 2080758367053, Int.ofNat 5368327599803,
    Int.negSucc 6630495977455, Int.ofNat 5662194601649, Int.negSucc 2983043065226, Int.negSucc 35442331738, Int.ofNat 2555752676279, Int.negSucc 3667842437776, Int.ofNat 3181541656095, Int.negSucc 1760979327159,
    Int.negSucc 95161776973, Int.ofNat 1575224090187, Int.negSucc 2035947959607, Int.ofNat 1714747279179, Int.negSucc 696636199589, Int.negSucc 608233834860, Int.ofNat 1290522285024, Int.negSucc 1281454627470,
    Int.ofNat 701386359958, Int.ofNat 374026039410, Int.negSucc 1052322223556, Int.ofNat 877522318580, Int.negSucc 287233710199, Int.negSucc 340787165368, Int.ofNat 795317547790, Int.negSucc 713980375790,
    Int.negSucc 4348791312, Int.ofNat 739374825679, Int.negSucc 647172903593, Int.negSucc 30963401222, Int.ofNat 416069107979, Int.negSucc 247928963711, Int.ofNat 109183476974, Int.ofNat 30165466595,
    Int.negSucc 134008086582, Int.ofNat 24851736299, Int.negSucc 38782460556, Int.ofNat 2043191397, Int.negSucc 2497843278, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6471222761858, Int.ofNat 12850428118455, Int.negSucc 12895031606303, Int.ofNat 12727730460449, Int.negSucc 12634123593558, Int.ofNat 12244779756246, Int.negSucc 11799652489135, Int.ofNat 10926987935138,
    Int.negSucc 9813600273306, Int.ofNat 8135465326757, Int.negSucc 6037947512967, Int.ofNat 3345593670064, Int.negSucc 207033919306, Int.negSucc 3264180440884, Int.ofNat 6860583992564, Int.negSucc 10089277068340,
    Int.ofNat 12708600821537, Int.negSucc 13977419064522, Int.ofNat 13831788755064, Int.negSucc 11735955462548, Int.ofNat 8126930259627, Int.negSucc 3205843201574, Int.negSucc 2056054338278, Int.ofNat 6708618840304,
    Int.negSucc 9877153047602, Int.ofNat 10680683451826, Int.negSucc 9243546147451, Int.ofNat 5722304729926, Int.negSucc 1295460300598, Int.negSucc 2899890384909, Int.ofNat 5831369759482, Int.negSucc 6611863984586,
    Int.ofNat 5490004995982, Int.negSucc 2863825540369, Int.negSucc 211389609361, Int.ofNat 2555752676279, Int.negSucc 3742889712454, Int.ofNat 3347296418523, Int.negSucc 1839843377474, Int.ofNat 93555977825,
    Int.ofNat 1499343561427, Int.negSucc 2122614378483, Int.ofNat 1750370607901, Int.negSucc 884424798212, Int.negSucc 355289245977, Int.ofNat 1221348328659, Int.negSucc 1270388806160, Int.ofNat 844332081985,
    Int.negSucc 23416898645, Int.negSucc 826967528677, Int.ofNat 1044208159038, Int.negSucc 574020542410, Int.negSucc 88426110880, Int.ofNat 674794968385, Int.negSucc 907597382011, Int.ofNat 356012192498,
    Int.ofNat 582508357151, Int.negSucc 790952370168, Int.ofNat 227790117079, Int.ofNat 271257894583, Int.negSucc 331030958825, Int.ofNat 256885275879, Int.ofNat 2202658486, Int.negSucc 141673476821,
    Int.ofNat 36426664133, Int.negSucc 60155923482, Int.ofNat 3802606211, Int.negSucc 4718148414, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3937139179913, Int.negSucc 7705986716684, Int.ofNat 7434147239404, Int.negSucc 6803304849170, Int.ofNat 6040218069279, Int.negSucc 4862726140942, Int.ofNat 3516062452794, Int.negSucc 1707086137577,
    Int.negSucc 267898914540, Int.ofNat 2668239564928, Int.negSucc 5113035377854, Int.ofNat 7757291555835, Int.negSucc 10128493139843, Int.ofNat 12216782827813, Int.negSucc 13533309910848, Int.ofNat 13926444627939,
    Int.negSucc 13099948924369, Int.ofNat 10926141090250, Int.negSucc 7590309293083, Int.ofNat 3225955931435, Int.ofNat 1384771015984, Int.negSucc 5788377019671, Int.ofNat 8987439385633, Int.negSucc 10536338516768,
    Int.ofNat 10044006241301, Int.negSucc 7571632519924, Int.ofNat 3864513970239, Int.ofNat 432578471684, Int.negSucc 4006136286584, Int.ofNat 6213724305600, Int.negSucc 6535126686665, Int.ofNat 4971904003480,
    Int.negSucc 2413952727712, Int.negSucc 557508604180, Int.ofNat 2755333870049, Int.negSucc 3667842437776, Int.ofNat 3347296418523, Int.negSucc 1816229787526, Int.ofNat 99050712275, Int.ofNat 1321347077980,
    Int.negSucc 2089715097651, Int.ofNat 1795638082213, Int.negSucc 974642605089, Int.negSucc 48130738021, Int.ofNat 1026269086032, Int.negSucc 1340313483006, Int.ofNat 995466091975, Int.negSucc 326327208948,
    Int.negSucc 552088348038, Int.ofNat 1158403632810, Int.negSucc 870200393444, Int.ofNat 78015775108, Int.ofNat 577330874198, Int.negSucc 897205387268, Int.ofNat 582795697198, Int.ofNat 261361562570,
    Int.negSucc 741683153026, Int.ofNat 515342253002, Int.ofNat 12130019355, Int.negSucc 371938972961, Int.ofNat 407445536757, Int.negSucc 51266501036, Int.negSucc 122237734270, Int.ofNat 49722041250,
    Int.negSucc 88154462830, Int.ofNat 6783027296, Int.negSucc 8543674155, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1643930077985, Int.negSucc 3434423337201, Int.ofNat 3804582942705, Int.negSucc 4464062637760, Int.ofNat 5316229457558, Int.negSucc 6433971805744, Int.ofNat 7660127531613, Int.negSucc 9073950720774,
    Int.ofNat 10422281100781, Int.negSucc 11783429022420, Int.ofNat 12791544853389, Int.negSucc 13524582438445, Int.ofNat 13543064169292, Int.negSucc 12954812789128, Int.ofNat 11378975892898, Int.negSucc 9020319968357,
    Int.ofNat 5770398890631, Int.negSucc 1985850455253, Int.negSucc 1996369626943, Int.ofNat 5741832507742, Int.negSucc 8549585699920, Int.ofNat 10189334402091, Int.negSucc 10041262310669, Int.ofNat 8408313347249,
    Int.negSucc 5306564635800, Int.ofNat 1535034890654, Int.ofNat 2147061802145, Int.negSucc 5063401177573, Int.ofNat 6343910979933, Int.negSucc 6126533309150, Int.ofNat 4299791386868, Int.negSucc 1693043452932,
    Int.negSucc 903378331626, Int.ofNat 2932041251060, Int.negSucc 3596164663569, Int.ofNat 3181541656095, Int.negSucc 1839843377474, Int.ofNat 99050712275, Int.ofNat 1215165675782, Int.negSucc 1982965431592,
    Int.ofNat 1938062740343, Int.negSucc 1116329446171, Int.ofNat 126098075789, Int.ofNat 837289912753, Int.negSucc 1441897463351, Int.ofNat 1196021422434, Int.negSucc 454791150939, Int.negSucc 373955455898,
    Int.ofNat 1121063125211, Int.negSucc 1067174583371, Int.ofNat 244721144339, Int.ofNat 476149200780, Int.negSucc 782333476417, Int.ofNat 678610033499, Int.negSucc 113764471936, Int.negSucc 535000852198,
    Int.ofNat 750317027615, Int.negSucc 301635047744, Int.negSucc 338234113276, Int.ofNat 519167625835, Int.negSucc 133282934471, Int.negSucc 64398019662, Int.ofNat 62470014366, Int.negSucc 121656317403,
    Int.ofNat 11602546690, Int.negSucc 14839013006, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5955327602957, Int.ofNat 11929479179198, Int.negSucc 12128999471222, Int.ofNat 12344217672302, Int.negSucc 12673919026564, Int.ofNat 12950899221877, Int.negSucc 13203804009065, Int.ofNat 13287461809336,
    Int.negSucc 13137920847360, Int.ofNat 12671797631491, Int.negSucc 11729418358745, Int.ofNat 10353449192593, Int.negSucc 8324222583674, Int.ofNat 5890986327583, Int.negSucc 2853972254471, Int.negSucc 281950444469,
    Int.ofNat 3606916169254, Int.negSucc 6434870890210, Int.ofNat 8723688073240, Int.negSucc 9880476214518, Int.ofNat 9835024615249, Int.negSucc 8487601362931, Int.ofNat 5911130290904, Int.negSucc 2713794532202,
    Int.negSucc 838684648306, Int.ofNat 3757879665753, Int.negSucc 5779354129477, Int.ofNat 6339255092275, Int.negSucc 5448958465154, Int.ofNat 3535222769859, Int.negSucc 919372868788, Int.negSucc 1406175006286,
    Int.ofNat 3078335358279, Int.negSucc 3658292865206, Int.ofNat 3034187263912, Int.negSucc 1760979327159, Int.ofNat 93555977825, Int.ofNat 1321347077980, Int.negSucc 1982965431592, Int.ofNat 2025708320373,
    Int.negSucc 1266410911501, Int.ofNat 116256197993, Int.ofNat 792917767271, Int.negSucc 1433801214471, Int.ofNat 1336082662575, Int.negSucc 506757041414, Int.negSucc 301471329255, Int.ofNat 947767737726,
    Int.negSucc 1100886823955, Int.ofNat 478791484379, Int.ofNat 302725682511, Int.negSucc 687240608984, Int.ofNat 725283021184, Int.negSucc 417854025564, Int.negSucc 271226777921, Int.ofNat 858363325897,
    Int.negSucc 583327785718, Int.negSucc 210358507592, Int.ofNat 549897288252, Int.negSucc 239936518815, Int.ofNat 37853961275, Int.ofNat 70677958896, Int.negSucc 157331529660, Int.ofNat 19040076620,
    Int.negSucc 24731688344, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 6040701448000, Int.negSucc 11949849684169, Int.ofNat 11891983558220, Int.negSucc 11548016857214, Int.ofNat 11231374565915, Int.negSucc 10567074669250, Int.ofNat 9847784350098, Int.negSucc 8706887391276,
    Int.ofNat 7420918233788, Int.negSucc 5679918238423, Int.ofNat 3749985941686, Int.negSucc 1451615599553, Int.negSucc 959940141990, Int.ofNat 3455938198478, Int.negSucc 5817062257821, Int.ofNat 7777989933329,
    Int.negSucc 9227344695861, Int.ofNat 9752626265656, Int.negSucc 9461847829610, Int.ofNat 8022996988707, Int.negSucc 5833479739325, Int.ofNat 2902102085452, Int.ofNat 194122525622, Int.negSucc 3037025027935,
    Int.ofNat 5209905935878, Int.negSucc 6172409499972, Int.ofNat 6019124941927, Int.negSucc 4586162995772, Int.ofNat 2438294530854, Int.negSucc 35021645073, Int.negSucc 2124025722121, Int.ofNat 3336331413379,
    Int.negSucc 3648146972184, Int.ofNat 2879866230444, Int.negSucc 1419834428751, Int.negSucc 95161776973, Int.ofNat 1499343561427, Int.negSucc 2089715097651, Int.ofNat 1938062740343, Int.negSucc 1266410911501,
    Int.ofNat 76346921022, Int.ofNat 842544175099, Int.negSucc 1313240950070, Int.ofNat 1329927841052, Int.negSucc 620199219050, Int.negSucc 223192037152, Int.ofNat 778392900940, Int.negSucc 1037300228095,
    Int.ofNat 740019919367, Int.ofNat 49986391163, Int.negSucc 664783888485, Int.ofNat 799281283295, Int.negSucc 580293538852, Int.negSucc 54670762069, Int.ofNat 807948059674, Int.negSucc 756308839545,
    Int.ofNat 6028607863, Int.ofNat 473729476551, Int.negSucc 358122775995, Int.ofNat 180698308002, Int.ofNat 68616476040, Int.negSucc 189188743375, Int.ofNat 29988120677, Int.negSucc 39570701350,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2248273510067, Int.ofNat 4352705667935, Int.negSucc 4092342932131, Int.ofNat 3536097774904, Int.negSucc 2864497146919, Int.ofNat 1882177495342, Int.negSucc 802555489239, Int.negSucc 580344569579,
    Int.ofNat 1996924916902, Int.negSucc 3643457000070, Int.ofNat 5183792196734, Int.negSucc 6773554748050, Int.ofNat 8034290076433, Int.negSucc 9054004798050, Int.ofNat 9494746987958, Int.negSucc 9376036945911,
    Int.ofNat 8543507000070, Int.negSucc 6986642969620, Int.ofNat 4880067457799, Int.negSucc 2241806550759, Int.negSucc 406765191261, Int.ofNat 2993545808398, Int.negSucc 4887282642526, Int.ofNat 6009307050851,
    Int.negSucc 6064325435036, Int.ofNat 5052630075432, Int.negSucc 3338974892246, Int.ofNat 1034321149944, Int.ofNat 1052672035844, Int.negSucc 2757632751487, Int.ofNat 3575764542481, Int.negSucc 3372783070883,
    Int.ofNat 2507753879611, Int.negSucc 957307964075, Int.negSucc 465845685991, Int.ofNat 1575224090187, Int.negSucc 2122614378483, Int.ofNat 1795638082213, Int.negSucc 1116329446171, Int.ofNat 116256197993,
    Int.ofNat 842544175099, Int.negSucc 1239439285999, Int.ofNat 1257092687226, Int.negSucc 789111232127, Int.negSucc 75844499429, Int.ofNat 736435954133, Int.negSucc 1009391495292, Int.ofNat 915109881067,
    Int.negSucc 194814641239, Int.negSucc 667987134275, Int.ofNat 902161596217, Int.negSucc 620973668096, Int.ofNat 68396832442, Int.ofNat 629875482757, Int.negSucc 790958687162, Int.ofNat 275149179125,
    Int.ofNat 295271011492, Int.negSucc 465903338371, Int.ofNat 347806827184, Int.ofNat 49378228327, Int.negSucc 208737406310, Int.ofNat 45347889805, Int.negSucc 60803760612, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2269858741027, Int.ofNat 4622517923964, Int.negSucc 4848478248928, Int.ofNat 5232542207345, Int.negSucc 5721308299597, Int.ofNat 6340846923723, Int.negSucc 6979449760199, Int.ofNat 7690069273270,
    Int.negSucc 8277532972479, Int.ofNat 8838032703034, Int.negSucc 9083414825030, Int.ofNat 9172967406597, Int.negSucc 8751477812823, Int.ofNat 8061994611750, Int.negSucc 6760156405128, Int.ofNat 5177933966434,
    Int.negSucc 3104522631615, Int.ofNat 917272075473, Int.ofNat 1345835124459, Int.negSucc 3385431359266, Int.ofNat 4898992596949, Int.negSucc 5845574843208, Int.ofNat 5814404841102, Int.negSucc 5135231745016,
    Int.ofNat 3575582769538, Int.negSucc 1702834609797, Int.negSucc 317439132879, Int.ofNat 2082634191328, Int.negSucc 3114209396241, Int.ofNat 3532109140171, Int.negSucc 2964731158630, Int.ofNat 1923801181841,
    Int.negSucc 553319491585, Int.negSucc 814605957121, Int.ofNat 1634101283742, Int.negSucc 2035947959607, Int.ofNat 1750370607901, Int.negSucc 974642605089, Int.ofNat 126098075789, Int.ofNat 792917767271,
    Int.negSucc 1313240950070, Int.ofNat 1257092687226, Int.negSucc 873634992719, Int.ofNat 58987732846, Int.ofNat 801333386328, Int.negSucc 1073757077828, Int.ofNat 937645748860, Int.negSucc 326711908602,
    Int.negSucc 612208781238, Int.ofNat 967864467402, Int.negSucc 626232846218, Int.ofNat 128999806535, Int.ofNat 405952907013, Int.negSucc 719455220632, Int.ofNat 538618829139, Int.ofNat 53426026725,
    Int.negSucc 536527699589, Int.ofNat 511518396610, Int.ofNat 6127986671, Int.negSucc 206052769510, Int.ofNat 65862411383, Int.negSucc 89757932332, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4338648125093, Int.negSucc 8615246540732, Int.ofNat 8718167018876, Int.negSucc 8683522934454, Int.ofNat 8772702375046, Int.negSucc 8686210773714, Int.ofNat 8642000957592, Int.negSucc 8368843843258,
    Int.ofNat 8023732923161, Int.negSucc 7404238978641, Int.ofNat 6590517951702, Int.negSucc 5506158883261, Int.ofNat 4145885294468, Int.negSucc 2620504865497, Int.ofNat 842565052011, Int.ofNat 859737619924,
    Int.negSucc 2640730463702, Int.ofNat 4008358545389, Int.negSucc 5159573889927, Int.ofNat 5612541546322, Int.negSucc 5573066507538, Int.ofNat 4824370296705, Int.negSucc 3531173091434, Int.ofNat 1921023267995,
    Int.negSucc 57630448402, Int.negSucc 1487646720630, Int.ofNat 2776013171111, Int.negSucc 3316210370840, Int.ofNat 3226884459109, Int.negSucc 2541147028049, Int.ofNat 1324133400819, Int.negSucc 105709199404,
    Int.negSucc 1086405490278, Int.ofNat 1826682113615, Int.negSucc 1974562277296, Int.ofNat 1714747279179, Int.negSucc 884424798212, Int.negSucc 48130738021, Int.ofNat 837289912753, Int.negSucc 1433801214471,
    Int.ofNat 1329927841052, Int.negSucc 789111232127, Int.ofNat 58987732846, Int.ofNat 846904393918, Int.negSucc 1157100909618, Int.ofNat 863660825829, Int.negSucc 327306775564, Int.negSucc 469866507531,
    Int.ofNat 937939687764, Int.negSucc 680007761401, Int.ofNat 197515281088, Int.ofNat 229061658094, Int.negSucc 616893766423, Int.ofNat 735006968216, Int.negSucc 189828828106, Int.negSucc 545871806448,
    Int.ofNat 638840288906, Int.negSucc 66051780074, Int.negSucc 171813672420, Int.ofNat 91901039140, Int.negSucc 127331020285, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3246622033159, Int.ofNat 6379960977597, Int.negSucc 6316420713951, Int.ofNat 6014215645776, Int.negSucc 5750202571638, Int.ofNat 5216814733624, Int.negSucc 4704986758601, Int.ofNat 3892137061766,
    Int.negSucc 3092781825164, Int.ofNat 1990450061615, Int.negSucc 921670414892, Int.negSucc 383323889861, Int.ofNat 1588782417497, Int.negSucc 2864372344069, Int.ofNat 3929159800095, Int.negSucc 4807513178611,
    Int.ofNat 5357396105570, Int.negSucc 5453920120272, Int.ofNat 5178050071133, Int.negSucc 4321230441228, Int.ofNat 3204424410273, Int.negSucc 1664554991184, Int.ofNat 139681103168, Int.ofNat 1358782761520,
    Int.negSucc 2531617626749, Int.ofNat 3171032415765, Int.negSucc 3341602092842, Int.ofNat 2800688464806, Int.negSucc 1923933548384, Int.ofNat 710788605465, Int.ofNat 526063062427, Int.negSucc 1419849538067,
    Int.ofNat 2043331335284, Int.negSucc 1971901164448, Int.ofNat 1492536640190, Int.negSucc 696636199589, Int.negSucc 355289245977, Int.ofNat 1026269086032, Int.negSucc 1441897463351, Int.ofNat 1336082662575,
    Int.negSucc 620199219050, Int.negSucc 75844499429, Int.ofNat 801333386328, Int.negSucc 1157100909618, Int.ofNat 817708990241, Int.negSucc 280842683065, Int.negSucc 308912410585, Int.ofNat 830854004656,
    Int.negSucc 800460321163, Int.ofNat 318104273788, Int.ofNat 155566854547, Int.negSucc 557658802151, Int.ofNat 824330759613, Int.negSucc 372968572564, Int.negSucc 481340195131, Int.ofNat 701294609117,
    Int.negSucc 168094465051, Int.negSucc 100027574214, Int.ofNat 123230938847, Int.negSucc 173633209480, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 449077234868, Int.negSucc 835019036612, Int.ofNat 671769718825, Int.negSucc 378990180524, Int.ofNat 1292341366, Int.ofNat 511688381007, Int.negSucc 1072301969363, Int.ofNat 1765015738346,
    Int.negSucc 2435545577666, Int.ofNat 3210083471576, Int.negSucc 3854087434796, Int.ofNat 4535652446298, Int.negSucc 4951292370960, Int.ofNat 5300772429452, Int.negSucc 5264448999406, Int.ofNat 5049230782649,
    Int.negSucc 4418349553272, Int.ofNat 3544168809199, Int.negSucc 2390776896707, Int.ofNat 1042040015909, Int.ofNat 271619482556, Int.negSucc 1596996632466, Int.ofNat 2515502413977, Int.negSucc 3189287345760,
    Int.ofNat 3264827251047, Int.negSucc 2913219380954, Int.ofNat 2149277254103, Int.negSucc 1005935705797, Int.negSucc 57243891284, Int.ofNat 1176089209044, Int.negSucc 1800802543029, Int.ofNat 2047832865295,
    Int.negSucc 1845476476552, Int.ofNat 1092289186823, Int.negSucc 324219381596, Int.negSucc 608233834860, Int.ofNat 1221348328659, Int.negSucc 1340313483006, Int.ofNat 1196021422434, Int.negSucc 506757041414,
    Int.negSucc 223192037152, Int.ofNat 736435954133, Int.negSucc 1073757077828, Int.ofNat 863660825829, Int.negSucc 280842683065, Int.negSucc 237924543867, Int.ofNat 736055273560, Int.negSucc 930039019561,
    Int.ofNat 467919101136, Int.ofNat 178465620869, Int.negSucc 573156225739, Int.ofNat 806034438935, Int.negSucc 460617418310, Int.negSucc 348946277232, Int.ofNat 685496727337, Int.negSucc 295275222385,
    Int.ofNat 9230002002, Int.ofNat 158830987847, Int.negSucc 227652430207, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1912130262097, Int.negSucc 3807352813416, Int.ofNat 3944228548024, Int.negSucc 4042945016099, Int.ofNat 4269931245597, Int.negSucc 4445534062948, Int.ofNat 4694968421436, Int.negSucc 4871571848755,
    Int.ofNat 5035724174256, Int.negSucc 5102259224029, Int.ofNat 5043389971355, Int.negSucc 4871889537807, Int.ofNat 4457982354325, Int.negSucc 3948376057920, Int.ofNat 3120633078228, Int.negSucc 2269214840207,
    Int.ofNat 1124409305242, Int.negSucc 86816029365, Int.negSucc 1077271912091, Int.ofNat 1984445193869, Int.negSucc 2733408048573, Int.ofNat 3143765576145, Int.negSucc 3117277174023, Int.ofNat 2824853094918,
    Int.negSucc 2013990192738, Int.ofNat 1163042421267, Int.negSucc 40534193532, Int.negSucc 876846777506, Int.ofNat 1582892207611, Int.negSucc 1994733440346, Int.ofNat 1833678546804, Int.negSucc 1484698796407,
    Int.ofNat 699598037433, Int.ofNat 102540328673, Int.negSucc 758155594391, Int.ofNat 1290522285024, Int.negSucc 1270388806160, Int.ofNat 995466091975, Int.negSucc 454791150939, Int.negSucc 301471329255,
    Int.ofNat 778392900940, Int.negSucc 1009391495292, Int.ofNat 937645748860, Int.negSucc 327306775564, Int.negSucc 308912410585, Int.ofNat 736055273560, Int.negSucc 985980919416, Int.ofNat 574127882122,
    Int.ofNat 238762779241, Int.negSucc 637985312117, Int.ofNat 720378790807, Int.negSucc 458359854420, Int.negSucc 175171783224, Int.ofNat 600147211477, Int.negSucc 436614316091, Int.ofNat 147985470207,
    Int.ofNat 196812311028, Int.negSucc 287040020696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2388232589012, Int.ofNat 4683510059537, Int.negSucc 4746850942886, Int.ofNat 4615117848930, Int.negSucc 4628481697395, Int.ofNat 4422030398726, Int.negSucc 4338591660553, Int.ofNat 4004267828305,
    Int.negSucc 3761997985495, Int.ofNat 3249264212308, Int.negSucc 2794386878173, Int.ofNat 2087584229624, Int.negSucc 1411157364726, Int.ofNat 568613452494, Int.ofNat 252795001649, Int.negSucc 1072522121174,
    Int.ofNat 1856047027899, Int.negSucc 2413321543586, Int.ofNat 2902446229338, Int.negSucc 2967552735572, Int.ofNat 2938056361789, Int.negSucc 2437852812024, Int.ofNat 1848685407776, Int.negSucc 982713383189,
    Int.ofNat 79690126548, Int.ofNat 717939657584, Int.negSucc 1459757482188, Int.ofNat 1759901866521, Int.negSucc 1893771980235, Int.ofNat 1573888229832, Int.negSucc 1018749422323, Int.ofNat 365003722358,
    Int.ofNat 436179765751, Int.negSucc 939731027235, Int.ofNat 1283050324055, Int.negSucc 1281454627470, Int.ofNat 844332081985, Int.negSucc 326327208948, Int.negSucc 373955455898, Int.ofNat 947767737726,
    Int.negSucc 1037300228095, Int.ofNat 915109881067, Int.negSucc 326711908602, Int.negSucc 469866507531, Int.ofNat 830854004656, Int.negSucc 930039019561, Int.ofNat 574127882122, Int.ofNat 268646302528,
    Int.negSucc 693689376676, Int.ofNat 630594937850, Int.negSucc 407900804658, Int.negSucc 1717059209, Int.ofNat 475754216906, Int.negSucc 575858664249, Int.ofNat 300321910700, Int.ofNat 234499774842,
    Int.negSucc 348112365525, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1223138730821, Int.negSucc 2415483761889, Int.ofNat 2337011598781, Int.negSucc 2188493503398, Int.ofNat 2001153705700, Int.negSucc 1720567716639, Int.ofNat 1422494953132, Int.negSucc 1000157173361,
    Int.ofNat 600077930274, Int.negSucc 49178996903, Int.negSucc 416505947256, Int.ofNat 1038272928736, Int.negSucc 1491319856100, Int.ofNat 2067451728208, Int.negSucc 2388893490518, Int.ofNat 2754308175374,
    Int.negSucc 2814188998093, Int.ofNat 2806169998143, Int.negSucc 2524431135610, Int.ofNat 2072533416249, Int.negSucc 1488613228235, Int.ofNat 705649631449, Int.negSucc 8570212422, Int.negSucc 790050305850,
    Int.ofNat 1316455345445, Int.negSucc 1731119083159, Int.ofNat 1843012876467, Int.negSucc 1632353496327, Int.ofNat 1270655031742, Int.negSucc 576593432696, Int.negSucc 60240514906, Int.ofNat 721161585512,
    Int.negSucc 1216731126032, Int.ofNat 1308689305652, Int.negSucc 1230538218246, Int.ofNat 701386359958, Int.negSucc 23416898645, Int.negSucc 552088348038, Int.ofNat 1121063125211, Int.negSucc 1100886823955,
    Int.ofNat 740019919367, Int.negSucc 194814641239, Int.negSucc 612208781238, Int.ofNat 937939687764, Int.negSucc 800460321163, Int.ofNat 467919101136, Int.ofNat 238762779241, Int.negSucc 693689376676,
    Int.ofNat 593170817993, Int.negSucc 363861579773, Int.ofNat 126005513570, Int.ofNat 355988890943, Int.negSucc 694107464702, Int.ofNat 444575166350, Int.ofNat 268697658673, Int.negSucc 406131093113,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 301167664097, Int.negSucc 561251357793, Int.ofNat 700915260889, Int.negSucc 758608440364, Int.ofNat 986627743706, Int.negSucc 1133093625925, Int.ofNat 1424692685672, Int.negSucc 1635163185574,
    Int.ofNat 1943871073253, Int.negSucc 2172516467860, Int.ofNat 2425382364898, Int.negSucc 2602512827146, Int.ofNat 2705557833164, Int.negSucc 2745504582279, Int.ofNat 2607731391929, Int.negSucc 2433467745414,
    Int.ofNat 2011632496206, Int.negSucc 1595181696575, Int.ofNat 946082010954, Int.negSucc 350749601150, Int.negSucc 342464721729, Int.ofNat 945102652689, Int.negSucc 1414659909969, Int.ofNat 1782557346274,
    Int.negSucc 1802447428067, Int.ofNat 1728930117147, Int.negSucc 1277421014192, Int.ofNat 742376809230, Int.negSucc 83897585438, Int.negSucc 628973364619, Int.ofNat 1057658606811, Int.negSucc 1425691417449,
    Int.ofNat 1317471345960, Int.negSucc 959814070455, Int.ofNat 425681459547, Int.ofNat 374026039410, Int.negSucc 826967528677, Int.ofNat 1158403632810, Int.negSucc 1067174583371, Int.ofNat 478791484379,
    Int.ofNat 49986391163, Int.negSucc 667987134275, Int.ofNat 967864467402, Int.negSucc 680007761401, Int.ofNat 318104273788, Int.ofNat 178465620869, Int.negSucc 637985312117, Int.ofNat 630594937850,
    Int.negSucc 363861579773, Int.ofNat 172963619232, Int.ofNat 283155647229, Int.negSucc 773588097584, Int.ofNat 557526163436, Int.ofNat 296115787109, Int.negSucc 455861431045, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1231687286669, Int.ofNat 2414932940146, Int.negSucc 2498236924189, Int.ofNat 2478143715949, Int.negSucc 2586289817426, Int.ofNat 2572468714620, Int.negSucc 2677739784001, Int.ofNat 2634091539709,
    Int.negSucc 2691210923723, Int.ofNat 2572382479829, Int.negSucc 2523488107761, Int.ofNat 2286327287373, Int.negSucc 2075202856226, Int.ofNat 1698721295864, Int.negSucc 1296764561490, Int.ofNat 807051782677,
    Int.negSucc 246937973524, Int.negSucc 265122576995, Int.ofNat 863189568602, Int.negSucc 1250560789094, Int.ofNat 1686224793674, Int.negSucc 1796139141110, Int.ofNat 1856669786925, Int.negSucc 1616206322667,
    Int.ofNat 1206966419311, Int.negSucc 702067311965, Int.negSucc 16260665375, Int.ofNat 533670504004, Int.negSucc 1129207772495, Int.ofNat 1352242892139, Int.negSucc 1361546667862, Int.ofNat 1131833334490,
    Int.negSucc 503356438447, Int.negSucc 15483555991, Int.ofNat 691760763619, Int.negSucc 1052322223556, Int.ofNat 1044208159038, Int.negSucc 870200393444, Int.ofNat 244721144339, Int.ofNat 302725682511,
    Int.negSucc 664783888485, Int.ofNat 902161596217, Int.negSucc 626232846218, Int.ofNat 197515281088, Int.ofNat 155566854547, Int.negSucc 573156225739, Int.ofNat 720378790807, Int.negSucc 407900804658,
    Int.ofNat 126005513570, Int.ofNat 283155647229, Int.negSucc 801615168909, Int.ofNat 619599779063, Int.ofNat 313882734336, Int.negSucc 492330345528, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1157935840154, Int.negSucc 2304368900328, Int.ofNat 2281184655976, Int.negSucc 2226156660990, Int.ofNat 2165690227098, Int.negSucc 2047593291668, Int.ofNat 1938216228076, Int.negSucc 1731385612164,
    Int.ofNat 1558189449006, Int.negSucc 1240723045848, Int.ofNat 995106402618, Int.negSucc 564852592895, Int.ofNat 257199535209, Int.ofNat 248488859011, Int.negSucc 576802583737, Int.ofNat 1065954214471,
    Int.negSucc 1338912377773, Int.ofNat 1669899309679, Int.negSucc 1791246355985, Int.ofNat 1815132570092, Int.negSucc 1706410601770, Int.ofNat 1350924065191, Int.negSucc 1005721686236, Int.ofNat 370158721026,
    Int.ofNat 102008844228, Int.negSucc 717524052224, Int.ofNat 1098997862671, Int.negSucc 1318636352102, Int.ofNat 1377838821945, Int.negSucc 1029557666977, Int.ofNat 690309344062, Int.negSucc 41513628070,
    Int.negSucc 475211295417, Int.ofNat 850969569039, Int.negSucc 1099081286871, Int.ofNat 877522318580, Int.negSucc 574020542410, Int.ofNat 78015775108, Int.ofNat 476149200780, Int.negSucc 687240608984,
    Int.ofNat 799281283295, Int.negSucc 620973668096, Int.ofNat 128999806535, Int.ofNat 229061658094, Int.negSucc 557658802151, Int.ofNat 806034438935, Int.negSucc 458359854420, Int.negSucc 1717059209,
    Int.ofNat 355988890943, Int.negSucc 773588097584, Int.ofNat 619599779063, Int.ofNat 320037297754, Int.negSucc 511637417902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 284302096254, Int.ofNat 645894699190, Int.negSucc 503824821072, Int.ofNat 514738425027, Int.negSucc 309606858572, Int.ofNat 252233924592, Int.ofNat 10025491781, Int.negSucc 134674993514,
    Int.ofNat 436762936545, Int.negSucc 618421449699, Int.ofNat 923451202298, Int.negSucc 1134877279702, Int.ofNat 1381498314378, Int.negSucc 1573133170776, Int.ofNat 1681144947685, Int.negSucc 1784121517043,
    Int.ofNat 1678137017448, Int.negSucc 1622124511630, Int.ofNat 1274683806439, Int.negSucc 1022843764622, Int.ofNat 502493106177, Int.negSucc 94466060527, Int.negSucc 416922601821, Int.ofNat 840065723146,
    Int.negSucc 1104359473848, Int.ofNat 1331790285658, Int.negSucc 1195365561289, Int.ofNat 1060370093744, Int.negSucc 602671596016, Int.ofNat 143139327586, Int.ofNat 318128198278, Int.negSucc 785636104655,
    Int.ofNat 919038656946, Int.negSucc 979646270056, Int.ofNat 731589887931, Int.negSucc 287233710199, Int.negSucc 88426110880, Int.ofNat 577330874198, Int.negSucc 782333476417, Int.ofNat 725283021184,
    Int.negSucc 580293538852, Int.ofNat 68396832442, Int.ofNat 405952907013, Int.negSucc 616893766423, Int.ofNat 824330759613, Int.negSucc 460617418310, Int.negSucc 175171783224, Int.ofNat 475754216906,
    Int.negSucc 694107464702, Int.ofNat 557526163436, Int.ofNat 313882734336, Int.negSucc 511637417902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 543427689305, Int.ofNat 1064158414417, Int.negSucc 1128878472242, Int.ofNat 1140288022328, Int.negSucc 1246868278559, Int.ofNat 1276583152019, Int.negSucc 1414994395522, Int.ofNat 1438663977511,
    Int.negSucc 1586162516196, Int.ofNat 1571253600725, Int.negSucc 1690463913394, Int.ofNat 1600461027842, Int.negSucc 1641909326111, Int.ofNat 1447075392240, Int.negSucc 1360473584157, Int.ofNat 1055526722984,
    Int.negSucc 812422110182, Int.ofNat 435807134828, Int.negSucc 59990864626, Int.negSucc 298231451678, Int.ofNat 707371428875, Int.negSucc 925724354614, Int.ofNat 1203171620630, Int.negSucc 1184046380947,
    Int.ofNat 1167412063003, Int.negSucc 906816714103, Int.ofNat 556157478843, Int.negSucc 177151678243, Int.negSucc 325589743775, Int.ofNat 621531619344, Int.negSucc 919568071823, Int.ofNat 966465205824,
    Int.negSucc 790477814194, Int.ofNat 555595751197, Int.negSucc 40097371795, Int.negSucc 340787165368, Int.ofNat 674794968385, Int.negSucc 897205387268, Int.ofNat 678610033499, Int.negSucc 417854025564,
    Int.negSucc 54670762069, Int.ofNat 629875482757, Int.negSucc 719455220632, Int.ofNat 735006968216, Int.negSucc 372968572564, Int.negSucc 348946277232, Int.ofNat 600147211477, Int.negSucc 575858664249,
    Int.ofNat 444575166350, Int.ofNat 296115787109, Int.negSucc 492330345528, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 758360364768, Int.negSucc 1581329263274, Int.ofNat 1513609788572, Int.negSucc 1569748153239, Int.ofNat 1496303609831, Int.negSucc 1529902915211, Int.ofNat 1441739450290, Int.negSucc 1430662192905,
    Int.ofNat 1315169190341, Int.negSucc 1232640788750, Int.ofNat 1078250566020, Int.negSucc 900932450069, Int.ofNat 704045090468, Int.negSucc 425741299733, Int.ofNat 198853556930, Int.ofNat 152327024335,
    Int.negSucc 374684118317, Int.ofNat 723690548043, Int.negSucc 886652031610, Int.ofNat 1117693159356, Int.negSucc 1160363086602, Int.ofNat 1156839185329, Int.negSucc 1039243847077, Int.ofNat 757663264268,
    Int.negSucc 492143959567, Int.ofNat 35930567238, Int.ofNat 292028550271, Int.negSucc 670467046952, Int.ofNat 909121788703, Int.negSucc 942407271949, Int.ofNat 927510867725, Int.negSucc 564933406128,
    Int.ofNat 238536122721, Int.ofNat 225510198038, Int.negSucc 665712893774, Int.ofNat 795317547790, Int.negSucc 907597382011, Int.ofNat 582795697198, Int.negSucc 113764471936, Int.negSucc 271226777921,
    Int.ofNat 807948059674, Int.negSucc 790958687162, Int.ofNat 538618829139, Int.negSucc 189828828106, Int.negSucc 481340195131, Int.ofNat 685496727337, Int.negSucc 436614316091, Int.ofNat 300321910700,
    Int.ofNat 268697658673, Int.negSucc 455861431045, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 425442258514, Int.ofNat 896167602380, Int.negSucc 816188501296, Int.ofNat 828776804986, Int.negSucc 708957565178, Int.ofNat 687290228981, Int.negSucc 521827894775, Int.ofNat 462264829329,
    Int.negSucc 249518038150, Int.ofNat 149741854800, Int.ofNat 100761115486, Int.negSucc 236547670322, Int.ofNat 496450850398, Int.negSucc 651412516302, Int.ofNat 869218522966, Int.negSucc 1009208907906,
    Int.ofNat 1115929782331, Int.negSucc 1190443883865, Int.ofNat 1122016969312, Int.negSucc 1076147081657, Int.ofNat 813065699003, Int.negSucc 614274881548, Int.ofNat 223376178025, Int.ofNat 100449007118,
    Int.negSucc 456486505313, Int.ofNat 786995907149, Int.negSucc 910976027553, Int.ofNat 1057034798620, Int.negSucc 850045891984, Int.ofNat 655773352697, Int.negSucc 240115113345, Int.negSucc 233684349989,
    Int.ofNat 543395767837, Int.negSucc 924084457613, Int.ofNat 864890771927, Int.negSucc 713980375790, Int.ofNat 356012192498, Int.ofNat 261361562570, Int.negSucc 535000852198, Int.ofNat 858363325897,
    Int.negSucc 756308839545, Int.ofNat 275149179125, Int.ofNat 53426026725, Int.negSucc 545871806448, Int.ofNat 701294609117, Int.negSucc 295275222385, Int.ofNat 147985470207, Int.ofNat 234499774842,
    Int.negSucc 406131093113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r2_e0_M : List (List Int) := bx_LHB_4_r2_e0_p0 ++ bx_LHB_4_r2_e0_p1 ++ bx_LHB_4_r2_e0_p2 ++ bx_LHB_4_r2_e0_p3 ++ bx_LHB_4_r2_e0_p4 ++ bx_LHB_4_r2_e0_p5 ++ bx_LHB_4_r2_e0_p6
private def bx_LHB_4_r2_e0 : List (List Int) × Nat := (bx_LHB_4_r2_e0_M, 1005517550586418)
private def bx_LHB_4_r2 : List (List (List Int) × Nat) := [bx_LHB_4_r2_e0]

private def bx_LHB_4_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 59573103769808921, Int.negSucc 87553186697169044, Int.ofNat 9794348296682213, Int.ofNat 73113724364348419, Int.negSucc 119897850575510278, Int.ofNat 111628464943908704, Int.negSucc 59820452826352976, Int.negSucc 3406943540033298,
    Int.ofNat 45313762733527161, Int.negSucc 49757850928719471, Int.ofNat 22313549391530767, Int.ofNat 17294824690466976, Int.negSucc 48509697753262477, Int.ofNat 60281833186427299, Int.negSucc 53571169376339476, Int.ofNat 36937485388493257,
    Int.negSucc 19796437829283498, Int.ofNat 7761587932784305, Int.negSucc 1769940436056207, Int.negSucc 83120435356708, Int.ofNat 174080904333854, Int.ofNat 20690279229457, Int.negSucc 53046683699765, Int.negSucc 4246653371298,
    Int.ofNat 28280464502386, Int.negSucc 7769230230403, Int.negSucc 12070805202016, Int.ofNat 8653552246877, Int.ofNat 4629101958775, Int.negSucc 9049128932989, Int.ofNat 2597394261124, Int.ofNat 5004462894262,
    Int.negSucc 6373851367010, Int.ofNat 2816515119299, Int.ofNat 627487229014, Int.negSucc 1583528822263, Int.ofNat 1070396127380, Int.negSucc 1075253708474, Int.ofNat 1761055172466, Int.negSucc 1811705789067,
    Int.ofNat 552878996539, Int.ofNat 1454967104557, Int.negSucc 2711409243555, Int.ofNat 2143209306109, Int.negSucc 264054049827, Int.negSucc 1561056896935, Int.ofNat 2182901808557, Int.negSucc 1272442577700,
    Int.negSucc 284457544052, Int.ofNat 1257234675745, Int.negSucc 1223356684616, Int.ofNat 437804743527, Int.ofNat 483780129292, Int.negSucc 819151625131, Int.ofNat 472784033057, Int.ofNat 52549759430,
    Int.negSucc 365661130683, Int.ofNat 393214166040, Int.negSucc 165636848064, Int.negSucc 184044109485, Int.ofNat 353584470487, Int.negSucc 148829501699, Int.negSucc 174282349726, Int.ofNat 243022159017,
    Int.negSucc 48226256766, Int.negSucc 116738350914, Int.ofNat 111769004846, Int.negSucc 35260480527, Int.negSucc 31152879220, Int.ofNat 81886520860, Int.negSucc 30679181665, Int.negSucc 1079748077,
    Int.ofNat 4995586536, Int.negSucc 29007938444, Int.ofNat 6221221985, Int.negSucc 12343757027, Int.ofNat 1660912350, Int.negSucc 2475937246, Int.ofNat 228710693, Int.negSucc 291120722
],
  [
    Int.negSucc 87553186697169044, Int.ofNat 117584433689330729, Int.ofNat 22945559103702797, Int.negSucc 169552999130537269, Int.ofNat 245640046560675197, Int.negSucc 217711335175273406, Int.ofNat 110137406592668553, Int.ofNat 14424843356946011,
    Int.negSucc 93661322978820951, Int.ofNat 98330438018136351, Int.negSucc 41304207194427736, Int.negSucc 37823704639457667, Int.ofNat 98841427885677664, Int.negSucc 120784213122069389, Int.ofNat 106321257146459958, Int.negSucc 72750380174613755,
    Int.ofNat 38676696800226450, Int.negSucc 14987897835937433, Int.ofNat 3318594423124960, Int.ofNat 218865769974973, Int.negSucc 345897821540184, Int.negSucc 46853631042573, Int.ofNat 105605612392533, Int.ofNat 10252387195776,
    Int.negSucc 56663124814454, Int.ofNat 14782987638514, Int.ofNat 24405557755536, Int.negSucc 16932907049777, Int.negSucc 9614591958586, Int.ofNat 18081871876980, Int.negSucc 4930367439229, Int.negSucc 10209015119036,
    Int.ofNat 12778904841445, Int.negSucc 5574074494760, Int.negSucc 1319687089680, Int.ofNat 3208517479123, Int.negSucc 2203185073953, Int.ofNat 2209523137209, Int.negSucc 3544550723510, Int.ofNat 3569029468299,
    Int.negSucc 995354531804, Int.negSucc 2988686677737, Int.ofNat 5428371812847, Int.negSucc 4193691011286, Int.ofNat 430019517545, Int.ofNat 3155105067811, Int.negSucc 4314593694988, Int.ofNat 2450343283483,
    Int.ofNat 594953698970, Int.negSucc 2468135467935, Int.ofNat 2387157800232, Int.negSucc 865780075155, Int.negSucc 901753678161, Int.ofNat 1616634889148, Int.negSucc 990152899867, Int.negSucc 64216718821,
    Int.ofNat 753818988171, Int.negSucc 857715495778, Int.ofNat 318176821887, Int.ofNat 457591141358, Int.negSucc 684280584715, Int.ofNat 224816886163, Int.ofNat 323604634425, Int.negSucc 428787493232,
    Int.ofNat 137189555811, Int.ofNat 202114590793, Int.negSucc 277418323833, Int.ofNat 70536374172, Int.ofNat 124559812306, Int.negSucc 96136574891, Int.ofNat 88255289300, Int.negSucc 15751474697,
    Int.negSucc 51981794041, Int.ofNat 16096601301, Int.negSucc 42602668472, Int.ofNat 7083341465, Int.negSucc 11850910161, Int.ofNat 1311639256, Int.negSucc 1789435682, Int.ofNat 138468070
],
  [
    Int.ofNat 9794348296682213, Int.ofNat 22945559103702797, Int.negSucc 123980019816569572, Int.ofNat 220458944547687638, Int.negSucc 251835285162204591, Int.ofNat 196156401894216079, Int.negSucc 80951542564002716, Int.negSucc 35927991304565097,
    Int.ofNat 101115724799703115, Int.negSucc 93698244548061918, Int.ofNat 31011684517302132, Int.ofNat 47330161660943534, Int.negSucc 103932771213409265, Int.ofNat 121139037854453236, Int.negSucc 103711350685003550, Int.ofNat 69365333420570947,
    Int.negSucc 35982720512399727, Int.ofNat 13443287490444994, Int.negSucc 2695060671783947, Int.negSucc 359108883590529, Int.ofNat 334875838616832, Int.ofNat 62880721979519, Int.negSucc 103497639297786, Int.negSucc 15548469229857,
    Int.ofNat 56749704023220, Int.negSucc 12295713158006, Int.negSucc 25361452507429, Int.ofNat 16047098948787, Int.ofNat 10508731736363, Int.negSucc 17936732882552, Int.ofNat 4251758955714, Int.ofNat 10580192636288,
    Int.negSucc 12602860839512, Int.ofNat 5205800180080, Int.ofNat 1513285986672, Int.negSucc 3192300444077, Int.ofNat 2113042411930, Int.negSucc 2186760542612, Int.ofNat 3557886827330, Int.negSucc 3558047573220,
    Int.ofNat 941815089427, Int.ofNat 3066610461422, Int.negSucc 5451509066481, Int.ofNat 4170177861165, Int.negSucc 361090006948, Int.negSucc 3227549643037, Int.ofNat 4350482708760, Int.negSucc 2440426700210,
    Int.negSucc 671383395426, Int.ofNat 2551044945394, Int.negSucc 2414666261378, Int.ofNat 811121026694, Int.ofNat 1015299007897, Int.negSucc 1639971160106, Int.ofNat 914441184485, Int.ofNat 136808098643,
    Int.negSucc 745491882385, Int.ofNat 778785487058, Int.negSucc 308595995487, Int.negSucc 385079022473, Int.ofNat 703289370054, Int.negSucc 281136294887, Int.negSucc 359106705572, Int.ofNat 483085348532,
    Int.negSucc 86594668470, Int.negSucc 239855284592, Int.ofNat 221544400349, Int.negSucc 64521287380, Int.negSucc 64756831221, Int.ofNat 163246889213, Int.negSucc 60210004757, Int.negSucc 4134666343,
    Int.ofNat 10433507462, Int.negSucc 57887395716, Int.ofNat 12320643163, Int.negSucc 24277490611, Int.ofNat 3245881251, Int.negSucc 4821205993, Int.ofNat 442380730, Int.negSucc 561694475
],
  [
    Int.ofNat 73113724364348419, Int.negSucc 169552999130537269, Int.ofNat 220458944547687638, Int.negSucc 254789842694293948, Int.ofNat 233488775233939417, Int.negSucc 149357838135992656, Int.ofNat 32775942193074827, Int.ofNat 66444062603719105,
    Int.negSucc 108103886289695156, Int.ofNat 82751762399825021, Int.negSucc 13098525952626645, Int.negSucc 62359060226859739, Int.ofNat 111142907251262615, Int.negSucc 120750148425391586, Int.ofNat 98925013655905345, Int.negSucc 63719896151599912,
    Int.ofNat 31686441058960706, Int.negSucc 11071702560570871, Int.ofNat 1784994826009902, Int.ofNat 537806455280318, Int.negSucc 303698860983179, Int.negSucc 88603486082061, Int.ofNat 98475685918953, Int.ofNat 24186938788907,
    Int.negSucc 56392061808467, Int.ofNat 8214095116062, Int.ofNat 26585774071443, Int.negSucc 14275856365052, Int.negSucc 12042008517967, Int.ofNat 17650356512797, Int.negSucc 3029239071306, Int.negSucc 11296409944535,
    Int.ofNat 12443005312932, Int.negSucc 4718550444688, Int.negSucc 1813693008748, Int.ofNat 3242789274852, Int.negSucc 2147321746094, Int.ofNat 2287622835339, Int.negSucc 3616723725121, Int.ofNat 3434871943278,
    Int.negSucc 664121630071, Int.negSucc 3300556148757, Int.ofNat 5480922641406, Int.negSucc 3956927334098, Int.ofNat 93759176445, Int.ofNat 3364508299620, Int.negSucc 4280370958343, Int.ofNat 2236646853518,
    Int.ofNat 802931684204, Int.negSucc 2539289870627, Int.ofNat 2317560843484, Int.negSucc 731271633223, Int.negSucc 996026454577, Int.ofNat 1612828933547, Int.negSucc 924346260654, Int.negSucc 124577921252,
    Int.ofNat 776746752043, Int.negSucc 842385815536, Int.ofNat 278043562937, Int.ofNat 491892340190, Int.negSucc 680815827129, Int.ofNat 189984227946, Int.ofNat 348256945503, Int.negSucc 420136317451,
    Int.ofNat 114597661026, Int.ofNat 211595792910, Int.negSucc 272105172403, Int.ofNat 61990068752, Int.ofNat 131258876323, Int.negSucc 96004782820, Int.ofNat 83472959141, Int.negSucc 13761516606,
    Int.negSucc 53474925412, Int.ofNat 16148303649, Int.negSucc 41694292659, Int.ofNat 6841347814, Int.negSucc 11338902671, Int.ofNat 1238821061, Int.negSucc 1680217438, Int.ofNat 128190757
],
  [
    Int.negSucc 119897850575510278, Int.ofNat 245640046560675197, Int.negSucc 251835285162204591, Int.ofNat 233488775233939417, Int.negSucc 172761281743478621, Int.ofNat 75728702069697325, Int.ofNat 26949407805853164, Int.negSucc 96305060654323662,
    Int.ofNat 107231112223242833, Int.negSucc 62029791102372414, Int.negSucc 12521562270703295, Int.ofNat 81214188898367878, Int.negSucc 118530543263042227, Int.ofNat 118319523947832327, Int.negSucc 91490582340619620, Int.ofNat 55917618901182019,
    Int.negSucc 26111184214081782, Int.ofNat 8166561684630147, Int.negSucc 760142502475416, Int.negSucc 688902623642068, Int.ofNat 240914347412475, Int.ofNat 120334228679824, Int.negSucc 88117126815382, Int.negSucc 35748610237781,
    Int.ofNat 54753098564114, Int.negSucc 2338372852417, Int.negSucc 27956446909096, Int.ofNat 11755123105519, Int.ofNat 13929397401847, Int.negSucc 17004377422552, Int.ofNat 1357082309980, Int.ofNat 12077506608956,
    Int.negSucc 11986186511402, Int.ofNat 3909736696291, Int.ofNat 2215757138396, Int.negSucc 3220897192993, Int.ofNat 2033445208637, Int.negSucc 2305901243614, Int.ofNat 3648459125325, Int.negSucc 3330924335139,
    Int.ofNat 436657982524, Int.ofNat 3516247847140, Int.negSucc 5498392722577, Int.ofNat 3794329247330, Int.ofNat 138098786259, Int.negSucc 3519158318690, Int.ofNat 4276926527492, Int.negSucc 2115960574090,
    Int.negSucc 969879440685, Int.ofNat 2643777342901, Int.negSucc 2306185167134, Int.ofNat 616204126808, Int.ofNat 1150535579057, Int.negSucc 1635913790639, Int.ofNat 817918581441, Int.ofNat 229594990245,
    Int.negSucc 783945876721, Int.ofNat 752537950789, Int.negSucc 239581608122, Int.negSucc 433834584680, Int.ofNat 688193964442, Int.negSucc 230526158528, Int.negSucc 388628667446, Int.ofNat 471958715938,
    Int.negSucc 56982225797, Int.negSucc 257703107673, Int.ofNat 214744140160, Int.negSucc 46460210571, Int.negSucc 71727192319, Int.ofNat 161169240639, Int.negSucc 56685293347, Int.negSucc 9921196676,
    Int.ofNat 11679749973, Int.negSucc 57403260123, Int.ofNat 11943334142, Int.negSucc 23063275011, Int.ofNat 3024728879, Int.negSucc 4444893581, Int.ofNat 399664180, Int.negSucc 503707302
],
  [
    Int.ofNat 111628464943908704, Int.negSucc 217711335175273406, Int.ofNat 196156401894216079, Int.negSucc 149357838135992656, Int.ofNat 75728702069697325, Int.ofNat 10410713503472773, Int.negSucc 81913232956272497, Int.ofNat 112319322270798916,
    Int.negSucc 90966251513719532, Int.ofNat 29528351513626742, Int.ofNat 44199066047669471, Int.negSucc 100907780587710260, Int.ofNat 123511352267750765, Int.negSucc 112430160449261553, Int.ofNat 81095897928290971, Int.negSucc 46285389984523155,
    Int.ofNat 19748676754822738, Int.negSucc 5106751569604667, Int.negSucc 182886131383922, Int.ofNat 748555265783032, Int.negSucc 141851490518800, Int.negSucc 151276147839748, Int.ofNat 70096987933934, Int.ofNat 49033934507080,
    Int.negSucc 50823688910906, Int.negSucc 5019432159650, Int.ofNat 28754004218818, Int.negSucc 8070546096764, Int.negSucc 16150508593406, Int.ofNat 15916244086333, Int.ofNat 848345466227, Int.negSucc 13018122050520,
    Int.ofNat 11422034073849, Int.negSucc 2997102729561, Int.negSucc 2652591113370, Int.ofNat 3221953625737, Int.negSucc 2045655529497, Int.ofNat 2462218934440, Int.negSucc 3724620892650, Int.ofNat 3105456441452,
    Int.ofNat 20595588156, Int.negSucc 3879585485840, Int.ofNat 5507406584281, Int.negSucc 3432602542579, Int.negSucc 571103329556, Int.ofNat 3732404098841, Int.negSucc 4158353763160, Int.ofNat 1790110175375,
    Int.ofNat 1199576510620, Int.negSucc 2648376052377, Int.ofNat 2155354986196, Int.negSucc 460156280580, Int.negSucc 1169266294380, Int.ofNat 1587725763916, Int.negSucc 786160425033, Int.negSucc 241077154573,
    Int.ofNat 814099820653, Int.negSucc 804184814231, Int.ofNat 196224767388, Int.ofNat 554792379008, Int.negSucc 667261932052, Int.ofNat 119372907822, Int.ofNat 393578550308, Int.negSucc 399079400521,
    Int.ofNat 68993797050, Int.ofNat 228317415431, Int.negSucc 259302572578, Int.ofNat 44887302633, Int.ofNat 143472373453, Int.negSucc 95132788676, Int.ofNat 73696362723, Int.negSucc 9909964870,
    Int.negSucc 56112817826, Int.ofNat 16162746617, Int.negSucc 39838077247, Int.ofNat 6365688867, Int.negSucc 10358987859, Int.ofNat 1102454063, Int.negSucc 1478105321, Int.ofNat 109571370
],
  [
    Int.negSucc 59820452826352976, Int.ofNat 110137406592668553, Int.negSucc 80951542564002716, Int.ofNat 32775942193074827, Int.ofNat 26949407805853164, Int.negSucc 81913232956272497, Int.ofNat 111873248445291617, Int.negSucc 102771502481071544,
    Int.ofNat 55486755500010224, Int.ofNat 13062051987288142, Int.negSucc 77739628321371796, Int.ofNat 117265228089313920, Int.negSucc 123331534872021932, Int.ofNat 102005887663424714, Int.negSucc 67867450031784477, Int.ofNat 35468545176692608,
    Int.negSucc 13242859709419754, Int.ofNat 2304337306334070, Int.ofNat 866331618465611, Int.negSucc 678104033940720, Int.ofNat 15956494006779, Int.ofNat 170798152120951, Int.negSucc 42592108100193, Int.negSucc 62035713899703,
    Int.ofNat 43491980508545, Int.ofNat 13577165773527, Int.negSucc 28543199589310, Int.ofNat 3439472584736, Int.ofNat 18212752791686, Int.negSucc 14073540515719, Int.negSucc 3465312046161, Int.ofNat 13782940255347,
    Int.negSucc 10420402242502, Int.ofNat 1777217728531, Int.ofNat 3130324249469, Int.negSucc 3134192109582, Int.ofNat 1927926501513, Int.negSucc 2532788454851, Int.ofNat 3733095639406, Int.negSucc 2850768376061,
    Int.negSucc 436472258387, Int.ofNat 4185371139351, Int.negSucc 5445180467427, Int.ofNat 3087525768977, Int.ofNat 952304086420, Int.negSucc 3917741700202, Int.ofNat 4065807622767, Int.negSucc 1545967991773,
    Int.negSucc 1432221756076, Int.ofNat 2741305758776, Int.negSucc 2087363189954, Int.ofNat 290260864006, Int.ofNat 1347447314105, Int.negSucc 1599771727493, Int.ofNat 648584977877, Int.ofNat 375073194398,
    Int.negSucc 834223346333, Int.ofNat 698338384713, Int.negSucc 122428401808, Int.negSucc 507011423615, Int.ofNat 651909008510, Int.negSucc 143572020630, Int.negSucc 430439337474, Int.ofNat 446198021235,
    Int.negSucc 7966849551, Int.negSucc 282956674568, Int.ofNat 200847919494, Int.negSucc 16402378778, Int.negSucc 82022787269, Int.ofNat 156113007978, Int.negSucc 50597948790, Int.negSucc 19062688264,
    Int.ofNat 13490354937, Int.negSucc 56288551865, Int.ofNat 11281370781, Int.negSucc 21098002385, Int.ofNat 2678463432, Int.negSucc 3868212897, Int.ofNat 336017853, Int.negSucc 418374545
],
  [
    Int.negSucc 3406943540033298, Int.ofNat 14424843356946011, Int.negSucc 35927991304565097, Int.ofNat 66444062603719105, Int.negSucc 96305060654323662, Int.ofNat 112319322270798916, Int.negSucc 102771502481071544, Int.ofNat 63988042603414865,
    Int.negSucc 4091085662449767, Int.negSucc 59289237700627938, Int.ofNat 106720971708884937, Int.negSucc 125776093251701243, Int.ofNat 115881682054806162, Int.negSucc 86831352061459651, Int.ofNat 52579894005405783, Int.negSucc 24435553855577266,
    Int.ofNat 7312098803438286, Int.negSucc 127036983292185, Int.negSucc 1177033244808853, Int.ofNat 480015752796033, Int.ofNat 112819165299700, Int.negSucc 168004319870312, Int.ofNat 6596842655573, Int.ofNat 71490653274577,
    Int.negSucc 31920468992598, Int.negSucc 22307875383136, Int.ofNat 26414536559867, Int.ofNat 2319665543457, Int.negSucc 19903297114933, Int.ofNat 11431127223330, Int.ofNat 6419641620441, Int.negSucc 14364268540134,
    Int.ofNat 9170961100071, Int.negSucc 533334276475, Int.negSucc 3519310496566, Int.ofNat 3015828297515, Int.negSucc 1945421587041, Int.ofNat 2754949064909, Int.negSucc 3774828248630, Int.ofNat 2463984457176,
    Int.ofNat 1076016515467, Int.negSucc 4612567174968, Int.ofNat 5350571531371, Int.negSucc 2539930279251, Int.negSucc 1526367075353, Int.ofNat 4147537903687, Int.negSucc 3848991975104, Int.ofNat 1088234084458,
    Int.ofNat 1735485729439, Int.negSucc 2728597452444, Int.ofNat 1861229598824, Int.negSucc 56060927161, Int.negSucc 1387346978015, Int.ofNat 1508609273022, Int.negSucc 566733211490, Int.negSucc 402838062669,
    Int.ofNat 848735376758, Int.negSucc 729259030596, Int.ofNat 71533407905, Int.ofNat 633538556329, Int.negSucc 630917991753, Int.ofNat 12912414774, Int.ofNat 450653070488, Int.negSucc 358843925481,
    Int.ofNat 635544318, Int.ofNat 247592624881, Int.negSucc 235070363870, Int.ofNat 19555597550, Int.ofNat 158694319344, Int.negSucc 92400194026, Int.ofNat 58681303045, Int.negSucc 4494051878,
    Int.negSucc 59214973126, Int.ofNat 15981186276, Int.negSucc 36984789452, Int.ofNat 5677456279, Int.negSucc 8998741321, Int.ofNat 919925837, Int.negSucc 1212733140, Int.ofNat 85988408
]
]

private def bx_LHB_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 45313762733527161, Int.negSucc 93661322978820951, Int.ofNat 101115724799703115, Int.negSucc 108103886289695156, Int.ofNat 107231112223242833, Int.negSucc 90966251513719532, Int.ofNat 55486755500010224, Int.negSucc 4091085662449767,
    Int.negSucc 52380864766027228, Int.ofNat 99249207720548468, Int.negSucc 124280427207123110, Int.ofNat 123094771036718336, Int.negSucc 100613769177714337, Int.ofNat 67920309482978356, Int.negSucc 36669550928843285, Int.ofNat 14343574082441110,
    Int.negSucc 2607883577795031, Int.negSucc 1191187654708869, Int.ofNat 1102407682499919, Int.negSucc 202895251269147, Int.negSucc 210850531426440, Int.ofNat 135390711239575, Int.ofNat 33610837900453, Int.negSucc 73758373966538,
    Int.ofNat 16134076316712, Int.ofNat 29910967328218, Int.negSucc 21912707801381, Int.negSucc 8568854664285, Int.ofNat 20490618211654, Int.negSucc 7719727717525, Int.negSucc 9484237724303, Int.ofNat 14404205944296,
    Int.negSucc 7394885372327, Int.negSucc 914658064695, Int.ofNat 3861034191174, Int.negSucc 2819414327677, Int.ofNat 1877199984061, Int.negSucc 2878892417854, Int.ofNat 3679496895876, Int.negSucc 1980103931223,
    Int.negSucc 1674868794012, Int.ofNat 4915173215236, Int.negSucc 5099740984808, Int.ofNat 1968024135324, Int.ofNat 2016219479161, Int.negSucc 4279038906830, Int.ofNat 3600261389407, Int.negSucc 714237269819,
    Int.negSucc 1988843021875, Int.ofNat 2759269168689, Int.negSucc 1713208076414, Int.negSucc 155622195559, Int.ofNat 1558075994899, Int.negSucc 1491388777197, Int.ofNat 400804767694, Int.ofNat 555223741993,
    Int.negSucc 875025967324, Int.ofNat 602892528889, Int.ofNat 42047169027, Int.negSucc 590353115100, Int.ofNat 579502625329, Int.negSucc 19457308569, Int.negSucc 472411827503, Int.ofNat 396196073883,
    Int.ofNat 58362148144, Int.negSucc 308340387757, Int.ofNat 176662174171, Int.ofNat 24737214990, Int.negSucc 93547648166, Int.ofNat 145966759948, Int.negSucc 41807334575, Int.negSucc 30686264788,
    Int.ofNat 15481003091, Int.negSucc 54156890416, Int.ofNat 10306693619, Int.negSucc 18485971226, Int.ofNat 2240269838, Int.negSucc 3160393972, Int.ofNat 261177315, Int.negSucc 319832838
],
  [
    Int.negSucc 49757850928719471, Int.ofNat 98330438018136351, Int.negSucc 93698244548061918, Int.ofNat 82751762399825021, Int.negSucc 62029791102372414, Int.ofNat 29528351513626742, Int.ofNat 13062051987288142, Int.negSucc 59289237700627938,
    Int.ofNat 99249207720548468, Int.negSucc 123199959870490944, Int.ofNat 125797422361820831, Int.negSucc 108563978321222136, Int.ofNat 79098707685646176, Int.negSucc 47481063908308234, Int.ofNat 21964616633670213, Int.negSucc 6269331268351531,
    Int.negSucc 455282065136703, Int.ofNat 1618982433317203, Int.negSucc 737792176613421, Int.negSucc 72935074120328, Int.ofNat 248133550303190, Int.negSucc 74876179174352, Int.negSucc 69457370146649, Int.ofNat 65411779680233,
    Int.ofNat 2635978105653, Int.negSucc 34482846300926, Int.ofNat 14574591331404, Int.ofNat 14883613991764, Int.negSucc 19660689415858, Int.ofNat 3162201447893, Int.ofNat 12319357263593, Int.negSucc 13825080836398,
    Int.ofNat 5341245097823, Int.ofNat 2195373496494, Int.negSucc 3967488440797, Int.ofNat 2562380478747, Int.negSucc 1958638940414, Int.ofNat 3144634883680, Int.negSucc 3585609619866, Int.ofNat 1365653033609,
    Int.ofNat 2455071944760, Int.negSucc 5280834919513, Int.ofNat 4789209801864, Int.negSucc 1216030658047, Int.negSucc 2662196719381, Int.ofNat 4429145354397, Int.negSucc 3229026473016, Int.ofNat 136897163389,
    Int.ofNat 2314403469190, Int.negSucc 2683595828695, Int.ofNat 1394846980544, Int.ofNat 457081672260, Int.negSucc 1592849529036, Int.ofNat 1333926823633, Int.negSucc 263531356795, Int.negSucc 588413442308,
    Int.ofNat 855545203457, Int.negSucc 600547011459, Int.negSucc 93052198162, Int.ofNat 706413872438, Int.negSucc 554798550882, Int.negSucc 125043579039, Int.ofNat 504285764998, Int.negSucc 291444055557,
    Int.negSucc 87431513386, Int.ofNat 262152628084, Int.negSucc 194697321113, Int.negSucc 12708261833, Int.ofNat 172956618750, Int.negSucc 86401317088, Int.ofNat 38492385932, Int.ofNat 1960972083,
    Int.negSucc 61822820418, Int.ofNat 15414138662, Int.negSucc 33128473864, Int.ofNat 4817037742, Int.negSucc 7385522662, Int.ofNat 714305834, Int.negSucc 921393536, Int.ofNat 61405756
],
  [
    Int.ofNat 22313549391530767, Int.negSucc 41304207194427736, Int.ofNat 31011684517302132, Int.negSucc 13098525952626645, Int.negSucc 12521562270703295, Int.ofNat 44199066047669471, Int.negSucc 77739628321371796, Int.ofNat 106720971708884937,
    Int.negSucc 124280427207123110, Int.ofNat 125797422361820831, Int.negSucc 111108043812781182, Int.ofNat 84886731756211799, Int.negSucc 54801583368028911, Int.ofNat 28365938754687306, Int.negSucc 10176294231728261, Int.ofNat 891634863156960,
    Int.ofNat 1829292879393631, Int.negSucc 1340751831373014, Int.ofNat 256448928781153, Int.ofNat 264122198322931, Int.negSucc 211724028700751, Int.negSucc 719683238926, Int.ofNat 91001366522783, Int.negSucc 45547933346071,
    Int.negSucc 21326408426222, Int.ofNat 34208868089488, Int.negSucc 4824317700065, Int.negSucc 19980614913373, Int.ofNat 16723021322553, Int.ofNat 2205114355408, Int.negSucc 14580422409590, Int.ofNat 12378302412298,
    Int.negSucc 2889132591201, Int.negSucc 3453403575228, Int.ofNat 3958183098241, Int.negSucc 2302853027579, Int.ofNat 2022763585295, Int.negSucc 3274642042586, Int.ofNat 3258159089280, Int.negSucc 586100493232,
    Int.negSucc 3170328583465, Int.ofNat 5427544939967, Int.negSucc 4228711500208, Int.ofNat 408427421575, Int.ofNat 3170914572616, Int.negSucc 4392404857556, Int.ofNat 2760473699861, Int.ofNat 347270591453,
    Int.negSucc 2517685457891, Int.ofNat 2590371038121, Int.negSucc 1147886126242, Int.negSucc 682862756073, Int.ofNat 1709837655714, Int.negSucc 1265655502665, Int.ofNat 80414723371, Int.ofNat 738345360944,
    Int.negSucc 876976005224, Int.ofNat 453113991791, Int.ofNat 244851444114, Int.negSucc 660788999414, Int.ofNat 454784007607, Int.ofNat 136801033117, Int.negSucc 496566735385, Int.ofNat 311665034114,
    Int.ofNat 136211681781, Int.negSucc 323192576520, Int.ofNat 139181143727, Int.ofNat 74123565121, Int.negSucc 103301140774, Int.ofNat 128427946971, Int.negSucc 30446468824, Int.negSucc 43402276861,
    Int.ofNat 17162648914, Int.negSucc 50619231252, Int.ofNat 9017857021, Int.negSucc 15396817082, Int.ofNat 1754420007, Int.negSucc 2404846411, Int.ofNat 185842690, Int.negSucc 222916078
],
  [
    Int.ofNat 17294824690466976, Int.negSucc 37823704639457667, Int.ofNat 47330161660943534, Int.negSucc 62359060226859739, Int.ofNat 81214188898367878, Int.negSucc 100907780587710260, Int.ofNat 117265228089313920, Int.negSucc 125776093251701243,
    Int.ofNat 123094771036718336, Int.negSucc 108563978321222136, Int.ofNat 84886731756211799, Int.negSucc 57376287007810980, Int.ofNat 31998046851042431, Int.negSucc 13153918418846196, Int.ofNat 2340113854005680, Int.ofNat 1734393472396397,
    Int.negSucc 1850523749217937, Int.ofNat 693780109427510, Int.ofNat 153804506550993, Int.negSucc 319341893847647, Int.ofNat 115712609522261, Int.ofNat 69278770932092, Int.negSucc 89833847468079, Int.ofNat 16573616658926,
    Int.ofNat 35867978703803, Int.negSucc 27882010010463, Int.negSucc 6267517515849, Int.ofNat 22864109926067, Int.negSucc 11737214677008, Int.negSucc 7632089494225, Int.ofNat 15710419949223, Int.negSucc 10053697024015,
    Int.ofNat 393836976721, Int.ofNat 4270317644810, Int.negSucc 3629091220901, Int.ofNat 2009403475048, Int.negSucc 2228580333472, Int.ofNat 3478525560433, Int.negSucc 2878098685826, Int.negSucc 282677138889,
    Int.ofNat 3958483303060, Int.negSucc 5538977094329, Int.ofNat 3594181821294, Int.ofNat 504812614702, Int.negSucc 3753294964639, Int.ofNat 4337936271563, Int.negSucc 2198662244970, Int.negSucc 986115423366,
    Int.ofNat 2781716062246, Int.negSucc 2404044944686, Int.ofNat 740200221705, Int.ofNat 1017419668722, Int.negSucc 1704925057227, Int.ofNat 1026488534511, Int.ofNat 107579914243, Int.negSucc 762484483871,
    Int.ofNat 804611030395, Int.negSucc 403735178242, Int.negSucc 285104438025, Int.ofNat 741995662860, Int.negSucc 421866878794, Int.negSucc 281002717234, Int.ofNat 532489636127, Int.negSucc 191003036959,
    Int.negSucc 186628015047, Int.ofNat 262609468384, Int.negSucc 134497905713, Int.negSucc 48899647579, Int.ofNat 180942557258, Int.negSucc 75842668979, Int.ofNat 13945211099, Int.ofNat 8666481624,
    Int.negSucc 62825175195, Int.ofNat 14298413745, Int.negSucc 28368688165, Int.ofNat 3848579473, Int.negSucc 5676052837, Int.ofNat 510594494, Int.negSucc 641658878, Int.ofNat 39385676
],
  [
    Int.negSucc 48509697753262477, Int.ofNat 98841427885677664, Int.negSucc 103932771213409265, Int.ofNat 111142907251262615, Int.negSucc 118530543263042227, Int.ofNat 123511352267750765, Int.negSucc 123331534872021932, Int.ofNat 115881682054806162,
    Int.negSucc 100613769177714337, Int.ofNat 79098707685646176, Int.negSucc 54801583368028911, Int.ofNat 31998046851042431, Int.negSucc 14264412161477859, Int.ofNat 3270764680271594, Int.ofNat 1521665111390919, Int.negSucc 2181499379207026,
    Int.ofNat 1113871192352521, Int.negSucc 43833548228412, Int.negSucc 362681184331443, Int.ofNat 242068994779981, Int.ofNat 2017336928105, Int.negSucc 108386874995772, Int.ofNat 64648789386200, Int.ofNat 14570331344828,
    Int.negSucc 41701903983026, Int.ofNat 15669249752840, Int.ofNat 16645194580774, Int.negSucc 22209010053104, Int.ofNat 4742371550295, Int.ofNat 12616286110185, Int.negSucc 15468345170513, Int.ofNat 6943385873668,
    Int.ofNat 2034747451207, Int.negSucc 4794379641102, Int.ofNat 3226710866847, Int.negSucc 1862692462958, Int.ofNat 2471662000273, Int.negSucc 3467742093285, Int.ofNat 2169389886845, Int.ofNat 1342166221581,
    Int.negSucc 4615811071211, Int.ofNat 5329805518030, Int.negSucc 2645814195461, Int.negSucc 1471159663198, Int.ofNat 4129195486831, Int.negSucc 4012383526082, Int.ofNat 1487330903248, Int.ofNat 1512891046334,
    Int.negSucc 2842627639860, Int.ofNat 2132071563714, Int.negSucc 395163911292, Int.negSucc 1210242718196, Int.ofNat 1711756069631, Int.negSucc 889475225567, Int.negSucc 284005706299, Int.ofNat 877751584174,
    Int.negSucc 806507391618, Int.ofNat 242818024202, Int.ofNat 462145224323, Int.negSucc 686287081591, Int.ofNat 267234304590, Int.ofNat 308898109579, Int.negSucc 480599050175, Int.ofNat 186104809305,
    Int.ofNat 214176331137, Int.negSucc 314370558017, Int.ofNat 87262957733, Int.ofNat 125912297847, Int.negSucc 107659570706, Int.ofNat 101805181642, Int.negSucc 17166459444, Int.negSucc 55296280371,
    Int.ofNat 18023082988, Int.negSucc 45427157864, Int.ofNat 7464503277, Int.negSucc 12068563901, Int.ofNat 1271290602, Int.negSucc 1685647274, Int.ofNat 119390165, Int.negSucc 139758471
],
  [
    Int.ofNat 60281833186427299, Int.negSucc 120784213122069389, Int.ofNat 121139037854453236, Int.negSucc 120750148425391586, Int.ofNat 118319523947832327, Int.negSucc 112430160449261553, Int.ofNat 102005887663424714, Int.negSucc 86831352061459651,
    Int.ofNat 67920309482978356, Int.negSucc 47481063908308234, Int.ofNat 28365938754687306, Int.negSucc 13153918418846196, Int.ofNat 3270764680271594, Int.ofNat 1417845217648060, Int.negSucc 2333255339833136, Int.ofNat 1408158337165678,
    Int.negSucc 247274375983976, Int.negSucc 348492156467052, Int.ofNat 344406201889922, Int.negSucc 89005985683721, Int.negSucc 94560912343190, Int.ofNat 105068172336718, Int.negSucc 22766280373206, Int.negSucc 38913701620670,
    Int.ofNat 36417437907809, Int.ofNat 124597300160, Int.negSucc 23749791272440, Int.ofNat 17573966356965, Int.ofNat 3187912250116, Int.negSucc 15995144689042, Int.ofNat 13441259854616, Int.negSucc 3278306331735,
    Int.negSucc 4007825091317, Int.ofNat 4703758886860, Int.negSucc 2594378099203, Int.ofNat 1750529577937, Int.negSucc 2763596876914, Int.ofNat 3380491361483, Int.negSucc 1359180270604, Int.negSucc 2370431279829,
    Int.ofNat 5154775091994, Int.negSucc 4962392642890, Int.ofNat 1651048912372, Int.ofNat 2395512991156, Int.negSucc 4446356018152, Int.ofNat 3633439049274, Int.negSucc 757286269557, Int.negSucc 2091636753521,
    Int.ofNat 2936511191591, Int.negSucc 1804666072383, Int.negSucc 61955205953, Int.ofNat 1513165546586, Int.negSucc 1630901789697, Int.ofNat 574617943735, Int.ofNat 500296983075, Int.negSucc 876484851577,
    Int.ofNat 668553838972, Int.negSucc 136650416991, Int.negSucc 477333080603, Int.ofNat 702352763931, Int.negSucc 222829840559, Int.negSucc 428117475549, Int.ofNat 508723190913, Int.negSucc 58664869090,
    Int.negSucc 280467146420, Int.ofNat 239179307140, Int.negSucc 54446477373, Int.negSucc 83811145210, Int.ofNat 176688360280, Int.negSucc 60104736586, Int.negSucc 12986468103, Int.ofNat 14614009922,
    Int.negSucc 61180321443, Int.ofNat 12562756807, Int.negSucc 22959186441, Int.ofNat 2857665445, Int.negSucc 4036644949, Int.ofNat 331077543, Int.negSucc 403829831, Int.ofNat 22272034
],
  [
    Int.negSucc 53571169376339476, Int.ofNat 106321257146459958, Int.negSucc 103711350685003550, Int.ofNat 98925013655905345, Int.negSucc 91490582340619620, Int.ofNat 81095897928290971, Int.negSucc 67867450031784477, Int.ofNat 52579894005405783,
    Int.negSucc 36669550928843285, Int.ofNat 21964616633670213, Int.negSucc 10176294231728261, Int.ofNat 2340113854005680, Int.ofNat 1521665111390919, Int.negSucc 2333255339833136, Int.ofNat 1512670150942993, Int.negSucc 373649210537754,
    Int.negSucc 313407333724073, Int.ofNat 408628070145745, Int.negSucc 175274505432370, Int.negSucc 58276925484780, Int.ofNat 128165539641391, Int.negSucc 63942579014353, Int.negSucc 20431408861347, Int.ofNat 48021998199315,
    Int.negSucc 20556158734242, Int.negSucc 15617709420889, Int.ofNat 25369879109176, Int.negSucc 9239004653355, Int.negSucc 10843287149636, Int.ofNat 17212614346686, Int.negSucc 9957715215680, Int.negSucc 373972329465,
    Int.ofNat 5277461446262, Int.negSucc 4237567189663, Int.ofNat 2097534954612, Int.negSucc 1925545151822, Int.ofNat 3060259310998, Int.negSucc 2974298420798, Int.ofNat 201968983238, Int.ofNat 3513484675781,
    Int.negSucc 5458198514206, Int.ofNat 4218867948881, Int.negSucc 368367213495, Int.negSucc 3314561153822, Int.ofNat 4494946367639, Int.negSucc 2946652265376, Int.negSucc 130625301889, Int.ofNat 2534579705800,
    Int.negSucc 2764906413718, Int.ofNat 1336560070488, Int.ofNat 467472309639, Int.negSucc 1610170278758, Int.ofNat 1477119168918, Int.negSucc 366728356774, Int.negSucc 633345268134, Int.ofNat 917521386477,
    Int.negSucc 634760112160, Int.negSucc 18524606578, Int.ofNat 650197661427, Int.negSucc 630210096497, Int.ofNat 22299086035, Int.ofNat 464802853991, Int.negSucc 403133181079, Int.ofNat 23256009538,
    Int.ofNat 274675929434, Int.negSucc 269166424207, Int.ofNat 23643626209, Int.ofNat 170759355900, Int.negSucc 103127463175, Int.ofNat 66069344410, Int.negSucc 3290120806, Int.negSucc 64120507039,
    Int.ofNat 17652717842, Int.negSucc 38620654371, Int.ofNat 5759554795, Int.negSucc 8788656709, Int.ofNat 839111092, Int.negSucc 1072314852, Int.ofNat 67922580, Int.negSucc 77345612
],
  [
    Int.ofNat 36937485388493257, Int.negSucc 72750380174613755, Int.ofNat 69365333420570947, Int.negSucc 63719896151599912, Int.ofNat 55917618901182019, Int.negSucc 46285389984523155, Int.ofNat 35468545176692608, Int.negSucc 24435553855577266,
    Int.ofNat 14343574082441110, Int.negSucc 6269331268351531, Int.ofNat 891634863156960, Int.ofNat 1734393472396397, Int.negSucc 2181499379207026, Int.ofNat 1408158337165678, Int.negSucc 373649210537754, Int.negSucc 296180648523583,
    Int.ofNat 437218244614085, Int.negSucc 234735709638591, Int.negSucc 18742128044931, Int.ofNat 134581415949576, Int.negSucc 98526869813891, Int.ofNat 6003540001559, Int.ofNat 48483905126401, Int.negSucc 38989636325910,
    Int.negSucc 705724870643, Int.ofNat 25843178492475, Int.negSucc 20315104089921, Int.negSucc 1203230962419, Int.ofNat 16413721750136, Int.negSucc 15567627203684, Int.ofNat 5234186072412, Int.ofNat 3602096031722,
    Int.negSucc 5698147842654, Int.ofNat 3354699163130, Int.negSucc 1642369024798, Int.ofNat 2135619320492, Int.negSucc 3171445370405, Int.ofNat 2298976102330, Int.ofNat 1031055607082, Int.negSucc 4402286278912,
    Int.ofNat 5401659237579, Int.negSucc 3224401467037, Int.negSucc 860094121862, Int.ofNat 3978917412920, Int.negSucc 4329294099102, Int.ofNat 2194372307643, Int.ofNat 910914765148, Int.negSucc 2876316233640,
    Int.ofNat 2587088797958, Int.negSucc 881129294281, Int.negSucc 887039703742, Int.ofNat 1790323507957, Int.negSucc 1296128964548, Int.ofNat 17136771683, Int.ofNat 833250620214, Int.negSucc 876844993693,
    Int.ofNat 434542340708, Int.ofNat 178953246696, Int.negSucc 624981302307, Int.ofNat 553359881635, Int.ofNat 32673181220, Int.negSucc 525757668001, Int.ofNat 409019064746, Int.ofNat 91959377690,
    Int.negSucc 344434553802, Int.ofNat 185110811061, Int.ofNat 38871112345, Int.negSucc 110300626574, Int.ofNat 155134534385, Int.negSucc 39847884511, Int.negSucc 39024438393, Int.ofNat 18743583740,
    Int.negSucc 56222016758, Int.ofNat 10281876222, Int.negSucc 17315294992, Int.ofNat 1939182621, Int.negSucc 2615213554, Int.ofNat 190861450, Int.negSucc 225245609, Int.ofNat 10811668
]
]

private def bx_LHB_4_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 19796437829283498, Int.ofNat 38676696800226450, Int.negSucc 35982720512399727, Int.ofNat 31686441058960706, Int.negSucc 26111184214081782, Int.ofNat 19748676754822738, Int.negSucc 13242859709419754, Int.ofNat 7312098803438286,
    Int.negSucc 2607883577795031, Int.negSucc 455282065136703, Int.ofNat 1829292879393631, Int.negSucc 1850523749217937, Int.ofNat 1113871192352521, Int.negSucc 247274375983976, Int.negSucc 313407333724073, Int.ofNat 437218244614085,
    Int.negSucc 255802703519393, Int.ofNat 6310094270142, Int.ofNat 132489765891102, Int.negSucc 121264879512906, Int.ofNat 31732132680378, Int.ofNat 41065117371570, Int.negSucc 51108574539167, Int.ofNat 15941804722982,
    Int.ofNat 19964350527249, Int.negSucc 27383336952456, Int.ofNat 9766181346737, Int.ofNat 11165898591121, Int.negSucc 18538499421743, Int.ofNat 11430095892691, Int.negSucc 372853597977, Int.negSucc 5663811320626,
    Int.ofNat 5161494164110, Int.negSucc 2394031363365, Int.ofNat 1559705612271, Int.negSucc 2580863585654, Int.ofNat 3128324636764, Int.negSucc 1270581808303, Int.negSucc 2443266167252, Int.ofNat 5194486072126,
    Int.negSucc 5016491709753, Int.ofNat 1927982573475, Int.ofNat 2204246672204, Int.negSucc 4524747192394, Int.ofNat 3886578718112, Int.negSucc 1199915977293, Int.negSucc 1784110695786, Int.ofNat 3069528865208,
    Int.negSucc 2141410495168, Int.ofNat 273051345477, Int.ofNat 1268908150311, Int.negSucc 1730490649584, Int.ofNat 965622994993, Int.ofNat 235926242686, Int.negSucc 881673536294, Int.ofNat 808782764793,
    Int.negSucc 351957012056, Int.negSucc 297346617898, Int.ofNat 747026963566, Int.negSucc 463009804074, Int.negSucc 247480301373, Int.ofNat 557346923710, Int.negSucc 253685508734, Int.negSucc 156137709163,
    Int.ofNat 296508296631, Int.negSucc 180711270481, Int.negSucc 43495336889, Int.ofNat 196788480237, Int.negSucc 87586417132, Int.ofNat 23860872067, Int.ofNat 9265193818, Int.negSucc 67753798243,
    Int.ofNat 15889862109, Int.negSucc 30626122501, Int.ofNat 4068468254, Int.negSucc 5848640421, Int.ofNat 494047703, Int.negSucc 606736681, Int.ofNat 33297622, Int.negSucc 36782252
],
  [
    Int.ofNat 7761587932784305, Int.negSucc 14987897835937433, Int.ofNat 13443287490444994, Int.negSucc 11071702560570871, Int.ofNat 8166561684630147, Int.negSucc 5106751569604667, Int.ofNat 2304337306334070, Int.negSucc 127036983292185,
    Int.negSucc 1191187654708869, Int.ofNat 1618982433317203, Int.negSucc 1340751831373014, Int.ofNat 693780109427510, Int.negSucc 43833548228412, Int.negSucc 348492156467052, Int.ofNat 408628070145745, Int.negSucc 234735709638591,
    Int.ofNat 6310094270142, Int.ofNat 130716026277170, Int.negSucc 132142104740975, Int.ofNat 49732882719492, Int.ofNat 31337127693690, Int.negSucc 57113189308571, Int.ofNat 30212405018337, Int.ofNat 10452398502900,
    Int.negSucc 29589152654269, Int.ofNat 19316350216948, Int.ofNat 3407502398433, Int.negSucc 17976375121519, Int.ofNat 16564691636747, Int.negSucc 5545201921606, Int.negSucc 3882564441356, Int.ofNat 6458533586348,
    Int.negSucc 4063257864023, Int.ofNat 1608377441027, Int.negSucc 1730290070581, Int.ofNat 2852702303117, Int.negSucc 2589097913804, Int.negSucc 110360461568, Int.ofNat 3753189451474, Int.negSucc 5457968552758,
    Int.ofNat 4095057838119, Int.negSucc 406552342371, Int.negSucc 3318276889812, Int.ofNat 4604901430003, Int.negSucc 3120264566338, Int.ofNat 178127182701, Int.ofNat 2395939058192, Int.negSucc 2997950207898,
    Int.ofNat 1654929624715, Int.ofNat 232444140977, Int.negSucc 1528173142162, Int.ofNat 1695175223936, Int.negSucc 691077613080, Int.negSucc 540537652856, Int.ofNat 1002985886024, Int.negSucc 722745641187,
    Int.ofNat 118505374224, Int.ofNat 487439976696, Int.negSucc 670681491597, Int.ofNat 283662996227, Int.ofNat 304768308630, Int.negSucc 527385263375, Int.ofNat 224893998198, Int.ofNat 231691137783,
    Int.negSucc 350577944132, Int.ofNat 101417608963, Int.ofNat 130386203429, Int.negSucc 120829839767, Int.ofNat 114445685404, Int.negSucc 17389539943, Int.negSucc 59964934464, Int.ofNat 20236466736,
    Int.negSucc 47971422148, Int.ofNat 7690885788, Int.negSucc 11958001569, Int.ofNat 1176639570, Int.negSucc 1511654872, Int.ofNat 95121173, Int.negSucc 108331880, Int.ofNat 4329849
],
  [
    Int.negSucc 1769940436056207, Int.ofNat 3318594423124960, Int.negSucc 2695060671783947, Int.ofNat 1784994826009902, Int.negSucc 760142502475416, Int.negSucc 182886131383922, Int.ofNat 866331618465611, Int.negSucc 1177033244808853,
    Int.ofNat 1102407682499919, Int.negSucc 737792176613421, Int.ofNat 256448928781153, Int.ofNat 153804506550993, Int.negSucc 362681184331443, Int.ofNat 344406201889922, Int.negSucc 175274505432370, Int.negSucc 18742128044931,
    Int.ofNat 132489765891102, Int.negSucc 132142104740975, Int.ofNat 56005685864407, Int.ofNat 25006012665477, Int.negSucc 59087028543476, Int.ofNat 40154627586761, Int.ofNat 1101197860606, Int.negSucc 28259346600248,
    Int.ofNat 26242982991366, Int.negSucc 4945611516618, Int.negSucc 14617523682260, Int.ofNat 19450054778208, Int.negSucc 10991001407510, Int.negSucc 556226635852, Int.ofNat 6429263189863, Int.negSucc 5762901262089,
    Int.ofNat 2584848711908, Int.negSucc 1192199469773, Int.ofNat 2181868043316, Int.negSucc 2997998823791, Int.ofNat 1729100553440, Int.ofNat 1643442116283, Int.negSucc 4835617155416, Int.ofNat 5343505625279,
    Int.negSucc 2869639820338, Int.negSucc 1145839142983, Int.ofNat 4232692246736, Int.negSucc 4446463250555, Int.ofNat 2176234122564, Int.ofNat 883983169751, Int.negSucc 2957878427095, Int.ofNat 2801504176503,
    Int.negSucc 997312496608, Int.negSucc 831290430785, Int.ofNat 1766236718517, Int.negSucc 1451458806556, Int.ofNat 234716862195, Int.ofNat 779305100890, Int.negSucc 939035310398, Int.ofNat 535397879328,
    Int.ofNat 15420764801, Int.negSucc 532718139284, Int.ofNat 687299227912, Int.negSucc 181947997229, Int.negSucc 477277308261, Int.ofNat 535086869983, Int.negSucc 45551656803, Int.negSucc 311423788840,
    Int.ofNat 261904390538, Int.negSucc 54920647272, Int.negSucc 100740891865, Int.ofNat 192743871186, Int.negSucc 61726342176, Int.negSucc 19109860364, Int.ofNat 18402938297, Int.negSucc 64882112196,
    Int.ofNat 12927711052, Int.negSucc 22239435517, Int.ofNat 2571952231, Int.negSucc 3480801837, Int.ofNat 252129115, Int.negSucc 296912124, Int.ofNat 13509769, Int.negSucc 14442882
],
  [
    Int.negSucc 83120435356708, Int.ofNat 218865769974973, Int.negSucc 359108883590529, Int.ofNat 537806455280318, Int.negSucc 688902623642068, Int.ofNat 748555265783032, Int.negSucc 678104033940720, Int.ofNat 480015752796033,
    Int.negSucc 202895251269147, Int.negSucc 72935074120328, Int.ofNat 264122198322931, Int.negSucc 319341893847647, Int.ofNat 242068994779981, Int.negSucc 89005985683721, Int.negSucc 58276925484780, Int.ofNat 134581415949576,
    Int.negSucc 121264879512906, Int.ofNat 49732882719492, Int.ofNat 25006012665477, Int.negSucc 59302320403765, Int.ofNat 44970881122845, Int.negSucc 5523280962214, Int.negSucc 25762664771033, Int.ofNat 30128578170452,
    Int.negSucc 12103851341546, Int.negSucc 10103214588062, Int.ofNat 20296809833313, Int.negSucc 15558693605019, Int.ofNat 3703510727708, Int.ofNat 5267376104349, Int.negSucc 7006569217098, Int.ofNat 4226292921728,
    Int.negSucc 1492238105846, Int.ofNat 1388569803613, Int.negSucc 2686301493296, Int.ofNat 2619850451181, Int.negSucc 268377443767, Int.negSucc 3304006914526, Int.ofNat 5505851113629, Int.negSucc 4550594398107,
    Int.ofNat 1174852692401, Int.ofNat 2711544662685, Int.negSucc 4732830078772, Int.ofNat 3744058494302, Int.negSucc 939627394394, Int.negSucc 1875517837162, Int.ofNat 3146273365182, Int.negSucc 2247095170690,
    Int.ofNat 292631646981, Int.ofNat 1247625485309, Int.negSucc 1751433757439, Int.ofNat 1154638804057, Int.ofNat 81109893343, Int.negSucc 939170466190, Int.ofNat 921683478837, Int.negSucc 410378198395,
    Int.negSucc 224817631757, Int.ofNat 699612122941, Int.negSucc 561821792339, Int.negSucc 71631540231, Int.ofNat 519878768794, Int.negSucc 399990808846, Int.negSucc 20867160815, Int.ofNat 319535722738,
    Int.negSucc 278436435566, Int.ofNat 992761529, Int.ofNat 197931072100, Int.negSucc 110348318955, Int.ofNat 58366756464, Int.ofNat 3513750615, Int.negSucc 71734942078, Int.ofNat 18848380955,
    Int.negSucc 37310752978, Int.ofNat 5137411011, Int.negSucc 7395090674, Int.ofNat 619882022, Int.negSucc 757575729, Int.ofNat 39340027, Int.negSucc 43146670, Int.ofNat 1342103
],
  [
    Int.ofNat 174080904333854, Int.negSucc 345897821540184, Int.ofNat 334875838616832, Int.negSucc 303698860983179, Int.ofNat 240914347412475, Int.negSucc 141851490518800, Int.ofNat 15956494006779, Int.ofNat 112819165299700,
    Int.negSucc 210850531426440, Int.ofNat 248133550303190, Int.negSucc 211724028700751, Int.ofNat 115712609522261, Int.ofNat 2017336928105, Int.negSucc 94560912343190, Int.ofNat 128165539641391, Int.negSucc 98526869813891,
    Int.ofNat 31732132680378, Int.ofNat 31337127693690, Int.negSucc 59087028543476, Int.ofNat 44970881122845, Int.negSucc 7996941074002, Int.negSucc 23842390126748, Int.ofNat 31891439838818, Int.negSucc 16975978984584,
    Int.negSucc 5607186275791, Int.ofNat 19678890976275, Int.negSucc 18604219886959, Int.ofNat 7773288740930, Int.ofNat 3140974466703, Int.negSucc 7573175565209, Int.ofNat 5769910507537, Int.negSucc 2383149935837,
    Int.ofNat 899950610527, Int.negSucc 1879690511033, Int.ofNat 2869936640487, Int.negSucc 1685411482618, Int.negSucc 1397379722904, Int.ofNat 4608586510622, Int.negSucc 5458910897207, Int.ofNat 3233532035450,
    Int.ofNat 579876233538, Int.negSucc 3883545793039, Int.ofNat 4699781837230, Int.negSucc 2770396948155, Int.negSucc 250401111477, Int.ofNat 2609141268239, Int.negSucc 3111356021378, Int.ofNat 1647904332975,
    Int.ofNat 386014429724, Int.negSucc 1623887220255, Int.ofNat 1730901779641, Int.negSucc 768746466068, Int.negSucc 530328832702, Int.ofNat 1080642801350, Int.negSucc 752978771730, Int.ofNat 139333859304,
    Int.ofNat 392024623826, Int.negSucc 645052859477, Int.ofNat 434650441700, Int.ofNat 166396251271, Int.negSucc 581257743322, Int.ofNat 366657809941, Int.ofNat 174948409326, Int.negSucc 389103411384,
    Int.ofNat 167336948929, Int.ofNat 84325239583, Int.negSucc 132793627156, Int.ofNat 153165930931, Int.negSucc 29911940384, Int.negSucc 54934965760, Int.ofNat 22565195104, Int.negSucc 55670005254,
    Int.ofNat 9309538428, Int.negSucc 14453167246, Int.ofNat 1412046139, Int.negSucc 1799298051, Int.ofNat 106993616, Int.negSucc 120624434, Int.ofNat 4253865, Int.negSucc 4392577
],
  [
    Int.ofNat 20690279229457, Int.negSucc 46853631042573, Int.ofNat 62880721979519, Int.negSucc 88603486082061, Int.ofNat 120334228679824, Int.negSucc 151276147839748, Int.ofNat 170798152120951, Int.negSucc 168004319870312,
    Int.ofNat 135390711239575, Int.negSucc 74876179174352, Int.negSucc 719683238926, Int.ofNat 69278770932092, Int.negSucc 108386874995772, Int.ofNat 105068172336718, Int.negSucc 63942579014353, Int.ofNat 6003540001559,
    Int.ofNat 41065117371570, Int.negSucc 57113189308571, Int.ofNat 40154627586761, Int.negSucc 5523280962214, Int.negSucc 23842390126748, Int.ofNat 32465653240472, Int.negSucc 19520472823612, Int.negSucc 2478922798774,
    Int.ofNat 18441873625837, Int.negSucc 20500841476997, Int.ofNat 11138654267663, Int.ofNat 548857768064, Int.negSucc 7258249490962, Int.ofNat 7080435442855, Int.negSucc 3546552130850, Int.ofNat 1084383310754,
    Int.negSucc 1177575965343, Int.ofNat 2582500730861, Int.negSucc 2572019711876, Int.ofNat 181383957814, Int.ofNat 3228288108033, Int.negSucc 5499429170905, Int.ofNat 4782138231959, Int.negSucc 1453780484904,
    Int.negSucc 2383686221843, Int.ofNat 4721254713267, Int.negSucc 4202759200255, Int.ofNat 1441647820485, Int.ofNat 1505617249422, Int.negSucc 3147053352674, Int.ofNat 2728344262893, Int.negSucc 758852425540,
    Int.negSucc 1070614833531, Int.ofNat 1796559097520, Int.negSucc 1409377455765, Int.ofNat 267881701177, Int.ofNat 792413457735, Int.negSucc 1023189311106, Int.ofNat 573050537338, Int.ofNat 5986672716,
    Int.negSucc 504955745608, Int.ofNat 714568550265, Int.negSucc 282011754150, Int.negSucc 416007196171, Int.ofNat 586632621684, Int.negSucc 152054365355, Int.negSucc 264661103178, Int.ofNat 317119386103,
    Int.negSucc 130489982139, Int.negSucc 91355108035, Int.ofNat 218791887660, Int.negSucc 79637367679, Int.negSucc 2839389621, Int.ofNat 18724514525, Int.negSucc 71944953362, Int.ofNat 15114393159,
    Int.negSucc 25861631309, Int.ofNat 2973714493, Int.negSucc 3975126027, Int.ofNat 271868016, Int.negSucc 315819515, Int.ofNat 12654378, Int.negSucc 13343630, Int.ofNat 286336
],
  [
    Int.negSucc 53046683699765, Int.ofNat 105605612392533, Int.negSucc 103497639297786, Int.ofNat 98475685918953, Int.negSucc 88117126815382, Int.ofNat 70096987933934, Int.negSucc 42592108100193, Int.ofNat 6596842655573,
    Int.ofNat 33610837900453, Int.negSucc 69457370146649, Int.ofNat 91001366522783, Int.negSucc 89833847468079, Int.ofNat 64648789386200, Int.negSucc 22766280373206, Int.negSucc 20431408861347, Int.ofNat 48483905126401,
    Int.negSucc 51108574539167, Int.ofNat 30212405018337, Int.ofNat 1101197860606, Int.negSucc 25762664771033, Int.ofNat 31891439838818, Int.negSucc 19520472823612, Int.negSucc 1464746380462, Int.ofNat 17685293860564,
    Int.negSucc 21376365119236, Int.ofNat 13544186715409, Int.negSucc 1602539727486, Int.negSucc 6535414182445, Int.ofNat 8039657722797, Int.negSucc 4885394718231, Int.ofNat 1572674015066, Int.negSucc 778359630171,
    Int.ofNat 1883090167472, Int.negSucc 2767063804281, Int.ofNat 1386893927722, Int.ofNat 1794773209327, Int.negSucc 4711187381324, Int.ofNat 5490501445824, Int.negSucc 3223157675995, Int.negSucc 624988824290,
    Int.ofNat 3821769712578, Int.negSucc 4815266099055, Int.ofNat 3059978390839, Int.ofNat 17414806337, Int.negSucc 2440463035031, Int.ofNat 3179747207859, Int.negSucc 2021090380730, Int.negSucc 49502922874,
    Int.ofNat 1504006971063, Int.negSucc 1769071201212, Int.ofNat 1088857273177, Int.ofNat 137873321843, Int.negSucc 1051722895355, Int.ofNat 993725417796, Int.negSucc 352743666910, Int.negSucc 272268539638,
    Int.ofNat 657742827907, Int.negSucc 562915599466, Int.ofNat 25304050748, Int.ofNat 475574757924, Int.negSucc 488874252536, Int.ofNat 73589478431, Int.ofNat 333862099337, Int.negSucc 344379704370,
    Int.ofNat 33306255539, Int.ofNat 197170151364, Int.negSucc 129065255224, Int.ofNat 83699411186, Int.ofNat 464523237, Int.negSucc 75967093855, Int.ofNat 21482158694, Int.negSucc 42039726900,
    Int.ofNat 5768507150, Int.negSucc 8157049287, Int.ofNat 645305923, Int.negSucc 774692227, Int.ofNat 35368795, Int.negSucc 38131011, Int.ofNat 924007, Int.negSucc 920119
],
  [
    Int.negSucc 4246653371298, Int.ofNat 10252387195776, Int.negSucc 15548469229857, Int.ofNat 24186938788907, Int.negSucc 35748610237781, Int.ofNat 49033934507080, Int.negSucc 62035713899703, Int.ofNat 71490653274577,
    Int.negSucc 73758373966538, Int.ofNat 65411779680233, Int.negSucc 45547933346071, Int.ofNat 16573616658926, Int.ofNat 14570331344828, Int.negSucc 38913701620670, Int.ofNat 48021998199315, Int.negSucc 38989636325910,
    Int.ofNat 15941804722982, Int.ofNat 10452398502900, Int.negSucc 28259346600248, Int.ofNat 30128578170452, Int.negSucc 16975978984584, Int.negSucc 2478922798774, Int.ofNat 17685293860564, Int.negSucc 21524818983688,
    Int.ofNat 14645858742778, Int.negSucc 3099875132257, Int.negSucc 5851777261290, Int.ofNat 8405463097925, Int.negSucc 5961805626223, Int.ofNat 2174447802508, Int.negSucc 534726399606, Int.ofNat 1304678644720,
    Int.negSucc 2544810085043, Int.ofNat 2251703237695, Int.ofNat 379757179282, Int.negSucc 3651695722158, Int.ofNat 5486788697003, Int.negSucc 4614654751521, Int.ofNat 1241591233472, Int.ofNat 2520281118906,
    Int.negSucc 4688338722964, Int.ofNat 4312488638187, Int.negSucc 1671354916478, Int.negSucc 1372531513680, Int.ofNat 3086783450183, Int.negSucc 2942026721683, Int.ofNat 1183920287325, Int.ofNat 891193143384,
    Int.negSucc 1858750294436, Int.ofNat 1610165355612, Int.negSucc 570321865620, Int.negSucc 655505822503, Int.ofNat 1154504729100, Int.negSucc 733046989864, Int.ofNat 57275221346, Int.ofNat 410181270643,
    Int.negSucc 619138519112, Int.ofNat 470469373116, Int.ofNat 111898381412, Int.negSucc 607734699091, Int.ofNat 439238019203, Int.ofNat 144670220566, Int.negSucc 412972748688, Int.ofNat 212163377158,
    Int.ofNat 55667780770, Int.negSucc 146311619371, Int.ofNat 180968307600, Int.negSucc 37105201617, Int.negSucc 54496200076, Int.ofNat 25425789598, Int.negSucc 61282066605, Int.ofNat 10245374371,
    Int.negSucc 15508590928, Int.ofNat 1429736041, Int.negSucc 1780371225, Int.ofNat 92953125, Int.negSucc 102604426, Int.ofNat 2813010, Int.negSucc 2848250, Int.ofNat 31543
]
]

private def bx_LHB_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 28280464502386, Int.negSucc 56663124814454, Int.ofNat 56749704023220, Int.negSucc 56392061808467, Int.ofNat 54753098564114, Int.negSucc 50823688910906, Int.ofNat 43491980508545, Int.negSucc 31920468992598,
    Int.ofNat 16134076316712, Int.ofNat 2635978105653, Int.negSucc 21326408426222, Int.ofNat 35867978703803, Int.negSucc 41701903983026, Int.ofNat 36417437907809, Int.negSucc 20556158734242, Int.negSucc 705724870643,
    Int.ofNat 19964350527249, Int.negSucc 29589152654269, Int.ofNat 26242982991366, Int.negSucc 12103851341546, Int.negSucc 5607186275791, Int.ofNat 18441873625837, Int.negSucc 21376365119236, Int.ofNat 14645858742778,
    Int.negSucc 3719127261614, Int.negSucc 5313638408334, Int.ofNat 8575259476136, Int.negSucc 6629142048869, Int.ofNat 2921323730133, Int.negSucc 581159469535, Int.ofNat 905850994095, Int.negSucc 2269712041947,
    Int.ofNat 2563764093673, Int.negSucc 728729044296, Int.negSucc 2606581839237, Int.ofNat 5150822492401, Int.negSucc 5326411205640, Int.ofNat 2851594914440, Int.ofNat 1095356140315, Int.negSucc 4122127003727,
    Int.ofNat 4852289036165, Int.negSucc 3122811768587, Int.negSucc 53246930422, Int.ofNat 2562465560598, Int.negSucc 3260880984668, Int.ofNat 2207172702399, Int.negSucc 104480448196, Int.negSucc 1538469377778,
    Int.ofNat 1848514489422, Int.negSucc 1164298673401, Int.ofNat 46648531244, Int.ofNat 915736295933, Int.negSucc 1086019950150, Int.ofNat 517569216318, Int.ofNat 134186888491, Int.negSucc 555132467467,
    Int.ofNat 682504012851, Int.negSucc 267935797500, Int.negSucc 402259633058, Int.ofNat 603181735368, Int.negSucc 200452366667, Int.negSucc 247735893069, Int.ofNat 358899883234, Int.negSucc 173288717425,
    Int.negSucc 95520696338, Int.ofNat 241507260858, Int.negSucc 91008473280, Int.ofNat 2868311536, Int.ofNat 21614711443, Int.negSucc 78229049364, Int.ofNat 16494307977, Int.negSucc 27211699568,
    Int.ofNat 2952400462, Int.negSucc 3831719792, Int.ofNat 229819341, Int.negSucc 260177075, Int.ofNat 8089550, Int.negSucc 8333712, Int.ofNat 103831, Int.negSucc 99579
],
  [
    Int.negSucc 7769230230403, Int.ofNat 14782987638514, Int.negSucc 12295713158006, Int.ofNat 8214095116062, Int.negSucc 2338372852417, Int.negSucc 5019432159650, Int.ofNat 13577165773527, Int.negSucc 22307875383136,
    Int.ofNat 29910967328218, Int.negSucc 34482846300926, Int.ofNat 34208868089488, Int.negSucc 27882010010463, Int.ofNat 15669249752840, Int.ofNat 124597300160, Int.negSucc 15617709420889, Int.ofNat 25843178492475,
    Int.negSucc 27383336952456, Int.ofNat 19316350216948, Int.negSucc 4945611516618, Int.negSucc 10103214588062, Int.ofNat 19678890976275, Int.negSucc 20500841476997, Int.ofNat 13544186715409, Int.negSucc 3099875132257,
    Int.negSucc 5313638408334, Int.ofNat 8702736135983, Int.negSucc 7066088314092, Int.ofNat 3379742434811, Int.negSucc 777820558222, Int.ofNat 506470365787, Int.negSucc 1885568457535, Int.ofNat 2588224270199,
    Int.negSucc 1389072836805, Int.negSucc 1508548349875, Int.ofNat 4530028852245, Int.negSucc 5516721573405, Int.ofNat 3953970311696, Int.negSucc 449184040630, Int.negSucc 3162864714843, Int.ofNat 4832239824044,
    Int.negSucc 4088749581880, Int.ofNat 1440955389453, Int.ofNat 1577374985913, Int.negSucc 3162838892795, Int.ofNat 2892987345710, Int.negSucc 1258613102231, Int.negSucc 770327754506, Int.ofNat 1888467154084,
    Int.negSucc 1671664942247, Int.ofNat 727618763851, Int.ofNat 428094919659, Int.negSucc 1188526284336, Int.ofNat 970735307740, Int.negSucc 180500496894, Int.negSucc 419481082558, Int.ofNat 649446924909,
    Int.negSucc 496054231984, Int.ofNat 13726785365, Int.ofNat 472360808806, Int.negSucc 525643607678, Int.ofNat 98870967828, Int.ofNat 364743236921, Int.negSucc 384154487149, Int.ofNat 39050775416,
    Int.ofNat 211216272626, Int.negSucc 144645567781, Int.ofNat 94190507847, Int.ofNat 3237431716, Int.negSucc 83118798041, Int.ofNat 23644779697, Int.negSucc 43790403818, Int.ofNat 5667828168,
    Int.negSucc 7715264336, Int.ofNat 534640878, Int.negSucc 622033047, Int.ofNat 21999592, Int.negSucc 23074942, Int.ofNat 323955, Int.negSucc 314671, Int.ofNat 0
],
  [
    Int.negSucc 12070805202016, Int.ofNat 24405557755536, Int.negSucc 25361452507429, Int.ofNat 26585774071443, Int.negSucc 27956446909096, Int.ofNat 28754004218818, Int.negSucc 28543199589310, Int.ofNat 26414536559867,
    Int.negSucc 21912707801381, Int.ofNat 14574591331404, Int.negSucc 4824317700065, Int.negSucc 6267517515849, Int.ofNat 16645194580774, Int.negSucc 23749791272440, Int.ofNat 25369879109176, Int.negSucc 20315104089921,
    Int.ofNat 9766181346737, Int.ofNat 3407502398433, Int.negSucc 14617523682260, Int.ofNat 20296809833313, Int.negSucc 18604219886959, Int.ofNat 11138654267663, Int.negSucc 1602539727486, Int.negSucc 5851777261290,
    Int.ofNat 8575259476136, Int.negSucc 7066088314092, Int.ofNat 3456996301932, Int.negSucc 806671904545, Int.ofNat 355902239933, Int.negSucc 1536114555150, Int.ofNat 2640645914439, Int.negSucc 1869312347810,
    Int.negSucc 636839515760, Int.ofNat 3755438901954, Int.negSucc 5553768033009, Int.ofNat 4739352106294, Int.negSucc 1807287918990, Int.negSucc 1957077400789, Int.ofNat 4569977103918, Int.negSucc 4715642944135,
    Int.ofNat 2732736264545, Int.ofNat 332142236165, Int.negSucc 2793600669855, Int.ofNat 3327356467457, Int.negSucc 2178934512757, Int.ofNat 171997646722, Int.ofNat 1605889256322, Int.negSucc 2017904052108,
    Int.ofNat 1243905952843, Int.negSucc 92992621407, Int.negSucc 911423992849, Int.ofNat 1181736486168, Int.negSucc 601392167726, Int.negSucc 138193231935, Int.ofNat 518421805993, Int.negSucc 589938444479,
    Int.ofNat 398700379126, Int.ofNat 156807641442, Int.negSucc 634746871439, Int.ofNat 444923328174, Int.ofNat 170542151915, Int.negSucc 445697145109, Int.ofNat 227572277788, Int.ofNat 62969520580,
    Int.negSucc 167277080399, Int.ofNat 196497351328, Int.negSucc 34992185591, Int.negSucc 63291877227, Int.ofNat 29117412906, Int.negSucc 63979631168, Int.ofNat 10073968145, Int.negSucc 14509185666,
    Int.ofNat 1170043764, Int.negSucc 1402530995, Int.ofNat 56629717, Int.negSucc 60524374, Int.ofNat 959406, Int.negSucc 944013, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8653552246877, Int.negSucc 16932907049777, Int.ofNat 16047098948787, Int.negSucc 14275856365052, Int.ofNat 11755123105519, Int.negSucc 8070546096764, Int.ofNat 3439472584736, Int.ofNat 2319665543457,
    Int.negSucc 8568854664285, Int.ofNat 14883613991764, Int.negSucc 19980614913373, Int.ofNat 22864109926067, Int.negSucc 22209010053104, Int.ofNat 17573966356965, Int.negSucc 9239004653355, Int.negSucc 1203230962419,
    Int.ofNat 11165898591121, Int.negSucc 17976375121519, Int.ofNat 19450054778208, Int.negSucc 15558693605019, Int.ofNat 7773288740930, Int.ofNat 548857768064, Int.negSucc 6535414182445, Int.ofNat 8405463097925,
    Int.negSucc 6629142048869, Int.ofNat 3379742434811, Int.negSucc 806671904545, Int.ofNat 393503708442, Int.negSucc 1455160162356, Int.ofNat 2554861246378, Int.negSucc 2174339877840, Int.negSucc 160634477709,
    Int.ofNat 3181037553628, Int.negSucc 5382492030132, Int.ofNat 5282433067329, Int.negSucc 2733622060135, Int.negSucc 882339887864, Int.ofNat 4032137326818, Int.negSucc 5050304297133, Int.ofNat 3607412597796,
    Int.negSucc 807689214685, Int.negSucc 2063550959191, Int.ofNat 3431555224332, Int.negSucc 2791180286177, Int.ofNat 1028457133458, Int.ofNat 928173964348, Int.negSucc 2008098279933, Int.ofNat 1688221071308,
    Int.negSucc 629004583950, Int.negSucc 416025697128, Int.ofNat 1090954055599, Int.negSucc 1030470844077, Int.ofNat 310770448688, Int.ofNat 368842207194, Int.negSucc 636988036745, Int.ofNat 592851341300,
    Int.negSucc 149350692092, Int.negSucc 457670206120, Int.ofNat 601516116651, Int.negSucc 170770478742, Int.negSucc 287064570594, Int.ofNat 389051159425, Int.negSucc 170842659602, Int.negSucc 123902927962,
    Int.ofNat 265461953867, Int.negSucc 91731609857, Int.negSucc 8150703402, Int.ofNat 28115783372, Int.negSucc 83381762783, Int.ofNat 16468988917, Int.negSucc 25415666917, Int.ofNat 2407236141,
    Int.negSucc 2982305704, Int.ofNat 138082451, Int.negSucc 150517207, Int.ofNat 2700551, Int.negSucc 2692188, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4629101958775, Int.negSucc 9614591958586, Int.ofNat 10508731736363, Int.negSucc 12042008517967, Int.ofNat 13929397401847, Int.negSucc 16150508593406, Int.ofNat 18212752791686, Int.negSucc 19903297114933,
    Int.ofNat 20490618211654, Int.negSucc 19660689415858, Int.ofNat 16723021322553, Int.negSucc 11737214677008, Int.ofNat 4742371550295, Int.ofNat 3187912250116, Int.negSucc 10843287149636, Int.ofNat 16413721750136,
    Int.negSucc 18538499421743, Int.ofNat 16564691636747, Int.negSucc 10991001407510, Int.ofNat 3703510727708, Int.ofNat 3140974466703, Int.negSucc 7258249490962, Int.ofNat 8039657722797, Int.negSucc 5961805626223,
    Int.ofNat 2921323730133, Int.negSucc 777820558222, Int.ofNat 355902239933, Int.negSucc 1455160162356, Int.ofNat 2440068437229, Int.negSucc 2205695669567, Int.ofNat 196699762759, Int.ofNat 2795048640888,
    Int.negSucc 5042781825617, Int.ofNat 5474762504073, Int.negSucc 3450253645070, Int.negSucc 16329887712, Int.ofNat 3267031621224, Int.negSucc 4998564942688, Int.ofNat 4268199006981, Int.negSucc 1778447887056,
    Int.negSucc 1095164136421, Int.ofNat 3123839793567, Int.negSucc 3261362380061, Int.ofNat 1818434410396, Int.ofNat 103396504610, Int.negSucc 1649935601312, Int.ofNat 2052003862581, Int.negSucc 1225658737395,
    Int.ofNat 60267145597, Int.ofNat 854739690181, Int.negSucc 1243224372201, Int.ofNat 768698106038, Int.ofNat 125174224279, Int.negSucc 621013592439, Int.ofNat 630426373046, Int.negSucc 350552838921,
    Int.negSucc 107801081237, Int.ofNat 512481392952, Int.negSucc 501190101797, Int.ofNat 38284708587, Int.ofNat 422461889090, Int.negSucc 394254659915, Int.ofNat 4189046184, Int.ofNat 249957212067,
    Int.negSucc 153704805574, Int.ofNat 82842862923, Int.ofNat 14036293456, Int.negSucc 93608871306, Int.ofNat 24492950402, Int.negSucc 41297245829, Int.ofNat 4650149217, Int.negSucc 5978189149,
    Int.ofNat 319111130, Int.negSucc 355157167, Int.ofNat 7233618, Int.negSucc 7307367, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9049128932989, Int.ofNat 18081871876980, Int.negSucc 17936732882552, Int.ofNat 17650356512797, Int.negSucc 17004377422552, Int.ofNat 15916244086333, Int.negSucc 14073540515719, Int.ofNat 11431127223330,
    Int.negSucc 7719727717525, Int.ofNat 3162201447893, Int.ofNat 2205114355408, Int.negSucc 7632089494225, Int.ofNat 12616286110185, Int.negSucc 15995144689042, Int.ofNat 17212614346686, Int.negSucc 15567627203684,
    Int.ofNat 11430095892691, Int.negSucc 5545201921606, Int.negSucc 556226635852, Int.ofNat 5267376104349, Int.negSucc 7573175565209, Int.ofNat 7080435442855, Int.negSucc 4885394718231, Int.ofNat 2174447802508,
    Int.negSucc 581159469535, Int.ofNat 506470365787, Int.negSucc 1536114555150, Int.ofNat 2554861246378, Int.negSucc 2205695669567, Int.ofNat 388850112407, Int.ofNat 2493021478584, Int.negSucc 4893069460759,
    Int.ofNat 5525787183914, Int.negSucc 4031255998152, Int.ofNat 760356979976, Int.ofNat 2640206152900, Int.negSucc 4757411597290, Int.ofNat 4789777510634, Int.negSucc 2677586466667, Int.negSucc 243207094902,
    Int.ofNat 2623912161751, Int.negSucc 3542905857287, Int.ofNat 2561284968885, Int.negSucc 600174500809, Int.negSucc 1178687419447, Int.ofNat 2140640764863, Int.negSucc 1749842797549, Int.ofNat 501654516509,
    Int.ofNat 584561165468, Int.negSucc 1160877993013, Int.ofNat 1042770768479, Int.negSucc 279193183263, Int.negSucc 437535850492, Int.ofNat 635767870693, Int.negSucc 496749127514, Int.ofNat 217026455482,
    Int.ofNat 282166423845, Int.negSucc 650913935518, Int.ofNat 372593579371, Int.ofNat 267572838967, Int.negSucc 488916275895, Int.ofNat 197057067599, Int.ofNat 120091734197, Int.negSucc 194077973188,
    Int.ofNat 192349426117, Int.negSucc 19473905659, Int.negSucc 83009014893, Int.ofNat 32485729558, Int.negSucc 61841681704, Int.ofNat 8416837712, Int.negSucc 11288044245, Int.ofNat 699221121,
    Int.negSucc 795571045, Int.ofNat 18458200, Int.negSucc 18898364, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2597394261124, Int.negSucc 4930367439229, Int.ofNat 4251758955714, Int.negSucc 3029239071306, Int.ofNat 1357082309980, Int.ofNat 848345466227, Int.negSucc 3465312046161, Int.ofNat 6419641620441,
    Int.negSucc 9484237724303, Int.ofNat 12319357263593, Int.negSucc 14580422409590, Int.ofNat 15710419949223, Int.negSucc 15468345170513, Int.ofNat 13441259854616, Int.negSucc 9957715215680, Int.ofNat 5234186072412,
    Int.negSucc 372853597977, Int.negSucc 3882564441356, Int.ofNat 6429263189863, Int.negSucc 7006569217098, Int.ofNat 5769910507537, Int.negSucc 3546552130850, Int.ofNat 1572674015066, Int.negSucc 534726399606,
    Int.ofNat 905850994095, Int.negSucc 1885568457535, Int.ofNat 2640645914439, Int.negSucc 2174339877840, Int.ofNat 196699762759, Int.ofNat 2493021478584, Int.negSucc 4909155824635, Int.ofNat 5632152042649,
    Int.negSucc 4261763375130, Int.ofNat 1286960203642, Int.ofNat 2240111130828, Int.negSucc 4588195280304, Int.ofNat 4998630770510, Int.negSucc 3368431732199, Int.ofNat 427237071176, Int.ofNat 2163692118690,
    Int.negSucc 3487445739149, Int.ofNat 3079542510808, Int.negSucc 1229476443446, Int.negSucc 703872549176, Int.ofNat 1909842929713, Int.negSucc 2018013511644, Int.ofNat 1018729923402, Int.ofNat 214718175956,
    Int.negSucc 944179578905, Int.ofNat 1125924965432, Int.negSucc 731847182547, Int.negSucc 73044873376, Int.ofNat 635440965910, Int.negSucc 653413310055, Int.ofNat 405546724137, Int.ofNat 60148088158,
    Int.negSucc 557270212291, Int.ofNat 558488191378, Int.negSucc 41946714554, Int.negSucc 385169288069, Int.ofNat 388379266263, Int.negSucc 104726261675, Int.negSucc 178761214829, Int.ofNat 283218689301,
    Int.negSucc 74587337475, Int.negSucc 40009364604, Int.ofNat 36867042264, Int.negSucc 84446891269, Int.ofNat 14228275938, Int.negSucc 20050064868, Int.ofNat 1452850915, Int.negSucc 1692531081,
    Int.ofNat 44914953, Int.negSucc 46615965, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5004462894262, Int.negSucc 10209015119036, Int.ofNat 10580192636288, Int.negSucc 11296409944535, Int.ofNat 12077506608956, Int.negSucc 13018122050520, Int.ofNat 13782940255347, Int.negSucc 14364268540134,
    Int.ofNat 14404205944296, Int.negSucc 13825080836398, Int.ofNat 12378302412298, Int.negSucc 10053697024015, Int.ofNat 6943385873668, Int.negSucc 3278306331735, Int.negSucc 373972329465, Int.ofNat 3602096031722,
    Int.negSucc 5663811320626, Int.ofNat 6458533586348, Int.negSucc 5762901262089, Int.ofNat 4226292921728, Int.negSucc 2383149935837, Int.ofNat 1084383310754, Int.negSucc 778359630171, Int.ofNat 1304678644720,
    Int.negSucc 2269712041947, Int.ofNat 2588224270199, Int.negSucc 1869312347810, Int.negSucc 160634477709, Int.ofNat 2795048640888, Int.negSucc 4893069460759, Int.ofNat 5632152042649, Int.negSucc 4266560638657,
    Int.ofNat 1452169834846, Int.ofNat 1879539007263, Int.negSucc 4423603741153, Int.ofNat 5004651558342, Int.negSucc 3740941973870, Int.ofNat 1083242078742, Int.ofNat 1689879731404, Int.negSucc 3254501564384,
    Int.ofNat 3310799955839, Int.negSucc 1890733201894, Int.negSucc 141154359675, Int.ofNat 1590048317673, Int.negSucc 2074692621129, Int.ofNat 1546565427322, Int.negSucc 293713436070, Int.negSucc 751266442410,
    Int.ofNat 1154065408891, Int.negSucc 1030878566671, Int.ofNat 323388865194, Int.ofNat 525093962887, Int.negSucc 772363794730, Int.ofNat 505639054595, Int.negSucc 100326128506, Int.negSucc 308146418932,
    Int.ofNat 549134336284, Int.negSucc 379691041973, Int.negSucc 115505116894, Int.ofNat 486382659721, Int.negSucc 348694762698, Int.negSucc 81864480478, Int.ofNat 307807033056, Int.negSucc 144471364925,
    Int.ofNat 40836275849, Int.ofNat 31966577297, Int.negSucc 103207890650, Int.ofNat 22348968517, Int.negSucc 33431317115, Int.ofNat 2862305093, Int.negSucc 3420529765, Int.ofNat 104318602,
    Int.negSucc 109773080, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 6373851367010, Int.ofNat 12778904841445, Int.negSucc 12602860839512, Int.ofNat 12443005312932, Int.negSucc 11986186511402, Int.ofNat 11422034073849, Int.negSucc 10420402242502, Int.ofNat 9170961100071,
    Int.negSucc 7394885372327, Int.ofNat 5341245097823, Int.negSucc 2889132591201, Int.ofNat 393836976721, Int.ofNat 2034747451207, Int.negSucc 4007825091317, Int.ofNat 5277461446262, Int.negSucc 5698147842654,
    Int.ofNat 5161494164110, Int.negSucc 4063257864023, Int.ofNat 2584848711908, Int.negSucc 1492238105846, Int.ofNat 899950610527, Int.negSucc 1177575965343, Int.ofNat 1883090167472, Int.negSucc 2544810085043,
    Int.ofNat 2563764093673, Int.negSucc 1389072836805, Int.negSucc 636839515760, Int.ofNat 3181037553628, Int.negSucc 5042781825617, Int.ofNat 5525787183914, Int.negSucc 4261763375130, Int.ofNat 1452169834846,
    Int.ofNat 1692270656856, Int.negSucc 4232705882903, Int.ofNat 5089478456811, Int.negSucc 3983552000710, Int.ofNat 1621861496410, Int.ofNat 1181716183029, Int.negSucc 3111448532427, Int.ofNat 3452115886831,
    Int.negSucc 2430525258219, Int.ofNat 469528272248, Int.ofNat 1339671820996, Int.negSucc 2097818737667, Int.ofNat 1879207256966, Int.negSucc 791116739715, Int.negSucc 529808945331, Int.ofNat 1169636137527,
    Int.negSucc 1124762409157, Int.ofNat 600394907175, Int.ofNat 232855785779, Int.negSucc 739090607840, Int.ofNat 623842847505, Int.negSucc 260334675094, Int.negSucc 61626418073, Int.ofNat 426207622859,
    Int.negSucc 596875271474, Int.ofNat 197017611579, Int.ofNat 420954746696, Int.negSucc 507692661288, Int.ofNat 94784910492, Int.ofNat 228905798462, Int.negSucc 210064657052, Int.ofNat 151852126230,
    Int.ofNat 10874790788, Int.negSucc 108707351704, Int.ofNat 32349680565, Int.negSucc 52162207992, Int.ofNat 5344649966, Int.negSucc 6566957508, Int.ofNat 231456898, Int.negSucc 246989430,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2816515119299, Int.negSucc 5574074494760, Int.ofNat 5205800180080, Int.negSucc 4718550444688, Int.ofNat 3909736696291, Int.negSucc 2997102729561, Int.ofNat 1777217728531, Int.negSucc 533334276475,
    Int.negSucc 914658064695, Int.ofNat 2195373496494, Int.negSucc 3453403575228, Int.ofNat 4270317644810, Int.negSucc 4794379641102, Int.ofNat 4703758886860, Int.negSucc 4237567189663, Int.ofNat 3354699163130,
    Int.negSucc 2394031363365, Int.ofNat 1608377441027, Int.negSucc 1192199469773, Int.ofNat 1388569803613, Int.negSucc 1879690511033, Int.ofNat 2582500730861, Int.negSucc 2767063804281, Int.ofNat 2251703237695,
    Int.negSucc 728729044296, Int.negSucc 1508548349875, Int.ofNat 3755438901954, Int.negSucc 5382492030132, Int.ofNat 5474762504073, Int.negSucc 4031255998152, Int.ofNat 1286960203642, Int.ofNat 1879539007263,
    Int.negSucc 4232705882903, Int.ofNat 5173801116311, Int.negSucc 4189105969678, Int.ofNat 1834258908832, Int.ofNat 850407522788, Int.negSucc 3010431459711, Int.ofNat 3601795271448, Int.negSucc 2695795288111,
    Int.ofNat 924729864173, Int.ofNat 1051859640421, Int.negSucc 2097228271992, Int.ofNat 1991563060720, Int.negSucc 1124363895346, Int.negSucc 166512760977, Int.ofNat 1070288565489, Int.negSucc 1156341141185,
    Int.ofNat 774571255323, Int.negSucc 144270765896, Int.negSucc 533881864415, Int.ofNat 770419178087, Int.negSucc 477744759194, Int.ofNat 91770818774, Int.ofNat 306513751762, Int.negSucc 619563933638,
    Int.ofNat 418168615552, Int.ofNat 191722301561, Int.negSucc 504310784683, Int.ofNat 309476985848, Int.ofNat 44157749168, Int.negSucc 241785565092, Int.ofNat 268037395775, Int.negSucc 32248153323,
    Int.negSucc 89443463118, Int.ofNat 42538830725, Int.negSucc 75792063396, Int.ofNat 9451043455, Int.negSucc 11974728652, Int.ofNat 490969178, Int.negSucc 531401501, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 627487229014, Int.negSucc 1319687089680, Int.ofNat 1513285986672, Int.negSucc 1813693008748, Int.ofNat 2215757138396, Int.negSucc 2652591113370, Int.ofNat 3130324249469, Int.negSucc 3519310496566,
    Int.ofNat 3861034191174, Int.negSucc 3967488440797, Int.ofNat 3958183098241, Int.negSucc 3629091220901, Int.ofNat 3226710866847, Int.negSucc 2594378099203, Int.ofNat 2097534954612, Int.negSucc 1642369024798,
    Int.ofNat 1559705612271, Int.negSucc 1730290070581, Int.ofNat 2181868043316, Int.negSucc 2686301493296, Int.ofNat 2869936640487, Int.negSucc 2572019711876, Int.ofNat 1386893927722, Int.ofNat 379757179282,
    Int.negSucc 2606581839237, Int.ofNat 4530028852245, Int.negSucc 5553768033009, Int.ofNat 5282433067329, Int.negSucc 3450253645070, Int.ofNat 760356979976, Int.ofNat 2240111130828, Int.negSucc 4423603741153,
    Int.ofNat 5089478456811, Int.negSucc 4189105969678, Int.ofNat 1848158078964, Int.ofNat 767989292186, Int.negSucc 2819104674755, Int.ofNat 3635656607510, Int.negSucc 2838211857090, Int.ofNat 1186906696060,
    Int.ofNat 661290057820, Int.negSucc 1962779495884, Int.ofNat 2078010222660, Int.negSucc 1351201890474, Int.ofNat 260650390692, Int.ofNat 818295064897, Int.negSucc 1239903218089, Int.ofNat 962004834644,
    Int.negSucc 428964026146, Int.negSucc 280808214282, Int.ofNat 836551148809, Int.negSucc 702766598579, Int.ofNat 193162157941, Int.ofNat 227977227953, Int.negSucc 496330988992, Int.ofNat 493200541133,
    Int.negSucc 118795882874, Int.negSucc 337049409610, Int.ofNat 487953101549, Int.negSucc 200922125405, Int.negSucc 208409492525, Int.ofNat 350021017118, Int.negSucc 98536679820, Int.negSucc 35399752237,
    Int.ofNat 49436829438, Int.negSucc 101776641076, Int.ofNat 15805786929, Int.negSucc 20729789386, Int.ofNat 996378626, Int.negSucc 1094061914, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1583528822263, Int.ofNat 3208517479123, Int.negSucc 3192300444077, Int.ofNat 3242789274852, Int.negSucc 3220897192993, Int.ofNat 3221953625737, Int.negSucc 3134192109582, Int.ofNat 3015828297515,
    Int.negSucc 2819414327677, Int.ofNat 2562380478747, Int.negSucc 2302853027579, Int.ofNat 2009403475048, Int.negSucc 1862692462958, Int.ofNat 1750529577937, Int.negSucc 1925545151822, Int.ofNat 2135619320492,
    Int.negSucc 2580863585654, Int.ofNat 2852702303117, Int.negSucc 2997998823791, Int.ofNat 2619850451181, Int.negSucc 1685411482618, Int.ofNat 181383957814, Int.ofNat 1794773209327, Int.negSucc 3651695722158,
    Int.ofNat 5150822492401, Int.negSucc 5516721573405, Int.ofNat 4739352106294, Int.negSucc 2733622060135, Int.negSucc 16329887712, Int.ofNat 2640206152900, Int.negSucc 4588195280304, Int.ofNat 5004651558342,
    Int.negSucc 3983552000710, Int.ofNat 1834258908832, Int.ofNat 767989292186, Int.negSucc 2699653480494, Int.ofNat 3558759987260, Int.negSucc 3027989411046, Int.ofNat 1410808508572, Int.ofNat 355052535143,
    Int.negSucc 1752503398980, Int.ofNat 2226700752727, Int.negSucc 1602141639041, Int.ofNat 554580868001, Int.ofNat 552065570168, Int.negSucc 1300264376501, Int.ofNat 1176508830084, Int.negSucc 569704278929,
    Int.negSucc 105754654332, Int.ofNat 733841804480, Int.negSucc 820813565737, Int.ofNat 341493184175, Int.ofNat 130818512000, Int.negSucc 350545539636, Int.ofNat 473506208208, Int.negSucc 386178595311,
    Int.negSucc 85911711684, Int.ofNat 553642748410, Int.negSucc 424512031873, Int.negSucc 91816712431, Int.ofNat 356358863265, Int.negSucc 180544980962, Int.ofNat 56677619031, Int.ofNat 47610565959,
    Int.negSucc 124706185313, Int.ofNat 24947208490, Int.negSucc 34040654950, Int.ofNat 1935821330, Int.negSucc 2156864916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1070396127380, Int.negSucc 2203185073953, Int.ofNat 2113042411930, Int.negSucc 2147321746094, Int.ofNat 2033445208637, Int.negSucc 2045655529497, Int.ofNat 1927926501513, Int.negSucc 1945421587041,
    Int.ofNat 1877199984061, Int.negSucc 1958638940414, Int.ofNat 2022763585295, Int.negSucc 2228580333472, Int.ofNat 2471662000273, Int.negSucc 2763596876914, Int.ofNat 3060259310998, Int.negSucc 3171445370405,
    Int.ofNat 3128324636764, Int.negSucc 2589097913804, Int.ofNat 1729100553440, Int.negSucc 268377443767, Int.negSucc 1397379722904, Int.ofNat 3228288108033, Int.negSucc 4711187381324, Int.ofNat 5486788697003,
    Int.negSucc 5326411205640, Int.ofNat 3953970311696, Int.negSucc 1807287918990, Int.negSucc 882339887864, Int.ofNat 3267031621224, Int.negSucc 4757411597290, Int.ofNat 4998630770510, Int.negSucc 3740941973870,
    Int.ofNat 1621861496410, Int.ofNat 850407522788, Int.negSucc 2819104674755, Int.ofNat 3558759987260, Int.negSucc 3138320162791, Int.ofNat 1603810614156, Int.ofNat 277747830190, Int.negSucc 1651962964563,
    Int.ofNat 2298982248206, Int.negSucc 1834421895936, Int.ofNat 684576985388, Int.ofNat 402222582138, Int.negSucc 1214794690162, Int.ofNat 1303973155944, Int.negSucc 684042274284, Int.ofNat 7127771780,
    Int.ofNat 521538326340, Int.negSucc 791564579571, Int.ofNat 561907114595, Int.negSucc 49685760915, Int.negSucc 272633136932, Int.ofNat 454280423562, Int.negSucc 519426488041, Int.ofNat 137207319383,
    Int.ofNat 468592456951, Int.negSucc 544961886919, Int.ofNat 98451702765, Int.ofNat 262306371711, Int.negSucc 260167649167, Int.ofNat 178072762230, Int.ofNat 30260806345, Int.negSucc 136168532429,
    Int.ofNat 37042805823, Int.negSucc 52956740111, Int.ofNat 3602778587, Int.negSucc 4074078175, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1075253708474, Int.ofNat 2209523137209, Int.negSucc 2186760542612, Int.ofNat 2287622835339, Int.negSucc 2305901243614, Int.ofNat 2462218934440, Int.negSucc 2532788454851, Int.ofNat 2754949064909,
    Int.negSucc 2878892417854, Int.ofNat 3144634883680, Int.negSucc 3274642042586, Int.ofNat 3478525560433, Int.negSucc 3467742093285, Int.ofNat 3380491361483, Int.negSucc 2974298420798, Int.ofNat 2298976102330,
    Int.negSucc 1270581808303, Int.negSucc 110360461568, Int.ofNat 1643442116283, Int.negSucc 3304006914526, Int.ofNat 4608586510622, Int.negSucc 5499429170905, Int.ofNat 5490501445824, Int.negSucc 4614654751521,
    Int.ofNat 2851594914440, Int.negSucc 449184040630, Int.negSucc 1957077400789, Int.ofNat 4032137326818, Int.negSucc 4998564942688, Int.ofNat 4789777510634, Int.negSucc 3368431732199, Int.ofNat 1083242078742,
    Int.ofNat 1181716183029, Int.negSucc 3010431459711, Int.ofNat 3635656607510, Int.negSucc 3027989411046, Int.ofNat 1603810614156, Int.ofNat 295752419962, Int.negSucc 1673608566004, Int.ofNat 2220807382543,
    Int.negSucc 1916716437216, Int.ofNat 809174180497, Int.ofNat 314982199308, Int.negSucc 1035590767343, Int.ofNat 1289861494191, Int.negSucc 875662443798, Int.ofNat 161586355522, Int.ofNat 353719159846,
    Int.negSucc 704773917846, Int.ofNat 763500506056, Int.negSucc 286660816305, Int.negSucc 247594052196, Int.ofNat 479718178178, Int.negSucc 518178759257, Int.ofNat 262124138755, Int.ofNat 260524714138,
    Int.negSucc 524449058593, Int.ofNat 319869640503, Int.ofNat 76551025207, Int.negSucc 310635300051, Int.ofNat 305818697576, Int.negSucc 9144580987, Int.negSucc 125785068190, Int.ofNat 51485994232,
    Int.negSucc 77899552134, Int.ofNat 6426578021, Int.negSucc 7377384803, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1761055172466, Int.negSucc 3544550723510, Int.ofNat 3557886827330, Int.negSucc 3616723725121, Int.ofNat 3648459125325, Int.negSucc 3724620892650, Int.ofNat 3733095639406, Int.negSucc 3774828248630,
    Int.ofNat 3679496895876, Int.negSucc 3585609619866, Int.ofNat 3258159089280, Int.negSucc 2878098685826, Int.ofNat 2169389886845, Int.negSucc 1359180270604, Int.ofNat 201968983238, Int.ofNat 1031055607082,
    Int.negSucc 2443266167252, Int.ofNat 3753189451474, Int.negSucc 4835617155416, Int.ofNat 5505851113629, Int.negSucc 5458910897207, Int.ofNat 4782138231959, Int.negSucc 3223157675995, Int.ofNat 1241591233472,
    Int.ofNat 1095356140315, Int.negSucc 3162864714843, Int.ofNat 4569977103918, Int.negSucc 5050304297133, Int.ofNat 4268199006981, Int.negSucc 2677586466667, Int.ofNat 427237071176, Int.ofNat 1689879731404,
    Int.negSucc 3111448532427, Int.ofNat 3601795271448, Int.negSucc 2838211857090, Int.ofNat 1410808508572, Int.ofNat 277747830190, Int.negSucc 1673608566004, Int.ofNat 2152143451650, Int.negSucc 1882603765456,
    Int.ofNat 993221536314, Int.ofNat 179550044341, Int.negSucc 940573087709, Int.ofNat 1241072207967, Int.negSucc 1080309509000, Int.ofNat 376280264149, Int.ofNat 304808146039, Int.negSucc 674900528531,
    Int.ofNat 837411447376, Int.negSucc 475846523305, Int.negSucc 186302858511, Int.ofNat 506314686062, Int.negSucc 465164563109, Int.ofNat 302375150758, Int.ofNat 14129595582, Int.negSucc 391941922469,
    Int.ofNat 507802497585, Int.negSucc 154839025504, Int.negSucc 303766966209, Int.ofNat 406084403536, Int.negSucc 74248372411, Int.negSucc 83719685857, Int.ofNat 66443568976, Int.negSucc 108045292841,
    Int.ofNat 10992830826, Int.negSucc 12813352553, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1811705789067, Int.ofNat 3569029468299, Int.negSucc 3558047573220, Int.ofNat 3434871943278, Int.negSucc 3330924335139, Int.ofNat 3105456441452, Int.negSucc 2850768376061, Int.ofNat 2463984457176,
    Int.negSucc 1980103931223, Int.ofNat 1365653033609, Int.negSucc 586100493232, Int.negSucc 282677138889, Int.ofNat 1342166221581, Int.negSucc 2370431279829, Int.ofNat 3513484675781, Int.negSucc 4402286278912,
    Int.ofNat 5194486072126, Int.negSucc 5457968552758, Int.ofNat 5343505625279, Int.negSucc 4550594398107, Int.ofNat 3233532035450, Int.negSucc 1453780484904, Int.negSucc 624988824290, Int.ofNat 2520281118906,
    Int.negSucc 4122127003727, Int.ofNat 4832239824044, Int.negSucc 4715642944135, Int.ofNat 3607412597796, Int.negSucc 1778447887056, Int.negSucc 243207094902, Int.ofNat 2163692118690, Int.negSucc 3254501564384,
    Int.ofNat 3452115886831, Int.negSucc 2695795288111, Int.ofNat 1186906696060, Int.ofNat 355052535143, Int.negSucc 1651962964563, Int.ofNat 2220807382543, Int.negSucc 1882603765456, Int.ofNat 1091601413754,
    Int.ofNat 42329682092, Int.negSucc 983123275914, Int.ofNat 1275407014017, Int.negSucc 1159078767553, Int.ofNat 542995724530, Int.ofNat 293992464901, Int.negSucc 706780386257, Int.ofNat 784334594970,
    Int.negSucc 547189497043, Int.negSucc 30400384224, Int.ofNat 459781702814, Int.negSucc 455373361505, Int.ofNat 330685440840, Int.negSucc 174533890761, Int.negSucc 226469357219, Int.ofNat 601607810068,
    Int.negSucc 363557807081, Int.negSucc 221176668693, Int.ofNat 444052582165, Int.negSucc 162809765063, Int.negSucc 4390559039, Int.ofNat 78499579221, Int.negSucc 140694311180, Int.ofNat 18039517252,
    Int.negSucc 21355587588, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 552878996539, Int.negSucc 995354531804, Int.ofNat 941815089427, Int.negSucc 664121630071, Int.ofNat 436657982524, Int.ofNat 20595588156, Int.negSucc 436472258387, Int.ofNat 1076016515467,
    Int.negSucc 1674868794012, Int.ofNat 2455071944760, Int.negSucc 3170328583465, Int.ofNat 3958483303060, Int.negSucc 4615811071211, Int.ofNat 5154775091994, Int.negSucc 5458198514206, Int.ofNat 5401659237579,
    Int.negSucc 5016491709753, Int.ofNat 4095057838119, Int.negSucc 2869639820338, Int.ofNat 1174852692401, Int.ofNat 579876233538, Int.negSucc 2383686221843, Int.ofNat 3821769712578, Int.negSucc 4688338722964,
    Int.ofNat 4852289036165, Int.negSucc 4088749581880, Int.ofNat 2732736264545, Int.negSucc 807689214685, Int.negSucc 1095164136421, Int.ofNat 2623912161751, Int.negSucc 3487445739149, Int.ofNat 3310799955839,
    Int.negSucc 2430525258219, Int.ofNat 924729864173, Int.ofNat 661290057820, Int.negSucc 1752503398980, Int.ofNat 2298982248206, Int.negSucc 1916716437216, Int.ofNat 993221536314, Int.ofNat 42329682092,
    Int.negSucc 1029635036112, Int.ofNat 1352477262514, Int.negSucc 1103960329945, Int.ofNat 576792201223, Int.ofNat 207639992494, Int.negSucc 706859031866, Int.ofNat 720532995446, Int.negSucc 542474045991,
    Int.ofNat 175439276780, Int.ofNat 325620350050, Int.negSucc 517781780790, Int.ofNat 407594015141, Int.negSucc 254534960051, Int.negSucc 107606681776, Int.ofNat 574676379514, Int.negSucc 489150096008,
    Int.negSucc 65208121552, Int.ofNat 397736503980, Int.negSucc 264520255147, Int.ofNat 109655886468, Int.ofNat 82602701373, Int.negSucc 170864707718, Int.ofNat 28412239673, Int.negSucc 34168940142,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1454967104557, Int.negSucc 2988686677737, Int.ofNat 3066610461422, Int.negSucc 3300556148757, Int.ofNat 3516247847140, Int.negSucc 3879585485840, Int.ofNat 4185371139351, Int.negSucc 4612567174968,
    Int.ofNat 4915173215236, Int.negSucc 5280834919513, Int.ofNat 5427544939967, Int.negSucc 5538977094329, Int.ofNat 5329805518030, Int.negSucc 4962392642890, Int.ofNat 4218867948881, Int.negSucc 3224401467037,
    Int.ofNat 1927982573475, Int.negSucc 406552342371, Int.negSucc 1145839142983, Int.ofNat 2711544662685, Int.negSucc 3883545793039, Int.ofNat 4721254713267, Int.negSucc 4815266099055, Int.ofNat 4312488638187,
    Int.negSucc 3122811768587, Int.ofNat 1440955389453, Int.ofNat 332142236165, Int.negSucc 2063550959191, Int.ofNat 3123839793567, Int.negSucc 3542905857287, Int.ofNat 3079542510808, Int.negSucc 1890733201894,
    Int.ofNat 469528272248, Int.ofNat 1051859640421, Int.negSucc 1962779495884, Int.ofNat 2226700752727, Int.negSucc 1834421895936, Int.ofNat 809174180497, Int.ofNat 179550044341, Int.negSucc 983123275914,
    Int.ofNat 1352477262514, Int.negSucc 1055635757702, Int.ofNat 536659336597, Int.ofNat 61014555646, Int.negSucc 623959941915, Int.ofNat 749897356414, Int.negSucc 563836920279, Int.ofNat 320425047170,
    Int.ofNat 176222499658, Int.negSucc 596295125099, Int.ofNat 525360634887, Int.negSucc 248905266808, Int.negSucc 65622787557, Int.ofNat 451285988156, Int.negSucc 509094108502, Int.ofNat 136237263838,
    Int.ofNat 269932621481, Int.negSucc 361044832620, Int.ofNat 245376294226, Int.ofNat 72527832578, Int.negSucc 191404288497, Int.ofNat 42964850237, Int.negSucc 52503493388, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2711409243555, Int.ofNat 5428371812847, Int.negSucc 5451509066481, Int.ofNat 5480922641406, Int.negSucc 5498392722577, Int.ofNat 5507406584281, Int.negSucc 5445180467427, Int.ofNat 5350571531371,
    Int.negSucc 5099740984808, Int.ofNat 4789209801864, Int.negSucc 4228711500208, Int.ofNat 3594181821294, Int.negSucc 2645814195461, Int.ofNat 1651048912372, Int.negSucc 368367213495, Int.negSucc 860094121862,
    Int.ofNat 2204246672204, Int.negSucc 3318276889812, Int.ofNat 4232692246736, Int.negSucc 4732830078772, Int.ofNat 4699781837230, Int.negSucc 4202759200255, Int.ofNat 3059978390839, Int.negSucc 1671354916478,
    Int.negSucc 53246930422, Int.ofNat 1577374985913, Int.negSucc 2793600669855, Int.ofNat 3431555224332, Int.negSucc 3261362380061, Int.ofNat 2561284968885, Int.negSucc 1229476443446, Int.negSucc 141154359675,
    Int.ofNat 1339671820996, Int.negSucc 2097228271992, Int.ofNat 2078010222660, Int.negSucc 1602141639041, Int.ofNat 684576985388, Int.ofNat 314982199308, Int.negSucc 940573087709, Int.ofNat 1275407014017,
    Int.negSucc 1103960329945, Int.ofNat 536659336597, Int.negSucc 13896928819, Int.negSucc 529844785265, Int.ofNat 849553511391, Int.negSucc 652080278820, Int.ofNat 337742458946, Int.ofNat 103109703315,
    Int.negSucc 607592537032, Int.ofNat 617756340752, Int.negSucc 232922096992, Int.negSucc 67510304863, Int.ofNat 297538914055, Int.negSucc 450669401752, Int.ofNat 335472718457, Int.ofNat 91578920889,
    Int.negSucc 429289656459, Int.ofNat 380073180867, Int.ofNat 41970766802, Int.negSucc 193869603220, Int.ofNat 62401330107, Int.negSucc 77505156907, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2143209306109, Int.negSucc 4193691011286, Int.ofNat 4170177861165, Int.negSucc 3956927334098, Int.ofNat 3794329247330, Int.negSucc 3432602542579, Int.ofNat 3087525768977, Int.negSucc 2539930279251,
    Int.ofNat 1968024135324, Int.negSucc 1216030658047, Int.ofNat 408427421575, Int.ofNat 504812614702, Int.negSucc 1471159663198, Int.ofNat 2395512991156, Int.negSucc 3314561153822, Int.ofNat 3978917412920,
    Int.negSucc 4524747192394, Int.ofNat 4604901430003, Int.negSucc 4446463250555, Int.ofNat 3744058494302, Int.negSucc 2770396948155, Int.ofNat 1441647820485, Int.ofNat 17414806337, Int.negSucc 1372531513680,
    Int.ofNat 2562465560598, Int.negSucc 3162838892795, Int.ofNat 3327356467457, Int.negSucc 2791180286177, Int.ofNat 1818434410396, Int.negSucc 600174500809, Int.negSucc 703872549176, Int.ofNat 1590048317673,
    Int.negSucc 2097818737667, Int.ofNat 1991563060720, Int.negSucc 1351201890474, Int.ofNat 554580868001, Int.ofNat 402222582138, Int.negSucc 1035590767343, Int.ofNat 1241072207967, Int.negSucc 1159078767553,
    Int.ofNat 576792201223, Int.ofNat 61014555646, Int.negSucc 529844785265, Int.ofNat 904384753061, Int.negSucc 740639276672, Int.ofNat 272207040798, Int.ofNat 125684367758, Int.negSucc 524342396044,
    Int.ofNat 626538307415, Int.negSucc 275149033636, Int.negSucc 50263347429, Int.ofNat 187944977583, Int.negSucc 375097442737, Int.ofNat 481346738815, Int.negSucc 87345413114, Int.negSucc 447763095189,
    Int.ofNat 486303316465, Int.negSucc 13800310216, Int.negSucc 170237445975, Int.ofNat 87071623405, Int.negSucc 109949176078, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 264054049827, Int.ofNat 430019517545, Int.negSucc 361090006948, Int.ofNat 93759176445, Int.ofNat 138098786259, Int.negSucc 571103329556, Int.ofNat 952304086420, Int.negSucc 1526367075353,
    Int.ofNat 2016219479161, Int.negSucc 2662196719381, Int.ofNat 3170914572616, Int.negSucc 3753294964639, Int.ofNat 4129195486831, Int.negSucc 4446356018152, Int.ofNat 4494946367639, Int.negSucc 4329294099102,
    Int.ofNat 3886578718112, Int.negSucc 3120264566338, Int.ofNat 2176234122564, Int.negSucc 939627394394, Int.negSucc 250401111477, Int.ofNat 1505617249422, Int.negSucc 2440463035031, Int.ofNat 3086783450183,
    Int.negSucc 3260880984668, Int.ofNat 2892987345710, Int.negSucc 2178934512757, Int.ofNat 1028457133458, Int.ofNat 103396504610, Int.negSucc 1178687419447, Int.ofNat 1909842929713, Int.negSucc 2074692621129,
    Int.ofNat 1879207256966, Int.negSucc 1124363895346, Int.ofNat 260650390692, Int.ofNat 552065570168, Int.negSucc 1214794690162, Int.ofNat 1289861494191, Int.negSucc 1080309509000, Int.ofNat 542995724530,
    Int.ofNat 207639992494, Int.negSucc 623959941915, Int.ofNat 849553511391, Int.negSucc 740639276672, Int.ofNat 231743474407, Int.ofNat 175740092524, Int.negSucc 406858101581, Int.ofNat 561337775768,
    Int.negSucc 384356816541, Int.ofNat 23828357929, Int.ofNat 165338752656, Int.negSucc 341390032279, Int.ofNat 540159601227, Int.negSucc 217210207907, Int.negSucc 404374001212, Int.ofNat 540067927651,
    Int.negSucc 96068232283, Int.negSucc 115211955710, Int.ofNat 116755131384, Int.negSucc 149930694652, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1561056896935, Int.ofNat 3155105067811, Int.negSucc 3227549643037, Int.ofNat 3364508299620, Int.negSucc 3519158318690, Int.ofNat 3732404098841, Int.negSucc 3917741700202, Int.ofNat 4147537903687,
    Int.negSucc 4279038906830, Int.ofNat 4429145354397, Int.negSucc 4392404857556, Int.ofNat 4337936271563, Int.negSucc 4012383526082, Int.ofNat 3633439049274, Int.negSucc 2946652265376, Int.ofNat 2194372307643,
    Int.negSucc 1199915977293, Int.ofNat 178127182701, Int.ofNat 883983169751, Int.negSucc 1875517837162, Int.ofNat 2609141268239, Int.negSucc 3147053352674, Int.ofNat 3179747207859, Int.negSucc 2942026721683,
    Int.ofNat 2207172702399, Int.negSucc 1258613102231, Int.ofNat 171997646722, Int.ofNat 928173964348, Int.negSucc 1649935601312, Int.ofNat 2140640764863, Int.negSucc 2018013511644, Int.ofNat 1546565427322,
    Int.negSucc 791116739715, Int.negSucc 166512760977, Int.ofNat 818295064897, Int.negSucc 1300264376501, Int.ofNat 1303973155944, Int.negSucc 875662443798, Int.ofNat 376280264149, Int.ofNat 293992464901,
    Int.negSucc 706859031866, Int.ofNat 749897356414, Int.negSucc 652080278820, Int.ofNat 272207040798, Int.ofNat 175740092524, Int.negSucc 352203389056, Int.ofNat 494516934338, Int.negSucc 503277363241,
    Int.ofNat 133821341062, Int.ofNat 218455150950, Int.negSucc 371655530813, Int.ofNat 511319827331, Int.negSucc 270022206730, Int.negSucc 302794365097, Int.ofNat 529696030674, Int.negSucc 201118480046,
    Int.negSucc 28559449033, Int.ofNat 150484391562, Int.negSucc 196575799654, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2182901808557, Int.negSucc 4314593694988, Int.ofNat 4350482708760, Int.negSucc 4280370958343, Int.ofNat 4276926527492, Int.negSucc 4158353763160, Int.ofNat 4065807622767, Int.negSucc 3848991975104,
    Int.ofNat 3600261389407, Int.negSucc 3229026473016, Int.ofNat 2760473699861, Int.negSucc 2198662244970, Int.ofNat 1487330903248, Int.negSucc 757286269557, Int.negSucc 130625301889, Int.ofNat 910914765148,
    Int.negSucc 1784110695786, Int.ofNat 2395939058192, Int.negSucc 2957878427095, Int.ofNat 3146273365182, Int.negSucc 3111356021378, Int.ofNat 2728344262893, Int.negSucc 2021090380730, Int.ofNat 1183920287325,
    Int.negSucc 104480448196, Int.negSucc 770327754506, Int.ofNat 1605889256322, Int.negSucc 2008098279933, Int.ofNat 2052003862581, Int.negSucc 1749842797549, Int.ofNat 1018729923402, Int.negSucc 293713436070,
    Int.negSucc 529808945331, Int.ofNat 1070288565489, Int.negSucc 1239903218089, Int.ofNat 1176508830084, Int.negSucc 684042274284, Int.ofNat 161586355522, Int.ofNat 304808146039, Int.negSucc 706780386257,
    Int.ofNat 720532995446, Int.negSucc 563836920279, Int.ofNat 337742458946, Int.ofNat 125684367758, Int.negSucc 406858101581, Int.ofNat 494516934338, Int.negSucc 554647858935, Int.ofNat 215990931142,
    Int.ofNat 292267415513, Int.negSucc 440385095834, Int.ofNat 428916961399, Int.negSucc 251713569853, Int.negSucc 164362296066, Int.ofNat 461795842718, Int.negSucc 319644097003, Int.ofNat 83313444254,
    Int.ofNat 186469789544, Int.negSucc 247856443043, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1272442577700, Int.ofNat 2450343283483, Int.negSucc 2440426700210, Int.ofNat 2236646853518, Int.negSucc 2115960574090, Int.ofNat 1790110175375, Int.negSucc 1545967991773, Int.ofNat 1088234084458,
    Int.negSucc 714237269819, Int.ofNat 136897163389, Int.ofNat 347270591453, Int.negSucc 986115423366, Int.ofNat 1512891046334, Int.negSucc 2091636753521, Int.ofNat 2534579705800, Int.negSucc 2876316233640,
    Int.ofNat 3069528865208, Int.negSucc 2997950207898, Int.ofNat 2801504176503, Int.negSucc 2247095170690, Int.ofNat 1647904332975, Int.negSucc 758852425540, Int.negSucc 49502922874, Int.ofNat 891193143384,
    Int.negSucc 1538469377778, Int.ofNat 1888467154084, Int.negSucc 2017904052108, Int.ofNat 1688221071308, Int.negSucc 1225658737395, Int.ofNat 501654516509, Int.ofNat 214718175956, Int.negSucc 751266442410,
    Int.ofNat 1169636137527, Int.negSucc 1156341141185, Int.ofNat 962004834644, Int.negSucc 569704278929, Int.ofNat 7127771780, Int.ofNat 353719159846, Int.negSucc 674900528531, Int.ofNat 784334594970,
    Int.negSucc 542474045991, Int.ofNat 320425047170, Int.ofNat 103109703315, Int.negSucc 524342396044, Int.ofNat 561337775768, Int.negSucc 503277363241, Int.ofNat 215990931142, Int.ofNat 325618437283,
    Int.negSucc 495205684789, Int.ofNat 346738398108, Int.negSucc 198077726910, Int.negSucc 23794797049, Int.ofNat 361159196699, Int.negSucc 437567248929, Int.ofNat 207285098648, Int.ofNat 222176770521,
    Int.negSucc 300591856456, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 284457544052, Int.ofNat 594953698970, Int.negSucc 671383395426, Int.ofNat 802931684204, Int.negSucc 969879440685, Int.ofNat 1199576510620, Int.negSucc 1432221756076, Int.ofNat 1735485729439,
    Int.negSucc 1988843021875, Int.ofNat 2314403469190, Int.negSucc 2517685457891, Int.ofNat 2781716062246, Int.negSucc 2842627639860, Int.ofNat 2936511191591, Int.negSucc 2764906413718, Int.ofNat 2587088797958,
    Int.negSucc 2141410495168, Int.ofNat 1654929624715, Int.negSucc 997312496608, Int.ofNat 292631646981, Int.ofNat 386014429724, Int.negSucc 1070614833531, Int.ofNat 1504006971063, Int.negSucc 1858750294436,
    Int.ofNat 1848514489422, Int.negSucc 1671664942247, Int.ofNat 1243905952843, Int.negSucc 629004583950, Int.ofNat 60267145597, Int.ofNat 584561165468, Int.negSucc 944179578905, Int.ofNat 1154065408891,
    Int.negSucc 1124762409157, Int.ofNat 774571255323, Int.negSucc 428964026146, Int.negSucc 105754654332, Int.ofNat 521538326340, Int.negSucc 704773917846, Int.ofNat 837411447376, Int.negSucc 547189497043,
    Int.ofNat 175439276780, Int.ofNat 176222499658, Int.negSucc 607592537032, Int.ofNat 626538307415, Int.negSucc 384356816541, Int.ofNat 133821341062, Int.ofNat 292267415513, Int.negSucc 495205684789,
    Int.ofNat 312947377155, Int.negSucc 155384809705, Int.ofNat 80615757950, Int.ofNat 263661634257, Int.negSucc 538348935265, Int.ofNat 325341453881, Int.ofNat 254577549555, Int.negSucc 350690499199,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1257234675745, Int.negSucc 2468135467935, Int.ofNat 2551044945394, Int.negSucc 2539289870627, Int.ofNat 2643777342901, Int.negSucc 2648376052377, Int.ofNat 2741305758776, Int.negSucc 2728597452444,
    Int.ofNat 2759269168689, Int.negSucc 2683595828695, Int.ofNat 2590371038121, Int.negSucc 2404044944686, Int.ofNat 2132071563714, Int.negSucc 1804666072383, Int.ofNat 1336560070488, Int.negSucc 881129294281,
    Int.ofNat 273051345477, Int.ofNat 232444140977, Int.negSucc 831290430785, Int.ofNat 1247625485309, Int.negSucc 1623887220255, Int.ofNat 1796559097520, Int.negSucc 1769071201212, Int.ofNat 1610165355612,
    Int.negSucc 1164298673401, Int.ofNat 727618763851, Int.negSucc 92992621407, Int.negSucc 416025697128, Int.ofNat 854739690181, Int.negSucc 1160877993013, Int.ofNat 1125924965432, Int.negSucc 1030878566671,
    Int.ofNat 600394907175, Int.negSucc 144270765896, Int.negSucc 280808214282, Int.ofNat 733841804480, Int.negSucc 791564579571, Int.ofNat 763500506056, Int.negSucc 475846523305, Int.negSucc 30400384224,
    Int.ofNat 325620350050, Int.negSucc 596295125099, Int.ofNat 617756340752, Int.negSucc 275149033636, Int.ofNat 23828357929, Int.ofNat 218455150950, Int.negSucc 440385095834, Int.ofNat 346738398108,
    Int.negSucc 155384809705, Int.ofNat 119148240520, Int.ofNat 204206859293, Int.negSucc 606349802429, Int.ofNat 418094414813, Int.ofNat 280554850530, Int.negSucc 393632192978, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1223356684616, Int.ofNat 2387157800232, Int.negSucc 2414666261378, Int.ofNat 2317560843484, Int.negSucc 2306185167134, Int.ofNat 2155354986196, Int.negSucc 2087363189954, Int.ofNat 1861229598824,
    Int.negSucc 1713208076414, Int.ofNat 1394846980544, Int.negSucc 1147886126242, Int.ofNat 740200221705, Int.negSucc 395163911292, Int.negSucc 61955205953, Int.ofNat 467472309639, Int.negSucc 887039703742,
    Int.ofNat 1268908150311, Int.negSucc 1528173142162, Int.ofNat 1766236718517, Int.negSucc 1751433757439, Int.ofNat 1730901779641, Int.negSucc 1409377455765, Int.ofNat 1088857273177, Int.negSucc 570321865620,
    Int.ofNat 46648531244, Int.ofNat 428094919659, Int.negSucc 911423992849, Int.ofNat 1090954055599, Int.negSucc 1243224372201, Int.ofNat 1042770768479, Int.negSucc 731847182547, Int.ofNat 323388865194,
    Int.ofNat 232855785779, Int.negSucc 533881864415, Int.ofNat 836551148809, Int.negSucc 820813565737, Int.ofNat 561907114595, Int.negSucc 286660816305, Int.negSucc 186302858511, Int.ofNat 459781702814,
    Int.negSucc 517781780790, Int.ofNat 525360634887, Int.negSucc 232922096992, Int.negSucc 50263347429, Int.ofNat 165338752656, Int.negSucc 371655530813, Int.ofNat 428916961399, Int.negSucc 198077726910,
    Int.ofNat 80615757950, Int.ofNat 204206859293, Int.negSucc 630372324140, Int.ofNat 469161442502, Int.ofNat 297388141562, Int.negSucc 425122768417, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 437804743527, Int.negSucc 865780075155, Int.ofNat 811121026694, Int.negSucc 731271633223, Int.ofNat 616204126808, Int.negSucc 460156280580, Int.ofNat 290260864006, Int.negSucc 56060927161,
    Int.negSucc 155622195559, Int.ofNat 457081672260, Int.negSucc 682862756073, Int.ofNat 1017419668722, Int.negSucc 1210242718196, Int.ofNat 1513165546586, Int.negSucc 1610170278758, Int.ofNat 1790323507957,
    Int.negSucc 1730490649584, Int.ofNat 1695175223936, Int.negSucc 1451458806556, Int.ofNat 1154638804057, Int.negSucc 768746466068, Int.ofNat 267881701177, Int.ofNat 137873321843, Int.negSucc 655505822503,
    Int.ofNat 915736295933, Int.negSucc 1188526284336, Int.ofNat 1181736486168, Int.negSucc 1030470844077, Int.ofNat 768698106038, Int.negSucc 279193183263, Int.negSucc 73044873376, Int.ofNat 525093962887,
    Int.negSucc 739090607840, Int.ofNat 770419178087, Int.negSucc 702766598579, Int.ofNat 341493184175, Int.negSucc 49685760915, Int.negSucc 247594052196, Int.ofNat 506314686062, Int.negSucc 455373361505,
    Int.ofNat 407594015141, Int.negSucc 248905266808, Int.negSucc 67510304863, Int.ofNat 187944977583, Int.negSucc 341390032279, Int.ofNat 511319827331, Int.negSucc 251713569853, Int.negSucc 23794797049,
    Int.ofNat 263661634257, Int.negSucc 606349802429, Int.ofNat 469161442502, Int.ofNat 303219281593, Int.negSucc 441794249531, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 483780129292, Int.negSucc 901753678161, Int.ofNat 1015299007897, Int.negSucc 996026454577, Int.ofNat 1150535579057, Int.negSucc 1169266294380, Int.ofNat 1347447314105, Int.negSucc 1387346978015,
    Int.ofNat 1558075994899, Int.negSucc 1592849529036, Int.ofNat 1709837655714, Int.negSucc 1704925057227, Int.ofNat 1711756069631, Int.negSucc 1630901789697, Int.ofNat 1477119168918, Int.negSucc 1296128964548,
    Int.ofNat 965622994993, Int.negSucc 691077613080, Int.ofNat 234716862195, Int.ofNat 81109893343, Int.negSucc 530328832702, Int.ofNat 792413457735, Int.negSucc 1051722895355, Int.ofNat 1154504729100,
    Int.negSucc 1086019950150, Int.ofNat 970735307740, Int.negSucc 601392167726, Int.ofNat 310770448688, Int.ofNat 125174224279, Int.negSucc 437535850492, Int.ofNat 635440965910, Int.negSucc 772363794730,
    Int.ofNat 623842847505, Int.negSucc 477744759194, Int.ofNat 193162157941, Int.ofNat 130818512000, Int.negSucc 272633136932, Int.ofNat 479718178178, Int.negSucc 465164563109, Int.ofNat 330685440840,
    Int.negSucc 254534960051, Int.negSucc 65622787557, Int.ofNat 297538914055, Int.negSucc 375097442737, Int.ofNat 540159601227, Int.negSucc 270022206730, Int.negSucc 164362296066, Int.ofNat 361159196699,
    Int.negSucc 538348935265, Int.ofNat 418094414813, Int.ofNat 297388141562, Int.negSucc 441794249531, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 819151625131, Int.ofNat 1616634889148, Int.negSucc 1639971160106, Int.ofNat 1612828933547, Int.negSucc 1635913790639, Int.ofNat 1587725763916, Int.negSucc 1599771727493, Int.ofNat 1508609273022,
    Int.negSucc 1491388777197, Int.ofNat 1333926823633, Int.negSucc 1265655502665, Int.ofNat 1026488534511, Int.negSucc 889475225567, Int.ofNat 574617943735, Int.negSucc 366728356774, Int.ofNat 17136771683,
    Int.ofNat 235926242686, Int.negSucc 540537652856, Int.ofNat 779305100890, Int.negSucc 939170466190, Int.ofNat 1080642801350, Int.negSucc 1023189311106, Int.ofNat 993725417796, Int.negSucc 733046989864,
    Int.ofNat 517569216318, Int.negSucc 180500496894, Int.negSucc 138193231935, Int.ofNat 368842207194, Int.negSucc 621013592439, Int.ofNat 635767870693, Int.negSucc 653413310055, Int.ofNat 505639054595,
    Int.negSucc 260334675094, Int.ofNat 91770818774, Int.ofNat 227977227953, Int.negSucc 350545539636, Int.ofNat 454280423562, Int.negSucc 518178759257, Int.ofNat 302375150758, Int.negSucc 174533890761,
    Int.negSucc 107606681776, Int.ofNat 451285988156, Int.negSucc 450669401752, Int.ofNat 481346738815, Int.negSucc 217210207907, Int.negSucc 302794365097, Int.ofNat 461795842718, Int.negSucc 437567248929,
    Int.ofNat 325341453881, Int.ofNat 280554850530, Int.negSucc 425122768417, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 472784033057, Int.negSucc 990152899867, Int.ofNat 914441184485, Int.negSucc 924346260654, Int.ofNat 817918581441, Int.negSucc 786160425033, Int.ofNat 648584977877, Int.negSucc 566733211490,
    Int.ofNat 400804767694, Int.negSucc 263531356795, Int.ofNat 80414723371, Int.ofNat 107579914243, Int.negSucc 284005706299, Int.ofNat 500296983075, Int.negSucc 633345268134, Int.ofNat 833250620214,
    Int.negSucc 881673536294, Int.ofNat 1002985886024, Int.negSucc 939035310398, Int.ofNat 921683478837, Int.negSucc 752978771730, Int.ofNat 573050537338, Int.negSucc 352743666910, Int.ofNat 57275221346,
    Int.ofNat 134186888491, Int.negSucc 419481082558, Int.ofNat 518421805993, Int.negSucc 636988036745, Int.ofNat 630426373046, Int.negSucc 496749127514, Int.ofNat 405546724137, Int.negSucc 100326128506,
    Int.negSucc 61626418073, Int.ofNat 306513751762, Int.negSucc 496330988992, Int.ofNat 473506208208, Int.negSucc 519426488041, Int.ofNat 262124138755, Int.ofNat 14129595582, Int.negSucc 226469357219,
    Int.ofNat 574676379514, Int.negSucc 509094108502, Int.ofNat 335472718457, Int.negSucc 87345413114, Int.negSucc 404374001212, Int.ofNat 529696030674, Int.negSucc 319644097003, Int.ofNat 207285098648,
    Int.ofNat 254577549555, Int.negSucc 393632192978, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52549759430, Int.negSucc 64216718821, Int.ofNat 136808098643, Int.negSucc 124577921252, Int.ofNat 229594990245, Int.negSucc 241077154573, Int.ofNat 375073194398, Int.negSucc 402838062669,
    Int.ofNat 555223741993, Int.negSucc 588413442308, Int.ofNat 738345360944, Int.negSucc 762484483871, Int.ofNat 877751584174, Int.negSucc 876484851577, Int.ofNat 917521386477, Int.negSucc 876844993693,
    Int.ofNat 808782764793, Int.negSucc 722745641187, Int.ofNat 535397879328, Int.negSucc 410378198395, Int.ofNat 139333859304, Int.ofNat 5986672716, Int.negSucc 272268539638, Int.ofNat 410181270643,
    Int.negSucc 555132467467, Int.ofNat 649446924909, Int.negSucc 589938444479, Int.ofNat 592851341300, Int.negSucc 350552838921, Int.ofNat 217026455482, Int.ofNat 60148088158, Int.negSucc 308146418932,
    Int.ofNat 426207622859, Int.negSucc 619563933638, Int.ofNat 493200541133, Int.negSucc 386178595311, Int.ofNat 137207319383, Int.ofNat 260524714138, Int.negSucc 391941922469, Int.ofNat 601607810068,
    Int.negSucc 489150096008, Int.ofNat 136237263838, Int.ofNat 91578920889, Int.negSucc 447763095189, Int.ofNat 540067927651, Int.negSucc 201118480046, Int.ofNat 83313444254, Int.ofNat 222176770521,
    Int.negSucc 350690499199, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHB_4_r3_e0_M : List (List Int) := bx_LHB_4_r3_e0_p0 ++ bx_LHB_4_r3_e0_p1 ++ bx_LHB_4_r3_e0_p2 ++ bx_LHB_4_r3_e0_p3 ++ bx_LHB_4_r3_e0_p4 ++ bx_LHB_4_r3_e0_p5 ++ bx_LHB_4_r3_e0_p6
private def bx_LHB_4_r3_e0 : List (List Int) × Nat := (bx_LHB_4_r3_e0_M, 756948611889082)
private def bx_LHB_4_r3 : List (List (List Int) × Nat) := [bx_LHB_4_r3_e0]

private def bx_LHB_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 46276570 0x3409c299b0615b4835c true 0xa03d5dcfe1264de76d2c02e7eee5891cf95b004c087bdf312f0bd67200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b94d631925cb0a154749a40d31525420902f03c0e0b358c0c7bee2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb5927f368cabf98c0929adf8199ef63edcc9fa976d7404148c154c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033eb7a2ff504d6b0206526f2170e025a544a8e9494f3dcddabc459c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003964155db1096a41f6c563ed8142ee06e6931500f362411f7c923d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ccf01678b8af77fc2f13283d0532dfc41adde442db58c48f9316ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b37b658e00367a62da8cd0f635399ef792f1f348b0711293097a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d907d4b466f609927ba2b5cfc18c1b13b6be0f9401bde3783aed2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a340db5ee7405cbee66f0c21b87c29bce76fd9fa1d0986b9df88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f24a3dfe4a0177fa6bb157df80fc1fea7b877e3587d64f2ff760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000652f286cb6004faf4a50aa3449d6ac2383adfad3576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008da52aec17a29e7ab0897575cf96a9ce3f05d67b28bd61cd330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2064eb3e4b47a1becf0a32d741b7210dfa4df117f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ea7427d60cb9a67137998b6fc3a3fed4f91c05f4b31cf4c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000448427fa041b4296b1813345b6c89ac409c12d6470c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000639305e60e3a43e38f105fb1e1e9e025a47907fda211c390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086221bc6e5698f60117afb4a26408a1f036709a388b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f42f61a658b3cca77516989ca86c809904b63db8f465d7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008307ed47d5a280fa961f6f378dbd432bd2c823b90db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e38bf9138154d092884e37bfc8b3fd45aad7c75f48b9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499c6b9dcff4653e18b9139cf51a07e46b9a7a7eab8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030157793499507daffbad62f5549767ac5a4b76570a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d20cdb4a30072b4ab8f22b8b0a8abb3489b5ec220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d0b70fa027382f883b694c73392b8131cd8bff60b7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f30a7ebcccd56d700242ca5130658c68fb7edb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d434475cf035394f1b52a965984877c69b5dfe8d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edccfdae377396fcb74187f1c744107c03d33840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ffef5773b747293b142ff98ce60e3953e180c9680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019976893657111cda9577a6060199f57d25a24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cded2e3754058c677238c4a33b73508aa69bfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e88496184410497d07d8cd86dbae995738d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0abc411fe81a7bc631f48b0d39cd4c9eb5d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019159c5c51a3bd6b00490fd1d1e4b64bafa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b860f3152f2d06c85d60d07ee1a53d8b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000deba6b0203848633a21738a7309e4c3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd7cd841298b1cf7554f571bff021b848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507bc2537b76c4ef9ef3d12a611c6ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b26aaa07380aea87a3e7474093a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c6aaf6c86ed7fc640325131a3aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a1bce17bf7c8b41f90dcc92dedf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226940da96efc49d8be5427ef020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003117dd85b80add51007607c52800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df29cf40563391afa5e1947400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148afa0ab45e07f298f9fef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa6412f679d91bd6ea22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000498003d4c3b795b6eae 0x129593082166c6113de1352eb0e4033b65320fd3187eee57333480c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b199979326752ea27b6ad23f234a5c49a366755e06ec74f2c52a579000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a00b841b5f9f6e993c25d01a2532f1e7da912f9b6e89af0e996d7bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298804cc2e21f3e90ec4cbea7e97c94aa7e6b27384aa731277adccc0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003974a3005fd4389992054cbfbe99774e8b48b34e28e7e0eb0dd97c508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034973995665dfc6f2b3f8810cf4e0ba9f69f48e3c1e119fa74e463280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023e15de2eea007322eeba67ed05f5f8bc944952b20b998b4f30d60400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a9662344322b012046e172bbb5f0d9495c3191c7ad42774e1d9c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f20aa29e0cf25ab925fec57018447f0dcdb8189190ed7d7ae2d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003646977545df757c66ef33f66a8af46a2ef2f50d2505f3367e9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011057dca4f30f9d8a1d3542d48c5a210f14af78805affd80773000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033e71c42209754b8e1fe6e1ee0bdf5a3e9281bf510e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460c133861f15a2e071945066993e5dfd09b83628864c32d2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e55259a0dc0afd4a2a6ede6d3bc9a49800163bff040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb098b99c9315e047310eb5931fb9040af0f752f0738708e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069e7e844ae6a5a49e3a73b2c368e56663bbb2a98f3a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028073d98f287b714d370c25b2e0dedd2b69a6894c7ce7fb140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0e2879ca3f4118b95a55792d9f904e9f3bf2556b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005841a47396e7b732af07088606040207100e0ff823429170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689a93b87f075f2e2f0a9f05a5f503bfb99be0f177c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cc5316167f962c970e3c1f8eded978e4f591b22d79e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e11884015cac17b3b4a9a4162842f490244920140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df07b5100fb4991b3574c03b9f0f6dd36e9f67d642b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d084d0f27c87985da0a094f8b4b530af04fe9e3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc15fe71c8428d184764b269f8e2d1951fcbe8e7060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276f50b52aa62d9946b5d961ccc49b6006415b64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfed5a170a26606984157987956e5075068c5c1360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051ad4d21575d6e49af0a2a351662f86135778d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a168770083833fcb8320abbf1e2203465e0864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075125d5bda0ea48d35e9032c883a70d73ce100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005094086b5d04f0a1ef965898c02312335ea0f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741558e4b57bf835d63597050838322444ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f36a4fb4c467a7067a8769f9160c274211c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ea5434642e1cb1b0b1531bbe9a0c8bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a6c9ae174f9976adc2a6d6d58dae4949c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000236d9d161df075c1152fc1498eefa8a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2ddd2a634568e368608598cf16effe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1c6391272c5c44957f1521def4c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a9b68684d98a3557df89f3887ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aebeb5ae3b63c6e07dc2f9ab5ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b95e38869e92d6b6f013c510c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241b217fcdd05c4bab67f58c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023389bda39b35f03c670663b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a5ea25174a749bee61da400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000893cdec9129953be7b2ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a55e502c3b7c1d8e41 0xa81394ea84b23f076303accb6148e84f6d35d7c2e976d44631ab70ff2901e535d66a3981c6ce9aadba5e44b007de700 0x1557f66ce6d2f806bbf781d97284124388d40419db003702ae1ebbbaeffeb684a6204c3ab4655432e2e6d80ad6267e6f,
  BSMonomPM.mk 56 586336413 0x296585bcfc214712a7a true 0xaa4f3426c1c0db5b0179552d05450471d3fa1083d27bfe27c758ffbd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017493a5e0ddaf34f477c867c41ea2d4f7647a1f3409fc378eb5587c370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842357ac9fdbb187959501a271077e5eb74336a11cb553092846844740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00beb5ec2bc82f6cd30639f5f0e437bb3b4b6c802ac52a61418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012365aee4ed9609744e96f38b00e2f1daddd9bd975adcac9b6d6e53908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d47f6a32c89f9fbdf199a7f00121a4f74c5a9807c9f8e86c925e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014de4e7f5d9874c5bd4d6612b48d6e71230e97a3b2bc51f859c91966a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa807eaec9d017aaf23a010f6ce18e4f520b1f99614f83c1e17d76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e65cca2f774162da4cdd12d7a8a9da1ffe00d99ce3226cdeded45d9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e25c85e60e7837222d9d557285e02ad89e118a2422a314158e1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000688c21298cad610b96adb7c825aa4ea790066f3a8d59fe9f1085d36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d50400d2975d76e13f6c621dda44939d189169fe9230c0954656c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002113974e7614bd4ab66f3ad756a3dfb72695a08f66bf984add082e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a23fedd97f504dd162090c1e7c1fc4e60a198e7990dbd5f15eca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000797ed793c82db104555f2cbad677bb5f4aedd94a48f38fae3f8550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9af39e132de4b009f25dc12001d99cde41588e883c3170a69b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d2f67dc0d79bfd78451dfcd2762e1ac3c19a9eb87c84ce6c5500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1ecb0b466b3ef8cafc4cf6e0e69de06dcba0183a18dca1cf32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b84c3e1bc10c740bc968b9bdfedbd8523f04204820ea0e29b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000426b0459af04f89e1d2260d16e18d36ef11ade96c00c42a1bc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046546babdf5a226a999a06259b070b492181cf4a37a8aa09e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119314d6d70b0e58dc39989c72e1f26279fceb64bd7c4464880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058cbf33e027352fd1593548c362079cfb99bc584cc1f9a9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7b923ee6318cf725162ecbac6851150104bde878a02abc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000582ed3663e3ad720880bc40935a89fa9ab29ba4811fd5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a79b71d10e8adfd6da6f3d1c01541a0ca27de3133fb9f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045523ed0ba2c318609a443203d7e969f680b87db6b3540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001454204a63e9b7cd7be773ae0de86b76467b49e6b3031440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce90a4a80e16305710660f91dc079275b34db01ed200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221de96ef93524e10c592ee123a2f38fbe79051c0af020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021814a9492695ef8cf3a38a8dd0d9bc0fd239dd7620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d76d0cb6a84df644fea889d365e83f0c5ee899a91b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e965fc2bdcc83c2890aafdb1bc0aa55596ba48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc14f92d387507f814eba2f3ba9d6823c991ab7620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082ccfed614c08bab32d97742e7d3e324f7923a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002719ed4928af07aeefbf7851e04f463bf6a13ff70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e93dac3f8c89188e7e0aa9f3b09c9a69c057a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001891dade85b0ba7fa8272d6c38a01bc6d46c9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124f54c48ad7ec5247b2111e93c7adfd6f57b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b98df76c15fdce63123abfbe4f7575e97148c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fec0dba8ca8e8e873b129749662871fb130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe200ac819c8fd717e2b9b1765adfe0bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096744c0d866ecc8a223833d496900e6fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6500e0f34518b7e885a75dd0857464680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a46a90b15f59b6147fbbd665e99b2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000272831bab4a26bff2a54c5bc4efc664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dec2dd617c484b90759a910238f480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c3b6ef1badad29f89d23a5df402800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d668bf7fb423e6ddb597efd60c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000318c575eda4238229889f86cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b84af0fd686bca4a326bf77c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d2de5e5143f591f8bd7ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066b2e94350ccd42f9b8940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f69e928b8094502452 0x595cefd2148631de4f907823542410b26601aeeef686831f10682602600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040472037767ad48e9eaeb39c4e59a0a34b8d601ba295c4d36cf931c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7c06f67e7262d99f06afabe75ffeb41fbb8a16e22ba3af5a63fa86340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051dac8a20f798f92dda5a66479c4d0ceaa250d4f21460fa539fed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ec7357cbecfb71b6a63b229da9a02d0c5c9f229ec7aa903b18aa7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b9a9bdd55c2a605eed85d5695a1df434d9952803acbab64e603f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012597e9ad8072532e441a1a4bc1ef1ae6320bbe89d30dbaa92a1002b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a8a89b0d1b87f772fc7c67fca7e6a91de24c864542a8f302e6af4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2da7d0a9136e551eafd9d6921d4a1199744939de50dba8ae28ba7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278bd18f945f6a34f50c6b54e49c47fa138de635e5dacfbebca16900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d5818417408af46befa722916337c2578f4dbd4f7783fcbd18d254000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e16ba244e8f65946599b954fa1f2ab4084590e31fe9c2f154a28800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001076a70a13e6d7a6be964f7bad5cb23394b89d2e2aa99f8bf0261000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022fdc3010b986bb2a4aaf33851824aadf8556a50268f1def787d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341888011db9d37573494cb40616673ae6657d81760c28da86f6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a66033c82ccae59e14427f2bf7d3307c4e62c1ac7786e73db3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c72580ea43784791d065a3605ca1d97966da51e575583938c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007560db88e91c6aeff64e21d74bb9b24cf818b7387e9fb3f6b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e45a2f14637ab845afd1654a96cb0bb30d0af4af1576223da800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000233d788e4494e0592da4d0e3d529337252532d7aca04809e1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145d91d4291542469f6b4c5cd5167d414654e25f4679edb7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840e344816963bb0472f7510dab358b55682c8701666ce81e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c9f8ca6d5aa704495861a2127f582f50d6511c74f6af7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001872e526bd4f7368030cd37a5b5b0f312658eaa3409452f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141c93aa5df085fb11bd10feb814cdae5d98486474d8aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a4dfc2c8ae0be3496ea720486a6a8051608d7fc392668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2ede48a12d79b5585be92c3ac59bf62ac9fc250566c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c63330de063256e7bac81d8b9ce16a016e415db7bfdf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091216712daf3b9fca603ef4385617b472ed206a41c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a23440332298ffdba3fba796268d57f24ec3b069ae680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dd655bee6a1138e4704d256442624c90cf6d2aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c01ffffcb5fd3e3099b563820ce7cd83c17f366d21800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e5f5e83dc3ccb2b55538b061e487654b62a828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b277de99aa6b97e490ad97680b3adb566617c1558000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d88093ff888d3b2be7427dd170f0c45fb379680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804dbf3db22fa64127468e4fcf29093ec42d7d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000445dd71789f40d0539b407ce2eeb5e37fb90c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004617a440b56fcfd02ce73da6b98238ab5943f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004793791d24ddc2e821738e04ac22e064d3e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c60957f9526ba62cf7ed5a15070f4c8d1f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033752f688ae9abef8065fe67bca1803d56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083940b127e90608d59da6a8d6ef14991fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c07f95b2a4b0eadb2904ff8a9560c980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019fbaae2603b93f491d08cf01cf796810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079ad9a5019d97250c84050a0e8f208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003411e2b9bda2830542fd50c941cbbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001601eb746bc002bb8afcc20c1c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b9aebed88aed7f2a292e9c21d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202e9aa764a46756fe3b479bdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021fc46cbada449b53816b6b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f529bbbfcbd81504a8d5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c771f299902a3bfc8e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003630afdeb80715d5bfe 0xc21db69b3ee84266eb9af923d3ddd54deec764016bf5831b4437d7284a8d14bfedb4baede69444f29afceb21291ed046 0x5d6ef2e0c21770b214d6664630eb614b2a975a2e1eae1375ac2394df8b791e2d4c2b272bae9174d250c76c82b3fa955e,
  BSMonomPM.mk 56 49349775 0x1ee93b96258dbfeca65 true 0xf880d8e7f9fa995450aa509644b8772b95091e92f8c97449de2258380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002219ec72ac7f629636eab3b38d74c9ef4728d75a7c7c65cd897ed80d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9563166bdebf490e63abbfec155b18c03a0953da7801a7b359000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c18c32a3f52df866054b98b206843a13ac8526ce7ca07db8d586aa64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009042ac490929ee3f893f36a81331095afff549da36a56a55ed9350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a853ae3cf88260d530f3fee976e1465b91d230f2837fe5ce08526d5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006df381e9c6a9a04f7f85e27d3dc045f08138ef038167f0ae6607960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df6a3143f8e2a452ccdfba47a5534f567690f45c611edd26ae5421200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba4186a3b1c26bd36205d76be60bfbfd04a54fa9ce5b82a1ea6052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142f53fa1da0f0dc9b5672fe59a46a1cd1d92776310c8d47137f7c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036be1e9e89ad239c076b86835cfe3fa00f122f50fb60c7175aeb7d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d951b5a1d4c5abcf112723d20d001fcedc8baff01b65359dd622e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a543c6cd4ac419c3b1df44d53661489b438b534f16b396895f74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002acabfbb6defb88ac55b5241cdcbe27ff743c5cf5f812d3c2c1ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032df57fec1dd2f79c8990fdc93a8f3319388e24ae61e2642da2de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000948881a54aff6d444d33c4afd8a2e3774a9b2a15bdd460d43dc90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9f7e4be9ad09a790a0421da3f0d0437d3981987d33b3ec97fe4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cff014f6ad4336b799b180193cd0f5a598021c41a675968d780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0dc082d530ef9a511588cf747ca8466e250c401e45fd9d75200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1d37578cad707e55f72a1f49ce8f8345684ab4c5a0766f42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e9d055f2c1f00a46402c87b9a805ec78b119efe84c3309f9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000447e38a096a9912096414bab81ba7aa4ea3613c4719e8cb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff704789f51971d73be52917e7d71866dc57096c04bb439980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eeb93bb422fc5cb6b5b5b808c2bdb0461959235475cede800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b715ca523641ef0c6b7274303ff4cb6ddfc078a603300c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004736aa4d16f63264054068f2b5f8396024220c76c17af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085c49caa404e7ea341428e40103edacfe934ae09a7af54f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000347556d0dc5465f340b71ff37b4b2dd685dc296dac29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114c3414cd6a15899e6d2d94223395abced455d0b8302c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000305d38955ffb852c28fcefe1cf9639c3d9770918ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c950815acc1b51ff253b5a7f73572cfbc31e91938f0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000831ac18d8784c186ae036b3d7190a598d6ba2ee38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258c167145491d2e27bc1af521fc6ea235e379e84e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb637f7426193db893e3808fedddda6d5baf7f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e9ceda6189fdd16938fdbcb78016b4e97faf66ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049efd2f2934da2e7bc162f9a2b73fead3ab39f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f75e5c33f1f4b98d17d3a549fda6f045a7c86d5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084659ba9edb10ab614b548cf054ef21cf7d360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013889f20f1d0eeeb6e3fe2f24677163e096483800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4da89537cc0ae38c864824899f849f87b82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091df322fdedd88086efbb85bd63e1ce57ef440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e10464ad81c563f0f20334ce32593105b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b14f58579c2eb51e473e9f7965bb358dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000536433b7d81abd2a363ab9f2c722e2ec600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdaa06d5030e69524899c6847b5ad10b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205184d3ff1b1a090414c10470a442e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd2a5e6fe2f30d19df71c7d5d6ae300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3961c4f0a1bbed0c9628f5c732e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d170e7738f489e4d40c47ad45ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011274335ca9848719fdde7bbf3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023738956f13092c9efb2c6b01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153e1306dea3a28130d0f51c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c060b2ffa318e5df98ff3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004981cbf5b220b8690989c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7a87b775cb2af715b 0x82a9b6ba3f3fd1a1e85d9b1a3e92a3313dc80c21a8fd5571b6bcfdbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e329c05da2cb6f6092384eeaab70ea8f87cd4431df5438b1cb6e33a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e8165e098485217bd9acf4d58bbbc920f2a93de4e04c623e458b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b61599bdc27d512319831a30ad27cff16184f0a0c16a706b2009ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025ba4aaf2621d8a03093acd1415a0af7a8e4b9b52b1cc09dd0cfc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4a18e70819c8f3c26eb3e45660cfc4735231c0f40d2346a4135d6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5236cfafe6a03101132d44f63c27ada359acd6991acc33bbd732a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a116e144fffa62a88a36c87fd021ebea24a12365f5eb511cd0f8e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e292553cdabc15a072c753b2e2ae622843c8f2c88188ab7c949700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0b44636118075e93ec2885ae894c2b66d0b5927b88f12d4ad4408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ef1530a19b9d092965666c713799f8991ff13fea807b36056b5f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000514f588b14d90d91a6d2d76203f3fcbcf2f0977b8afa21acdfafb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c06322e7841e31ff49d5df0beb16f6343f6104d883051ccc7ad980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014bb85f66c8a63e47b64dce40b5fd631e1a14125821428819ed6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027a969cf28ee6da0688700a13ba437d7989528a37d19bffba56df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dabf002170899846cc548d75a74ca8621aa960756b8cf46dd080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001337d2c4487ec91dc16794798a74d15304f1a8cb0abc5ae928f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089234f0e253bf3d9a412aa6c18ede11db8528f2c0b6e52461c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000715d96da45092efb1fc9fb85010236f5b6ac856197969854e760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e83228a29af7e6d3d31f5c86743aef5f2b748f1842a24a82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208f1dd402b77902b74dd3fe6d30065c9e2a89e0abb9c69a570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f65c124567ead28d4c557d87537e5a3f26b218b07e69f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000763e26b4b7e58198853453bc8cb50aace34b5f895b62443ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134f0a273ec2772921725bbbf724989236d4706a124f91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001561eae79c453a53f991cf4195584d49fec985b087635dde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8beee32842359e2ab4a963e1e3daaa20f4aff9994480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003177308ec69a3e5a9b8d6b8df1844efb89ae721dd1ee92a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b700283fc920efb15aae3d78bd405d09f92beb7de2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b7edf7a53436581ae2eed6943244f6163c6fe25280b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c5efdae5cfe6849b9ee385ff56562b11ac8e017400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086e7678cd400e8957d1b49acb7822848c38053d5693a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003efe2090fb223f160518892db6e9325ceb38b284400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d978fff5561f28f0243ad6058bf89b5e1bec692dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c8bd554716891f21fa3879e98bd27d9ad01e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000907e568783453a975bcbed4301e1d087a4bad98b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e2a6ba0fa702140dd5a3f254182a4db8380780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000669b8f848f83274fa43df5bcab1c89315eb2182000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026a72686b4db62973aa5fa5c7717dfa9e518800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037687f63981e9514579c9bf1d1cc909c2abd420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028167640e4ff37ab25c57762a1bee3fd02d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016306d9f5cd96111baa89050e331677435dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c979ca880ba0405db3683114aef122154000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d4bf744116ce54f0641881f71af0cc76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db50dd0dc882660c62f4b8eda42094100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e7432d24e326016c565c91ae3b9d870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043ca96ffcf3abb9d7a3d69e2434f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002760788e64fc7dee950e5dcfb371440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8e339b81857add78683f1a27a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be42e917f62a0c8c761fff6ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001363cf09b95f692834448922300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172962e83513273b8c5519cd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4fa3d23c77bbc7e19ac0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d7f970fc0253f70cbaea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029563ea775cafbe6d11 0x11b5e13ded889bd183a7cba73bf82e4d6802fa3af366968046b41829cfdf9c01ff3510c5ba45fdb1d6c840fd9c5d4787 0x88a0cb47a667620a01a1709718e964e786a7f25617f9af8b4a726ec0caccc3c96a932a5e258e0ed73f01160e43b65db,
  BSMonomPM.mk 56 367588711 0x136bbf2cd68db22f98d true 0x68d2037d8ae0cf35851664bd763b9fd96e04ce6ee475add47a45aaf30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5435fdec0999482e0cf1ce950acc03a9cd5d3dd79f2b17c5fcfe6634000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515c0691a581f26023f5cd4e12b59015629d96c350c589d1d365ff3860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3d34b92edc03fd0803acd4a92d004ee2373fbac7fbf04ac0f28113b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082addae4accf731ffb27f0df7bece8e7da967fb2772f2872ec02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf2458f98a3ee2d5cc39e071a4a974a1d7c3a03475e187afa54ddcac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a7f87b79fac56f14cfefa27f796feee4046209b521889a652888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000905b174a7f30f33c3358ae826fbd5b9743b1bbf86f57b9fbd4da63bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299f1d90048ad937d9ea7421edf5bf6dca9abb9d4a35fa23069b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429eeb139b90cd1b2b739088b787eedb90a25f7a6b67df6ae55bfce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b6f72af67c44e55785fe30b1454416435fbefc57a8c4a437ef380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159dbf36d0c0772bf0e1858582b0132d9d61f00702deeb0a77c6c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000716c069d50e55d54bad28719e5151d6eebb2548713cb232a70ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000523b4497f790d3aaef28ad9a22dddc8fe1b68ba40a03044482022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059985f36671403fbb634abfc3a74f693b7136fb9dbc2a3ffe6140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebfc72c1be31cf0b047ff32e5ca3f35a5795e2d853baf3422f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a6841e25f8b0399d45b3cf9668421026959e7c2840b9a04ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209568bd75c75a5340e9a760cfe222c0cbf367787dc6fa3db4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131dd63e1a244ab0439326e955ff189ca9d841ee858bbfe3a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000382e10fae8040bbaee052489409a22fcff9e51751f2a86ba500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a138aa2cb9031331fe07fac6ccac01d54848b28a6773c7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c446d66058b9d02f21b80cab00cd04e87cf3a8c7104f6ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145b6a71c6acebd9d80cd4f91de9c7994c5574df8aef1fcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051ef42a13848e4ffa7de50443e9bd602ff4924faac12bfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003959d40ea5c2728742f817caa21c169e110afa43533c5e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045dc9c5b718610dbdd664878759e410c6ae6762fdc37900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef7ade01e4d85e2a9a400fec4a5bc79f2db6e77b92aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fda65a80416d274c5fbfdd70f2ca37848cd3fab1e7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd9edd90c3923b18a6b5f1c508dd77b7c3d55457d02c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d927edc8a86b82b87d1a6f79144b17a3aa4e789b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130a142562bf68dc3dacf195c45e98fbde3d25bfbf580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba50c138327da2b68a6a7ac78019cffefc5655a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000147fa70a267da9014d8610e98bbe9f1c3053c10d46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc3933d5cc6b46738e2c67bd3b89f8bf687c8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111ed552ba1237d4157b875fdf131bd212e6d1ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fbe38f5f0d15f84996da2b0917aeeaf77802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aeebaa0bc8db6a961c158ef50afee16b61f3a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000615145d63209ff22decfd074a068d56a8f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053a961ece153b408711baadc8b6947d08df14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528b8c19db8d231a03a6bbcfdef1ea85578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1e5d21ee0d5211dc4687b481f818c433c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa1bf961c2c26644d12e073bd10d7e440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071446bfe6dd980b229da0f747eae6f1b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012267a9d7fe7cef814c296777b181160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121c67ad2ee58a15c96bc9d57fc2628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000457ed2d93cb93d592fc2b92e3bc780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc2bcdc92d4061179b7d79f392800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098bd9787b25b76c21c4fa2d3ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e55e52531dff25d30d7d201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04c71c6abf5819c625302600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007211469dedcab8f3b42657000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fe7fc2d31d9d4a4269360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1026a9d41e450b7db 0x36fdb8613bf8b0c1ca8484739196638e65a9359a35d87049b655888de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278f2d5a77f92f3518be08f7ce279247a9e4e98f87f24bb5ccc60b52d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084f48128fac75e68c927fca6d2e1d3448c6ad3aff6f918315df5f07880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c960ca9cf52fe13f994abf6812951278421420b7669e099b51c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf0b271d4899a16f8b6e22122dbe5ec4605640601afc2fd0932e641c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002989820964918279fac36db99b660f6cebfb1722ea6a6678e5f04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6ed272e77ad99af36a323ebb80afceb6d36469df39258ce3ca03eb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001558fa296f2b71cbbf165769bb97c00139d88c81d7bb5a16dd4c9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066cfb0a2c892b460aac606b235a45497df93a60a6fa01ae5e3a06cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ef40f8cb2cb800d34d62c45b521316d16fe4594c4ea87fbf7250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278a800eb97774e78c068c1baa077c18470fd879737f587f9aa97980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c6983dc60e9cb8d7521a0a58561420f9170bfb6d7e08988bb12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aef76b068da161f77fef7e02e414467afe2bcfcee42ae6591746400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a1214ab2dc2aac8444cdfe342554a94a544fdf1d4897483164f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002405d83ff5d9d1ed3607cd557c0d70f5b4de4bbf79594c411b04c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ef6bfd61f8cf32535392a74fa7bdc9a5f4113882e281ba28f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a838b549052d803d0202bf9e0475afdfbed74f894b31a5eb42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001facdd0dabb562d2b781f6705deabeb66c03bd8dbd9701df036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0690ea1a088e625d3ea8b07212996c52d4e7d863d079d8720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abc8ed20ea6dd71f78d6e2101b9620410cfa681e273298b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010daabac93e878dfa80b9ecb5f22a491392d8e0ae9f1991d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3682b75c2c001a222edd280c3c114ab81a7852f255af70c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145858c387d5e3e582d061daf8f98d2c41c1b05e67a5ae46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ce94e367e87d9da5a43bb33ff62de0fea325f88b0fec7f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001376e97da3ae443a3b566c97c322963d13cea0db643fec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015fa8b4065c14ed35724bec3e9079fed314bf63ccd138d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed27e9337fb2ae37add89ed7cd30e769a4401634ad8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b333a946b39b1dcf8b9a409c27983abc921735b2b1ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000957cfa9d955c1978f2bb53a674fa6229a7213341f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042f161d288d39cab09ff71e9ea92fe5e42f9811cf5e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067d2ebc4e9dea157ca8289c7121fd41b4cae9404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005183527716423b41ed347ff3d065e21a9bda76a92d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c6b11b14f85401a84d28a540b52dbb8ac3e0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d6954cd3187464aca8875e1e3731cb31f361e584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fed49dcb1486b150468b4eb4883051d33cee48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a7b5ca2a62c596bf7c00e24496e831bee64cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017033114de04d8d663fec25fa692aafa311780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f67a67ee855ec6297cc8ae15549516e6809f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177af0a533d63a343704dbcef13c7aaacb3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cde29bdb91ee75d8d69d48499ed8704857a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001079644cf3257526f326ae50306e4017f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c41aa4009ec2ca1f7c6b158a3e0831d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c2f53ae656750f2543b78a4c8161f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfd552dbb98fbc01fba9e7c17eb2ab90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025ce42670e893ba010b43f4f4842980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018173bc5ff2f5dc73617e85d9537c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5605a0a5fff30ca9e72469c43800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b22168fe01b3b08927865730630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aed88178a2bf51062fddebddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e243273e9fb92b8be9494df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7f169d9d21a79ce40e3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2a25f089fb91e1155140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1c212cd41ce67c2ba 0x77784a2511d19a78f7933bcb048228e83c3860cf3fcd25715f9cf74a4b2720f9637d21f95c1c12ab3ed4eccc9f807c81 0x397f077b2cffed1e0457e2ab131f5f2e716a7fc54eb54a8e34369afc0d95533a54d4bd21866d56ff4730ae6e6796673e
]

private theorem bx_LHB_4_hne :
    (bsSlice 16 4 raw_sep_bL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LHB_4_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 16 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_4_r0) = true := by decide +kernel

private theorem bx_LHB_4_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_4_r1) = true := by decide +kernel

private theorem bx_LHB_4_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_4_r2) = true := by decide +kernel

private theorem bx_LHB_4_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_LHB_4_r3) = true := by decide +kernel

private theorem bx_LHB_4_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 16 4 raw_sep_bL_cH_2a_uvs) bx_LHB_4_pms = true := by decide +kernel

private theorem bx_LHB_4_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 425 = true := by decide +kernel

private theorem bx_LHB_4_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 398 = true := by decide +kernel

private theorem bx_LHB_4_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 351 = true := by decide +kernel

private theorem bx_LHB_4_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 371 = true := by decide +kernel

private theorem bx_LHB_4_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 363 = true := by decide +kernel

private theorem bx_LHB_4_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 352 = true := by decide +kernel

private theorem bx_LHB_4_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 341 = true := by decide +kernel

private theorem bx_LHB_4_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 348 = true := by decide +kernel

private theorem bx_LHB_4_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 367 = true := by decide +kernel

private theorem bx_LHB_4_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4.1 354 = true := by decide +kernel

private theorem bx_LHB_4_hj :
    bsCheckConv80JoinFast bx_LHB_4_pms ((bx_LHB_4_r0 ++ bx_LHB_4_r1) ++ (bx_LHB_4_r2 ++ bx_LHB_4_r3)) st_LHB_bxc4 (425 + 398) (351 + 371) (363 + 352) (341 + 348) (367 + 354) = true := by decide +kernel

theorem cert_LHB_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs)
      st_LHB_bxc4 = true :=
  cert_fStageBCxChunk_v10 false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs lit_pURev_bpH_cH_2a
    bx_LHB_4_r0 bx_LHB_4_r1 bx_LHB_4_r2 bx_LHB_4_r3 bx_LHB_4_pms st_LHB_bxc4 425 398 351 371 363 352 341 348 367 354
    eq_pURev_bpH_cH_2a bx_LHB_4_hne bx_LHB_4_hp0 bx_LHB_4_hp1 bx_LHB_4_hp2 bx_LHB_4_hp3 bx_LHB_4_hpm bx_LHB_4_hs0 bx_LHB_4_hs1 bx_LHB_4_hs2 bx_LHB_4_hs3 bx_LHB_4_hs4 bx_LHB_4_hs5 bx_LHB_4_hs6 bx_LHB_4_hs7 bx_LHB_4_hs8 bx_LHB_4_hs9 bx_LHB_4_hj

end TruthMines.UnconditionalPrimeGaps
