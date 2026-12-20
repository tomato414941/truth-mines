import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc7_p0 : List (List Int) := [
  [
    Int.negSucc 201549475430, Int.ofNat 388411223110, Int.negSucc 346650623287, Int.ofNat 284338434147, Int.negSucc 211055684965, Int.ofNat 137589503903, Int.negSucc 73688905070, Int.ofNat 26002123655,
    Int.ofNat 3136655893, Int.negSucc 15631731853, Int.ofNat 16315525067, Int.negSucc 10967056750, Int.ofNat 4462104379, Int.ofNat 296528721, Int.negSucc 2460835026, Int.ofNat 2584276463,
    Int.negSucc 1730163000, Int.ofNat 785607291, Int.negSucc 179576359, Int.negSucc 55655336, Int.ofNat 73183295, Int.negSucc 27880201, Int.negSucc 2233351, Int.ofNat 6639559,
    Int.negSucc 1126918, Int.negSucc 2043756, Int.ofNat 1251993, Int.ofNat 310057, Int.negSucc 615080, Int.ofNat 50847, Int.ofNat 328950, Int.negSucc 191646,
    Int.negSucc 97551, Int.ofNat 200135, Int.negSucc 103047, Int.negSucc 1286, Int.ofNat 29236, Int.negSucc 24705, Int.ofNat 30539, Int.negSucc 64162,
    Int.ofNat 42381, Int.ofNat 12928, Int.negSucc 67351, Int.ofNat 82958, Int.negSucc 20921, Int.negSucc 39686, Int.ofNat 50277, Int.negSucc 40770,
    Int.negSucc 13328, Int.ofNat 40256, Int.ofNat 12660, Int.ofNat 7769, Int.negSucc 17941, Int.negSucc 19084, Int.ofNat 23779, Int.ofNat 5828,
    Int.negSucc 22147, Int.negSucc 1978, Int.ofNat 5857, Int.negSucc 4541, Int.negSucc 1647, Int.ofNat 1910, Int.negSucc 177, Int.ofNat 1048,
    Int.ofNat 2450, Int.ofNat 1136, Int.ofNat 406, Int.ofNat 336, Int.negSucc 197, Int.negSucc 210, Int.negSucc 80, Int.negSucc 171,
    Int.negSucc 81, Int.negSucc 62, Int.negSucc 47, Int.negSucc 13, Int.negSucc 13, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 78884623969, Int.negSucc 150259200225, Int.ofNat 129265152850, Int.negSucc 98992127281, Int.ofNat 65215759999, Int.negSucc 33801057315, Int.ofNat 9272894291, Int.ofNat 6131792168,
    Int.negSucc 12658905901, Int.ofNat 12476597045, Int.negSucc 8633417721, Int.ofNat 3964694765, Int.negSucc 342196421, Int.negSucc 1541102536, Int.ofNat 1913194012, Int.negSucc 1434397559,
    Int.ofNat 746966484, Int.negSucc 231014851, Int.negSucc 16557015, Int.ofNat 69614937, Int.negSucc 41963559, Int.ofNat 9499860, Int.ofNat 3588458, Int.negSucc 3049698,
    Int.negSucc 93458, Int.ofNat 981695, Int.negSucc 222990, Int.negSucc 402475, Int.ofNat 379472, Int.negSucc 118096, Int.ofNat 428, Int.ofNat 7719,
    Int.negSucc 40103, Int.ofNat 132129, Int.negSucc 167450, Int.ofNat 123469, Int.negSucc 19945, Int.negSucc 82599, Int.ofNat 119518, Int.negSucc 135536,
    Int.ofNat 54246, Int.ofNat 43313, Int.negSucc 123760, Int.ofNat 150274, Int.negSucc 41564, Int.negSucc 69484, Int.ofNat 95530, Int.negSucc 85852,
    Int.negSucc 21244, Int.ofNat 81229, Int.ofNat 21727, Int.ofNat 16413, Int.negSucc 34307, Int.negSucc 39731, Int.ofNat 47498, Int.ofNat 12948,
    Int.negSucc 45086, Int.negSucc 4581, Int.ofNat 12588, Int.negSucc 8939, Int.negSucc 3929, Int.ofNat 4020, Int.negSucc 51, Int.ofNat 1884,
    Int.ofNat 4837, Int.ofNat 2384, Int.ofNat 825, Int.ofNat 547, Int.negSucc 318, Int.negSucc 402, Int.negSucc 233, Int.negSucc 279,
    Int.negSucc 190, Int.negSucc 124, Int.negSucc 82, Int.negSucc 39, Int.negSucc 18, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 387176604862, Int.negSucc 744577191440, Int.ofNat 660532292219, Int.negSucc 536854558800, Int.ofNat 394167774072, Int.negSucc 254370152524, Int.ofNat 135786877803, Int.negSucc 49527957507,
    Int.negSucc 1924735618, Int.ofNat 23611217681, Int.negSucc 25072447327, Int.ofNat 16668275524, Int.negSucc 6584870743, Int.negSucc 603357116, Int.ofNat 3732845067, Int.negSucc 3795553156,
    Int.ofNat 2467232959, Int.negSucc 1071683351, Int.ofNat 208445918, Int.ofNat 108426997, Int.negSucc 118093850, Int.ofNat 45925766, Int.ofNat 159321, Int.negSucc 8347046,
    Int.ofNat 1868777, Int.ofNat 2185318, Int.negSucc 1343354, Int.negSucc 479331, Int.ofNat 880232, Int.negSucc 283070, Int.negSucc 159272, Int.ofNat 147885,
    Int.negSucc 18381, Int.ofNat 51631, Int.negSucc 144813, Int.ofNat 158021, Int.negSucc 49499, Int.negSucc 85830, Int.ofNat 135714, Int.negSucc 140687,
    Int.ofNat 48791, Int.ofNat 46582, Int.negSucc 120245, Int.ofNat 147107, Int.negSucc 43832, Int.negSucc 65342, Int.ofNat 94108, Int.negSucc 88749,
    Int.negSucc 17693, Int.ofNat 81983, Int.ofNat 20004, Int.ofNat 15823, Int.negSucc 34591, Int.negSucc 39040, Int.ofNat 48062, Int.ofNat 12174,
    Int.negSucc 45480, Int.negSucc 4099, Int.ofNat 12778, Int.negSucc 9057, Int.negSucc 3994, Int.ofNat 4128, Int.ofNat 20, Int.ofNat 1869,
    Int.ofNat 4822, Int.ofNat 2374, Int.ofNat 819, Int.ofNat 486, Int.negSucc 295, Int.negSucc 398, Int.negSucc 256, Int.negSucc 255,
    Int.negSucc 201, Int.negSucc 122, Int.negSucc 78, Int.negSucc 42, Int.negSucc 15, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 229420696800, Int.ofNat 437941241772, Int.negSucc 379321077398, Int.ofNat 294217355329, Int.negSucc 198254885909, Int.ofNat 107621976129, Int.negSucc 35236396062, Int.negSucc 11978818313,
    Int.ofNat 33904038778, Int.negSucc 35971537623, Int.ofNat 26465688411, Int.negSucc 13492345738, Int.ofNat 2735197609, Int.ofNat 3367139739, Int.negSucc 5087307967, Int.ofNat 4121268052,
    Int.negSucc 2297847869, Int.ofNat 801425723, Int.negSucc 21027085, Int.negSucc 185533640, Int.ofNat 126361436, Int.negSucc 31821818, Int.negSucc 11286434, Int.ofNat 11217286,
    Int.negSucc 356848, Int.negSucc 3817254, Int.ofNat 1700404, Int.ofNat 787030, Int.negSucc 949420, Int.negSucc 82509, Int.ofNat 606035, Int.negSucc 283604,
    Int.negSucc 202929, Int.ofNat 348785, Int.negSucc 181059, Int.ofNat 19624, Int.ofNat 28076, Int.negSucc 40409, Int.ofNat 69563, Int.negSucc 137204,
    Int.ofNat 88810, Int.ofNat 23052, Int.negSucc 130990, Int.ofNat 167363, Int.negSucc 49730, Int.negSucc 73078, Int.ofNat 99715, Int.negSucc 87942,
    Int.negSucc 18842, Int.ofNat 82274, Int.ofNat 22106, Int.ofNat 13375, Int.negSucc 38170, Int.negSucc 34775, Int.ofNat 49627, Int.ofNat 7938,
    Int.negSucc 44934, Int.negSucc 1755, Int.ofNat 11567, Int.negSucc 9669, Int.negSucc 2860, Int.ofNat 3960, Int.negSucc 392, Int.ofNat 2249,
    Int.ofNat 4899, Int.ofNat 2152, Int.ofNat 752, Int.ofNat 620, Int.negSucc 415, Int.negSucc 414, Int.negSucc 167, Int.negSucc 333,
    Int.negSucc 161, Int.negSucc 121, Int.negSucc 90, Int.negSucc 26, Int.negSucc 24, Int.negSucc 3, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 257196362471, Int.ofNat 500230631482, Int.negSucc 459041040738, Int.ofNat 394863900450, Int.negSucc 314653415656, Int.ofNat 227862808159, Int.negSucc 145026667524, Int.ofNat 75532053404,
    Int.negSucc 25379199352, Int.negSucc 4092266305, Int.ofNat 15933861511, Int.negSucc 15935472107, Int.ofNat 10377038605, Int.negSucc 4147449246, Int.negSucc 133868478, Int.ofNat 1930026683,
    Int.negSucc 1948792740, Int.ofNat 1220204706, Int.negSucc 496567412, Int.ofNat 80302804, Int.ofNat 52658519, Int.negSucc 44490833, Int.ofNat 10180346, Int.ofNat 5254915,
    Int.negSucc 3886316, Int.negSucc 613578, Int.ofNat 1713611, Int.negSucc 473626, Int.negSucc 414475, Int.ofNat 230162, Int.ofNat 227597, Int.negSucc 265989,
    Int.negSucc 22472, Int.ofNat 253965, Int.negSucc 229726, Int.ofNat 95507, Int.ofNat 13486, Int.negSucc 68544, Int.ofNat 86818, Int.negSucc 128818,
    Int.ofNat 78534, Int.ofNat 18133, Int.negSucc 118547, Int.ofNat 165010, Int.negSucc 59630, Int.negSucc 64278, Int.ofNat 99390, Int.negSucc 95088,
    Int.negSucc 12105, Int.ofNat 84729, Int.ofNat 18556, Int.ofNat 11067, Int.negSucc 38676, Int.negSucc 32214, Int.ofNat 50294, Int.ofNat 5611,
    Int.negSucc 45107, Int.negSucc 571, Int.ofNat 11525, Int.negSucc 9801, Int.negSucc 2765, Int.ofNat 4009, Int.negSucc 260, Int.ofNat 2329,
    Int.ofNat 4832, Int.ofNat 2085, Int.ofNat 753, Int.ofNat 518, Int.negSucc 409, Int.negSucc 389, Int.negSucc 205, Int.negSucc 303,
    Int.negSucc 168, Int.negSucc 121, Int.negSucc 82, Int.negSucc 30, Int.negSucc 20, Int.negSucc 4, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 299442687536, Int.negSucc 572871687055, Int.ofNat 499661028925, Int.negSucc 392642622131, Int.ofNat 270680774567, Int.negSucc 153729914428, Int.ofNat 58248441697, Int.ofNat 6289719724,
    Int.negSucc 38725225781, Int.ofNat 45033645245, Int.negSucc 35217540652, Int.ofNat 19562078217, Int.negSucc 5671074258, Int.negSucc 2816238511, Int.ofNat 5776674813, Int.negSucc 5096732417,
    Int.ofNat 3039903341, Int.negSucc 1184749453, Int.ofNat 138726342, Int.ofNat 191399529, Int.negSucc 157502329, Int.ofNat 49874871, Int.ofNat 7782317, Int.negSucc 13254988,
    Int.ofNat 2061916, Int.ofNat 3551496, Int.negSucc 1945783, Int.negSucc 747449, Int.ofNat 1233415, Int.negSucc 323416, Int.negSucc 290358, Int.ofNat 205500,
    Int.ofNat 35846, Int.negSucc 12177, Int.negSucc 143570, Int.ofNat 201901, Int.negSucc 86007, Int.negSucc 74488, Int.ofNat 139285, Int.negSucc 147389,
    Int.ofNat 60565, Int.ofNat 30926, Int.negSucc 107996, Int.ofNat 152664, Int.negSucc 64618, Int.negSucc 50832, Int.ofNat 93153, Int.negSucc 102707,
    Int.negSucc 429, Int.ofNat 85559, Int.ofNat 12721, Int.ofNat 9963, Int.negSucc 39230, Int.negSucc 30033, Int.ofNat 51679, Int.ofNat 3004,
    Int.negSucc 45918, Int.ofNat 1027, Int.ofNat 11881, Int.negSucc 10222, Int.negSucc 2804, Int.ofNat 4287, Int.negSucc 80, Int.ofNat 2306,
    Int.ofNat 4775, Int.ofNat 2056, Int.ofNat 707, Int.ofNat 377, Int.negSucc 360, Int.negSucc 377, Int.negSucc 259, Int.negSucc 246,
    Int.negSucc 190, Int.negSucc 116, Int.negSucc 70, Int.negSucc 39, Int.negSucc 12, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 145439417423, Int.negSucc 285590673394, Int.ofNat 269748834185, Int.negSucc 243670342041, Int.ofNat 208542713606, Int.negSucc 166917122090, Int.ofNat 122713376596, Int.negSucc 80581822997,
    Int.ofNat 44816234525, Int.negSucc 18264464034, Int.ofNat 1698496262, Int.ofNat 6112845323, Int.negSucc 7712599293, Int.ofNat 5984578029, Int.negSucc 3308674925, Int.ofNat 1117626678,
    Int.ofNat 95766238, Int.negSucc 469336097, Int.ofNat 384346925, Int.negSucc 179482616, Int.ofNat 32738593, Int.ofNat 21746552, Int.negSucc 20208844, Int.ofNat 5054497,
    Int.ofNat 2999306, Int.negSucc 2808020, Int.ofNat 238740, Int.ofNat 873391, Int.negSucc 382613, Int.negSucc 330040, Int.ofNat 453787, Int.negSucc 132616,
    Int.negSucc 165039, Int.ofNat 240984, Int.negSucc 153945, Int.ofNat 78196, Int.negSucc 31469, Int.negSucc 22338, Int.ofNat 78268, Int.negSucc 147036,
    Int.ofNat 100509, Int.ofNat 5120, Int.negSucc 112836, Int.ofNat 170169, Int.negSucc 75041, Int.negSucc 52361, Int.ofNat 96200, Int.negSucc 104822,
    Int.ofNat 4246, Int.ofNat 85620, Int.ofNat 11974, Int.ofNat 5883, Int.negSucc 42941, Int.negSucc 23089, Int.ofNat 53177, Int.negSucc 3594,
    Int.negSucc 44947, Int.ofNat 4545, Int.ofNat 10343, Int.negSucc 10974, Int.negSucc 1488, Int.ofNat 4173, Int.negSucc 426, Int.ofNat 2743,
    Int.ofNat 4798, Int.ofNat 1767, Int.ofNat 635, Int.ofNat 433, Int.negSucc 461, Int.negSucc 383, Int.negSucc 196, Int.negSucc 296,
    Int.negSucc 161, Int.negSucc 112, Int.negSucc 77, Int.negSucc 27, Int.negSucc 18, Int.negSucc 4, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 289271160005, Int.ofNat 556201032286, Int.negSucc 492656005242, Int.ofNat 397820551579, Int.negSucc 286415557592, Int.ofNat 175227157833, Int.negSucc 79610111327, Int.ofNat 10115731052,
    Int.ofNat 29617120056, Int.negSucc 42880883655, Int.ofNat 37818843667, Int.negSucc 24137585027, Int.ofNat 9970874083, Int.negSucc 36635449, Int.negSucc 4511669706, Int.ofNat 4944752934,
    Int.negSucc 3382898482, Int.ofNat 1572196530, Int.negSucc 376965251, Int.negSucc 106251659, Int.ofNat 154213226, Int.negSucc 65357235, Int.negSucc 450328, Int.ofNat 14517653,
    Int.negSucc 4822354, Int.negSucc 2916027, Int.ofNat 2825957, Int.negSucc 22306, Int.negSucc 1049633, Int.ofNat 297973, Int.ofNat 490437, Int.negSucc 435318,
    Int.negSucc 47110, Int.ofNat 326145, Int.negSucc 243102, Int.ofNat 76687, Int.ofNat 6347, Int.negSucc 25869, Int.ofNat 50693, Int.negSucc 129809,
    Int.ofNat 113320, Int.negSucc 18581, Int.negSucc 100982, Int.ofNat 177141, Int.negSucc 90557, Int.negSucc 44304, Int.ofNat 96847, Int.negSucc 111165,
    Int.ofNat 13226, Int.ofNat 86426, Int.ofNat 7864, Int.ofNat 1485, Int.negSucc 44767, Int.negSucc 16059, Int.ofNat 53559, Int.negSucc 10001,
    Int.negSucc 43538, Int.ofNat 7735, Int.ofNat 8883, Int.negSucc 11436, Int.negSucc 391, Int.ofNat 4001, Int.negSucc 548, Int.ofNat 3142,
    Int.ofNat 4708, Int.ofNat 1515, Int.ofNat 586, Int.ofNat 418, Int.negSucc 539, Int.negSucc 362, Int.negSucc 170, Int.negSucc 322,
    Int.negSucc 136, Int.negSucc 112, Int.negSucc 76, Int.negSucc 19, Int.negSucc 20, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0
]
]

private def st_HH_ccc7_p1 : List (List Int) := [
  [
    Int.negSucc 74676084703, Int.ofNat 150852688712, Int.negSucc 154093842471, Int.ofNat 155814619719, Int.negSucc 152111274063, Int.ofNat 140097019361, Int.negSucc 119198127918, Int.ofNat 91556741347,
    Int.negSucc 61377596943, Int.ofNat 33502653315, Int.negSucc 11823346852, Int.negSucc 1819419717, Int.ofNat 7857726869, Int.negSucc 8376716986, Int.ofNat 6047844809, Int.negSucc 3136034108,
    Int.ofNat 956119508, Int.ofNat 136538119, Int.negSucc 398168906, Int.ofNat 269919184, Int.negSucc 86928898, Int.negSucc 11095861, Int.ofNat 26503997, Int.negSucc 9712314,
    Int.negSucc 3114710, Int.ofNat 4217448, Int.negSucc 544419, Int.negSucc 1450347, Int.ofNat 929253, Int.ofNat 90591, Int.negSucc 316612, Int.negSucc 60,
    Int.ofNat 167445, Int.ofNat 3093, Int.negSucc 204960, Int.ofNat 231750, Int.negSucc 91328, Int.negSucc 53585, Int.ofNat 105983, Int.negSucc 132306,
    Int.ofNat 85946, Int.negSucc 13967, Int.negSucc 75350, Int.ofNat 158434, Int.negSucc 102064, Int.negSucc 21708, Int.ofNat 87249, Int.negSucc 120773,
    Int.ofNat 30524, Int.ofNat 85815, Int.negSucc 1490, Int.negSucc 1511, Int.negSucc 43560, Int.negSucc 10753, Int.ofNat 52717, Int.negSucc 14681,
    Int.negSucc 42482, Int.ofNat 9919, Int.ofNat 8408, Int.negSucc 11513, Int.negSucc 251, Int.ofNat 4104, Int.negSucc 178, Int.ofNat 3200,
    Int.ofNat 4492, Int.ofNat 1422, Int.ofNat 583, Int.ofNat 186, Int.negSucc 477, Int.negSucc 315, Int.negSucc 263, Int.negSucc 237,
    Int.negSucc 162, Int.negSucc 109, Int.negSucc 57, Int.negSucc 32, Int.negSucc 10, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 314087911385, Int.negSucc 603077023104, Int.ofNat 532060609849, Int.negSucc 427099007042, Int.ofNat 305379911600, Int.negSucc 185647332807, Int.ofNat 84154387377, Int.negSucc 11296807924,
    Int.negSucc 30060455391, Int.ofNat 44052614309, Int.negSucc 39368582786, Int.ofNat 25896600988, Int.negSucc 11741694867, Int.ofNat 1581151598, Int.ofNat 3376681030, Int.negSucc 4268195577,
    Int.ofNat 3080212793, Int.negSucc 1493252519, Int.ofNat 384792808, Int.ofNat 91360872, Int.negSucc 155558586, Int.ofNat 75914740, Int.negSucc 7823618, Int.negSucc 12538430,
    Int.ofNat 6611726, Int.ofNat 1093050, Int.negSucc 2439708, Int.ofNat 461498, Int.ofNat 835542, Int.negSucc 642383, Int.ofNat 45995, Int.ofNat 155019,
    Int.negSucc 55668, Int.ofNat 16238, Int.negSucc 93220, Int.ofNat 174280, Int.negSucc 129816, Int.ofNat 7939, Int.ofNat 85367, Int.negSucc 148151,
    Int.ofNat 107557, Int.negSucc 24026, Int.negSucc 70437, Int.ofNat 156226, Int.negSucc 108335, Int.negSucc 11337, Int.ofNat 79038, Int.negSucc 121710,
    Int.ofNat 44083, Int.ofNat 80646, Int.negSucc 7392, Int.negSucc 4622, Int.negSucc 44853, Int.negSucc 2466, Int.ofNat 52168, Int.negSucc 22595,
    Int.negSucc 40093, Int.ofNat 13990, Int.ofNat 6453, Int.negSucc 12246, Int.ofNat 1117, Int.ofNat 4090, Int.negSucc 373, Int.ofNat 3561,
    Int.ofNat 4400, Int.ofNat 1148, Int.ofNat 465, Int.ofNat 172, Int.negSucc 515, Int.negSucc 329, Int.negSucc 222, Int.negSucc 252,
    Int.negSucc 150, Int.negSucc 98, Int.negSucc 59, Int.negSucc 25, Int.negSucc 11, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 16424494709, Int.ofNat 22219161707, Int.ofNat 6572999156, Int.negSucc 45207610999, Int.ofNat 82749610845, Int.negSucc 109047264701, Int.ofNat 117785119118, Int.negSucc 108144575104,
    Int.ofNat 84522288746, Int.negSucc 54508598744, Int.ofNat 26013817365, Int.negSucc 4722918133, Int.negSucc 7192769502, Int.ofNat 10829649575, Int.negSucc 9195921209, Int.ofNat 5560345447,
    Int.negSucc 2255230535, Int.ofNat 277118664, Int.ofNat 431951395, Int.negSucc 408596653, Int.ofNat 174263997, Int.negSucc 8285995, Int.negSucc 38066491, Int.ofNat 20876682,
    Int.ofNat 1318799, Int.negSucc 7165064, Int.ofNat 2665813, Int.ofNat 1499966, Int.negSucc 1662447, Int.negSucc 9783, Int.ofNat 872766, Int.negSucc 502427,
    Int.negSucc 144211, Int.ofNat 359228, Int.negSucc 189080, Int.ofNat 37668, Int.negSucc 24341, Int.ofNat 48076, Int.negSucc 5761, Int.negSucc 117520,
    Int.ofNat 146440, Int.negSucc 68436, Int.negSucc 57879, Int.ofNat 167487, Int.negSucc 124082, Int.negSucc 4312, Int.ofNat 76878, Int.negSucc 120682,
    Int.ofNat 53281, Int.ofNat 75174, Int.negSucc 11402, Int.negSucc 10408, Int.negSucc 45357, Int.ofNat 8932, Int.ofNat 48819, Int.negSucc 31956,
    Int.negSucc 34961, Int.ofNat 17997, Int.ofNat 2951, Int.negSucc 12260, Int.ofNat 3046, Int.ofNat 3487, Int.negSucc 556, Int.ofNat 4206,
    Int.ofNat 4169, Int.ofNat 735, Int.ofNat 446, Int.ofNat 188, Int.negSucc 641, Int.negSucc 290, Int.negSucc 171, Int.negSucc 304,
    Int.negSucc 107, Int.negSucc 99, Int.negSucc 62, Int.negSucc 11, Int.negSucc 17, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 287792671013, Int.ofNat 556945302729, Int.negSucc 503393459920, Int.ofNat 421824033686, Int.negSucc 322906235844, Int.ofNat 219576657782, Int.negSucc 124774706921, Int.ofNat 48856439351,
    Int.ofNat 2516310438, Int.negSucc 29221139427, Int.ofNat 35905205374, Int.negSucc 29917234105, Int.ofNat 18784636750, Int.negSucc 8189664664, Int.ofNat 1059479629, Int.ofNat 2180188214,
    Int.negSucc 2620052977, Int.ofNat 1759601436, Int.negSucc 744223747, Int.ofNat 104811088, Int.ofNat 118204064, Int.negSucc 104295186, Int.ofNat 32718993, Int.ofNat 9019588,
    Int.negSucc 13324838, Int.ofNat 3457784, Int.ofNat 2861807, Int.negSucc 2571430, Int.ofNat 129166, Int.ofNat 885685, Int.negSucc 342982, Int.negSucc 346469,
    Int.ofNat 372441, Int.ofNat 19491, Int.negSucc 271784, Int.ofNat 244369, Int.negSucc 82244, Int.negSucc 21453, Int.ofNat 41436, Int.negSucc 84928,
    Int.ofNat 101665, Int.negSucc 73896, Int.negSucc 12141, Int.ofNat 135741, Int.negSucc 136721, Int.ofNat 27070, Int.ofNat 60573, Int.negSucc 125355,
    Int.ofNat 73281, Int.ofNat 68130, Int.negSucc 23618, Int.negSucc 13183, Int.negSucc 39945, Int.ofNat 16133, Int.ofNat 42816, Int.negSucc 37359,
    Int.negSucc 30089, Int.ofNat 19757, Int.ofNat 988, Int.negSucc 11578, Int.ofNat 3566, Int.ofNat 3231, Int.negSucc 46, Int.ofNat 4351,
    Int.ofNat 3732, Int.ofNat 605, Int.ofNat 440, Int.negSucc 40, Int.negSucc 580, Int.negSucc 237, Int.negSucc 246, Int.negSucc 235,
    Int.negSucc 120, Int.negSucc 96, Int.negSucc 44, Int.negSucc 20, Int.negSucc 9, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 106825624750, Int.negSucc 196576442810, Int.ofNat 149225615189, Int.negSucc 82242573788, Int.ofNat 10319015779, Int.ofNat 51633424417, Int.negSucc 92383806431, Int.ofNat 107150090349,
    Int.negSucc 98290904924, Int.ofNat 73694363198, Int.negSucc 43546805808, Int.ofNat 16811262090, Int.ofNat 1223097228, Int.negSucc 9565046422, Int.ofNat 10458117346, Int.negSucc 7468427948,
    Int.ofNat 3732575789, Int.negSucc 1029835578, Int.negSucc 230209791, Int.ofNat 459260230, Int.negSucc 262101820, Int.ofNat 50700311, Int.ofNat 36790531, Int.negSucc 32101836,
    Int.ofNat 4941757, Int.ofNat 7591308, Int.negSucc 5000339, Int.negSucc 524266, Int.ofNat 2153557, Int.negSucc 807096, Int.negSucc 435568, Int.ofNat 419067,
    Int.ofNat 86108, Int.negSucc 225126, Int.negSucc 8058, Int.ofNat 233106, Int.negSucc 208249, Int.ofNat 53094, Int.ofNat 54302, Int.negSucc 110043,
    Int.ofNat 100335, Int.negSucc 65896, Int.ofNat 3683, Int.ofNat 106715, Int.negSucc 130547, Int.ofNat 47194, Int.ofNat 37621, Int.negSucc 116438,
    Int.ofNat 90498, Int.ofNat 52422, Int.negSucc 32062, Int.negSucc 13601, Int.negSucc 36165, Int.ofNat 24067, Int.ofNat 36336, Int.negSucc 43855,
    Int.negSucc 24018, Int.ofNat 22196, Int.negSucc 1887, Int.negSucc 11092, Int.ofNat 4668, Int.ofNat 2975, Int.ofNat 188, Int.ofNat 4546,
    Int.ofNat 3373, Int.ofNat 382, Int.ofNat 385, Int.negSucc 178, Int.negSucc 541, Int.negSucc 216, Int.negSucc 275, Int.negSucc 191,
    Int.negSucc 129, Int.negSucc 85, Int.negSucc 35, Int.negSucc 23, Int.negSucc 3, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 220757602453, Int.negSucc 430941687662, Int.ofNat 399830569338, Int.negSucc 350250401217, Int.ofNat 286224658567, Int.negSucc 213955161818, Int.ofNat 141288982796, Int.negSucc 76328165956,
    Int.ofNat 25583346503, Int.ofNat 7601965863, Int.negSucc 23681271755, Int.ofNat 26320927148, Int.negSucc 20877338234, Int.ofNat 12597077938, Int.negSucc 5244860501, Int.ofNat 574202632,
    Int.ofNat 1375883536, Int.negSucc 1513625486, Int.ofNat 907740630, Int.negSucc 296695549, Int.negSucc 30808180, Int.ofNat 102134312, Int.negSucc 56875705, Int.ofNat 5412056,
    Int.ofNat 13390988, Int.negSucc 8643570, Int.negSucc 14460, Int.ofNat 3018063, Int.negSucc 1451938, Int.negSucc 525458, Int.ofNat 931781, Int.negSucc 332941,
    Int.negSucc 172345, Int.ofNat 219931, Int.negSucc 63603, Int.ofNat 21308, Int.negSucc 80013, Int.ofNat 113764, Int.negSucc 60087, Int.negSucc 67356,
    Int.ofNat 134237, Int.negSucc 107734, Int.ofNat 21929, Int.ofNat 101098, Int.negSucc 132643, Int.ofNat 55819, Int.ofNat 24583, Int.negSucc 100833,
    Int.ofNat 97186, Int.ofNat 35440, Int.negSucc 35641, Int.negSucc 16016, Int.negSucc 31971, Int.ofNat 34183, Int.ofNat 26908, Int.negSucc 51177,
    Int.negSucc 14962, Int.ofNat 24410, Int.negSucc 6469, Int.negSucc 10096, Int.ofNat 6676, Int.ofNat 2174, Int.ofNat 152, Int.ofNat 5078,
    Int.ofNat 2951, Int.ofNat 19, Int.ofNat 311, Int.negSucc 140, Int.negSucc 617, Int.negSucc 216, Int.negSucc 192, Int.negSucc 249,
    Int.negSucc 88, Int.negSucc 77, Int.negSucc 43, Int.negSucc 7, Int.negSucc 11, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 157083487116, Int.ofNat 294551370276, Int.negSucc 239912414042, Int.ofNat 161804077412, Int.negSucc 76178386795, Int.negSucc 686687849, Int.ofNat 56255526707, Int.negSucc 84583444306,
    Int.ofNat 87061833499, Int.negSucc 70897948371, Int.ofNat 46010045209, Int.negSucc 21593724462, Int.ofNat 3630098523, Int.ofNat 5935663464, Int.negSucc 8418143126, Int.ofNat 6729504665,
    Int.negSucc 3735418228, Int.ofNat 1268725538, Int.ofNat 44462758, Int.negSucc 401027945, Int.ofNat 285206191, Int.negSucc 88148081, Int.negSucc 19678840, Int.ofNat 34886994,
    Int.negSucc 13230904, Int.negSucc 3615243, Int.ofNat 5974031, Int.negSucc 1648863, Int.negSucc 1342723, Int.ofNat 1202367, Int.ofNat 45339, Int.negSucc 612913,
    Int.ofNat 344608, Int.ofNat 77840, Int.negSucc 205523, Int.ofNat 129965, Int.negSucc 53849, Int.ofNat 54817, Int.negSucc 65266, Int.negSucc 7609,
    Int.ofNat 96172, Int.negSucc 122160, Int.ofNat 67896, Int.ofNat 62656, Int.negSucc 130965, Int.ofNat 80164, Int.ofNat 2437, Int.negSucc 86339,
    Int.ofNat 106911, Int.ofNat 16220, Int.negSucc 42151, Int.negSucc 15910, Int.negSucc 23205, Int.ofNat 40348, Int.ofNat 14011, Int.negSucc 53959,
    Int.negSucc 5025, Int.ofNat 23588, Int.negSucc 10284, Int.negSucc 7661, Int.ofNat 7531, Int.ofNat 1216, Int.ofNat 821, Int.ofNat 5291,
    Int.ofNat 2270, Int.negSucc 185, Int.ofNat 375, Int.negSucc 310, Int.negSucc 610, Int.negSucc 129, Int.negSucc 245, Int.negSucc 214,
    Int.negSucc 74, Int.negSucc 82, Int.negSucc 28, Int.negSucc 9, Int.negSucc 8, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 148083799163, Int.ofNat 292351970513, Int.negSucc 280432894573, Int.ofNat 259355274013, Int.negSucc 228407450773, Int.ofNat 188289628751, Int.negSucc 141792382698, Int.ofNat 93668570158,
    Int.negSucc 49614691330, Int.ofNat 14698534739, Int.ofNat 8127784989, Int.negSucc 18788775245, Int.ofNat 19803890857, Int.negSucc 15135190883, Int.ofNat 8721073963, Int.negSucc 3332213359,
    Int.ofNat 140664643, Int.ofNat 1004324492, Int.negSucc 916107636, Int.ofNat 430422131, Int.negSucc 49726700, Int.negSucc 91747039, Int.ofNat 74141877, Int.negSucc 17384650,
    Int.negSucc 13087250, Int.ofNat 12700347, Int.negSucc 2126938, Int.negSucc 3428139, Int.ofNat 2397892, Int.ofNat 232998, Int.negSucc 1048671, Int.ofNat 277423,
    Int.ofNat 447594, Int.negSucc 393396, Int.negSucc 25843, Int.ofNat 253246, Int.negSucc 180117, Int.ofNat 43914, Int.negSucc 10497, Int.ofNat 6278,
    Int.ofNat 38429, Int.negSucc 97262, Int.ofNat 106639, Int.ofNat 1226, Int.negSucc 109680, Int.ofNat 106319, Int.negSucc 30705, Int.negSucc 64613,
    Int.ofNat 116199, Int.negSucc 8126, Int.negSucc 48589, Int.negSucc 11387, Int.negSucc 12311, Int.ofNat 41145, Int.ofNat 306, Int.negSucc 52217,
    Int.ofNat 3895, Int.ofNat 20683, Int.negSucc 12451, Int.negSucc 5023, Int.ofNat 7346, Int.ofNat 823, Int.ofNat 1747, Int.ofNat 5002,
    Int.ofNat 1574, Int.negSucc 135, Int.ofNat 322, Int.negSucc 561, Int.negSucc 437, Int.negSucc 120, Int.negSucc 319, Int.negSucc 118,
    Int.negSucc 106, Int.negSucc 69, Int.negSucc 12, Int.negSucc 20, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc7_p2 : List (List Int) := [
  [
    Int.ofNat 167179415390, Int.negSucc 317469568878, Int.ofNat 269720730576, Int.negSucc 199384376150, Int.ofNat 118608032742, Int.negSucc 40995801816, Int.negSucc 21388126308, Int.ofNat 60821896524,
    Int.negSucc 75579992282, Int.ofNat 69766559690, Int.negSucc 51354777861, Int.ofNat 29223688349, Int.negSucc 10387921044, Int.negSucc 1568615948, Int.ofNat 6491813837, Int.negSucc 6458992098,
    Int.ofNat 4182023768, Int.negSucc 1772962216, Int.ofNat 246550833, Int.ofNat 318018358, Int.negSucc 303059381, Int.ofNat 118723658, Int.ofNat 8962757, Int.negSucc 39063859,
    Int.ofNat 19158794, Int.ofNat 1922530, Int.negSucc 7230274, Int.ofNat 2957876, Int.ofNat 1107050, Int.negSucc 1578465, Int.ofNat 292944, Int.ofNat 445394,
    Int.negSucc 222966, Int.negSucc 185757, Int.ofNat 229829, Int.negSucc 1165, Int.negSucc 173498, Int.ofNat 166744, Int.negSucc 82108, Int.ofNat 1092,
    Int.ofNat 58632, Int.negSucc 90079, Int.ofNat 102337, Int.negSucc 29964, Int.negSucc 72466, Int.ofNat 102825, Int.negSucc 57311, Int.negSucc 24600,
    Int.ofNat 109084, Int.negSucc 38836, Int.negSucc 42835, Int.negSucc 5608, Int.negSucc 6929, Int.ofNat 42709, Int.negSucc 12314, Int.negSucc 51509,
    Int.ofNat 13949, Int.ofNat 18562, Int.negSucc 16176, Int.negSucc 2609, Int.ofNat 8542, Int.ofNat 73, Int.ofNat 1949, Int.ofNat 5062,
    Int.ofNat 1086, Int.negSucc 376, Int.ofNat 212, Int.negSucc 493, Int.negSucc 461, Int.negSucc 139, Int.negSucc 240, Int.negSucc 155,
    Int.negSucc 78, Int.negSucc 55, Int.negSucc 20, Int.negSucc 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 68495238969, Int.negSucc 142002116389, Int.ofNat 154487024747, Int.negSucc 167813237796, Int.ofNat 173915632080, Int.negSucc 166517476172, Int.ofNat 143631215619, Int.negSucc 108342374821,
    Int.ofNat 67604970262, Int.negSucc 29624356635, Int.ofNat 982123903, Int.ofNat 15307202687, Int.negSucc 20133865158, Int.ofNat 17134225996, Int.negSucc 10784983407, Int.ofNat 4689991594,
    Int.negSucc 710171780, Int.negSucc 951647067, Int.ofNat 1060251078, Int.negSucc 566283693, Int.ofNat 110317730, Int.ofNat 88984647, Int.negSucc 90348392, Int.ofNat 28150638,
    Int.ofNat 12274466, Int.negSucc 16251212, Int.ofNat 4611910, Int.ofNat 3434040, Int.negSucc 3539696, Int.ofNat 494582, Int.ofNat 1171288, Int.negSucc 814269,
    Int.negSucc 36227, Int.ofNat 289806, Int.negSucc 51639, Int.negSucc 141119, Int.ofNat 57803, Int.ofNat 117135, Int.negSucc 186632, Int.ofNat 104750,
    Int.ofNat 42403, Int.negSucc 121507, Int.ofNat 132302, Int.negSucc 54724, Int.negSucc 54265, Int.ofNat 100827, Int.negSucc 69575, Int.ofNat 8954,
    Int.ofNat 90008, Int.negSucc 60340, Int.negSucc 34182, Int.negSucc 3504, Int.ofNat 2398, Int.ofNat 41093, Int.negSucc 28416, Int.negSucc 45021,
    Int.ofNat 24689, Int.ofNat 12229, Int.negSucc 18795, Int.ofNat 1729, Int.ofNat 8467, Int.negSucc 1098, Int.ofNat 2847, Int.ofNat 4953,
    Int.ofNat 251, Int.negSucc 426, Int.ofNat 242, Int.negSucc 583, Int.negSucc 437, Int.negSucc 95, Int.negSucc 236, Int.negSucc 157,
    Int.negSucc 49, Int.negSucc 57, Int.negSucc 16, Int.negSucc 2, Int.negSucc 6, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 166911162361, Int.ofNat 318571672679, Int.negSucc 275487290592, Int.ofNat 212019266831, Int.negSucc 138841812791, Int.ofNat 67590949353, Int.negSucc 8393997495, Int.negSucc 32196493032,
    Int.ofNat 52297459325, Int.negSucc 54508276134, Int.ofNat 44540284487, Int.negSucc 29168747280, Int.ofNat 14232486505, Int.negSucc 3330313781, Int.negSucc 2474467922, Int.ofNat 4061499800,
    Int.negSucc 3211637303, Int.ofNat 1628740115, Int.negSucc 373377466, Int.negSucc 219166857, Int.ofNat 294582348, Int.negSucc 151390977, Int.ofNat 13262132, Int.ofNat 40235746,
    Int.negSucc 30212990, Int.ofNat 4698779, Int.ofNat 8048531, Int.negSucc 6364352, Int.ofNat 397008, Int.ofNat 2424791, Int.negSucc 1517381, Int.negSucc 258533,
    Int.ofNat 886515, Int.negSucc 439805, Int.negSucc 113497, Int.ofNat 214362, Int.negSucc 58474, Int.negSucc 31311, Int.negSucc 49786, Int.ofNat 140802,
    Int.negSucc 75986, Int.negSucc 59487, Int.ofNat 167760, Int.negSucc 131988, Int.negSucc 10895, Int.ofNat 113266, Int.negSucc 99160, Int.ofNat 40234,
    Int.ofNat 76982, Int.negSucc 82775, Int.negSucc 28076, Int.ofNat 5776, Int.ofNat 11956, Int.ofNat 29714, Int.negSucc 40727, Int.negSucc 31587,
    Int.ofNat 30260, Int.ofNat 3702, Int.negSucc 17670, Int.ofNat 5696, Int.ofNat 6604, Int.negSucc 1238, Int.ofNat 4090, Int.ofNat 4020,
    Int.negSucc 432, Int.negSucc 190, Int.ofNat 167, Int.negSucc 786, Int.negSucc 255, Int.negSucc 76, Int.negSucc 321, Int.negSucc 55,
    Int.negSucc 76, Int.negSucc 51, Int.ofNat 3, Int.negSucc 16, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 13853456853, Int.ofNat 35118817164, Int.negSucc 55076471522, Int.ofNat 81395451423, Int.negSucc 105788913996, Int.ofNat 120373879689, Int.negSucc 120142995119, Int.ofNat 104546135755,
    Int.negSucc 77543742695, Int.ofNat 46058307690, Int.negSucc 17439342944, Int.negSucc 2997416998, Int.ofNat 13361277796, Int.negSucc 15070234607, Int.ofNat 11522260502, Int.negSucc 6352949816,
    Int.ofNat 2109126902, Int.ofNat 217072898, Int.negSucc 866173508, Int.ofNat 619587923, Int.negSucc 189441806, Int.negSucc 64691838, Int.ofNat 106664732, Int.negSucc 48150377,
    Int.negSucc 6638014, Int.ofNat 21436860, Int.negSucc 10481131, Int.negSucc 1879592, Int.ofNat 5006399, Int.negSucc 1893280, Int.negSucc 1092540, Int.ofNat 1374852,
    Int.negSucc 179481, Int.negSucc 619406, Int.ofNat 483666, Int.negSucc 38636, Int.negSucc 192381, Int.ofNat 135993, Int.negSucc 55842, Int.ofNat 72395,
    Int.negSucc 60932, Int.negSucc 2535, Int.ofNat 122020, Int.negSucc 158110, Int.ofNat 53927, Int.ofNat 81140, Int.negSucc 114329, Int.ofNat 87181,
    Int.ofNat 42394, Int.negSucc 103175, Int.negSucc 6798, Int.ofNat 12300, Int.ofNat 13294, Int.ofNat 19153, Int.negSucc 48104, Int.negSucc 18761,
    Int.ofNat 33678, Int.negSucc 3819, Int.negSucc 16190, Int.ofNat 8785, Int.ofNat 5361, Int.negSucc 1175, Int.ofNat 4616, Int.ofNat 3209,
    Int.negSucc 865, Int.negSucc 67, Int.negSucc 17, Int.negSucc 773, Int.negSucc 133, Int.negSucc 151, Int.negSucc 270, Int.negSucc 37,
    Int.negSucc 84, Int.negSucc 28, Int.negSucc 1, Int.negSucc 12, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 127209970161, Int.negSucc 247113578959, Int.ofNat 225558982344, Int.negSucc 191108217667, Int.ofNat 146652629615, Int.negSucc 96940635323, Int.ofNat 48173272012, Int.negSucc 6766791348,
    Int.negSucc 22330065635, Int.ofNat 37050798091, Int.negSucc 38698208073, Int.ofNat 31258696499, Int.negSucc 19850236862, Int.ofNat 8993941719, Int.negSucc 1417844019, Int.negSucc 2227820220,
    Int.ofNat 2832354104, Int.negSucc 1896383276, Int.ofNat 712111280, Int.ofNat 41306795, Int.negSucc 268428078, Int.ofNat 185556577, Int.negSucc 39922367, Int.negSucc 38196724,
    Int.ofNat 40264015, Int.negSucc 12219537, Int.negSucc 7410777, Int.ofNat 9299945, Int.negSucc 2742670, Int.negSucc 1987863, Int.ofNat 2138196, Int.negSucc 301419,
    Int.negSucc 716788, Int.ofNat 409422, Int.ofNat 204882, Int.negSucc 400078, Int.ofNat 143187, Int.ofNat 116013, Int.negSucc 189829, Int.ofNat 149364,
    Int.negSucc 46208, Int.negSucc 18031, Int.ofNat 101255, Int.negSucc 146441, Int.ofNat 84854, Int.ofNat 41009, Int.negSucc 101168, Int.ofNat 117690,
    Int.negSucc 4472, Int.negSucc 105478, Int.ofNat 17682, Int.ofNat 12627, Int.ofNat 12839, Int.ofNat 7984, Int.negSucc 52246, Int.negSucc 4479,
    Int.ofNat 34452, Int.negSucc 11541, Int.negSucc 13669, Int.ofNat 11669, Int.ofNat 4136, Int.negSucc 1254, Int.ofNat 4917, Int.ofNat 2474,
    Int.negSucc 1171, Int.negSucc 68, Int.negSucc 174, Int.negSucc 596, Int.negSucc 177, Int.negSucc 173, Int.negSucc 169, Int.negSucc 96,
    Int.negSucc 40, Int.negSucc 24, Int.negSucc 11, Int.ofNat 2, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 38217009678, Int.ofNat 65224246242, Int.negSucc 34568621365, Int.negSucc 7472564954, Int.ofNat 50092825775, Int.negSucc 82879662382, Int.ofNat 98786163083, Int.negSucc 95961912958,
    Int.ofNat 77825639467, Int.negSucc 51404780677, Int.ofNat 24642788835, Int.negSucc 3765335656, Int.negSucc 8306508069, Int.ofNat 12051341961, Int.negSucc 10200806790, Int.ofNat 6087035831,
    Int.negSucc 2280548486, Int.negSucc 10101309, Int.ofNat 777061398, Int.negSucc 633810239, Int.ofNat 235905050, Int.ofNat 36962810, Int.negSucc 107073789, Int.ofNat 61177278,
    Int.negSucc 2660353, Int.negSucc 20888624, Int.ofNat 14589238, Int.negSucc 1269860, Int.negSucc 4878639, Int.ofNat 3519054, Int.negSucc 213204, Int.negSucc 1227277,
    Int.ofNat 761806, Int.ofNat 25832, Int.negSucc 254433, Int.negSucc 2253, Int.ofNat 171102, Int.negSucc 114001, Int.negSucc 62283, Int.ofNat 191653,
    Int.negSucc 138750, Int.ofNat 32138, Int.ofNat 98860, Int.negSucc 164708, Int.ofNat 113439, Int.ofNat 17182, Int.negSucc 88814, Int.ofNat 128265,
    Int.negSucc 44427, Int.negSucc 93045, Int.ofNat 36924, Int.ofNat 10072, Int.ofNat 13112, Int.negSucc 6984, Int.negSucc 52100, Int.ofNat 13669,
    Int.ofNat 30038, Int.negSucc 20694, Int.negSucc 7554, Int.ofNat 14520, Int.ofNat 909, Int.negSucc 744, Int.ofNat 5794, Int.ofNat 1211,
    Int.negSucc 1604, Int.ofNat 233, Int.negSucc 200, Int.negSucc 738, Int.negSucc 38, Int.negSucc 139, Int.negSucc 239, Int.negSucc 16,
    Int.negSucc 52, Int.negSucc 26, Int.ofNat 5, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90653610307, Int.ofNat 178337568242, Int.negSucc 169025765363, Int.ofNat 152523922633, Int.negSucc 128435921862, Int.ofNat 97774131846, Int.negSucc 63428854765, Int.ofNat 29799734109,
    Int.negSucc 1636333760, Int.negSucc 17455227115, Int.ofNat 26176100874, Int.negSucc 25835265553, Int.ofNat 19663410343, Int.negSucc 11490634078, Int.ofNat 4412984760, Int.negSucc 8302945,
    Int.negSucc 1678879315, Int.ofNat 1563289076, Int.negSucc 767972029, Int.ofNat 81141015, Int.ofNat 211807956, Int.negSucc 192103757, Int.ofNat 63595826, Int.ofNat 27479323,
    Int.negSucc 44473459, Int.ofNat 20237347, Int.ofNat 3854378, Int.negSucc 10528930, Int.ofNat 5104843, Int.ofNat 1202664, Int.negSucc 2882717, Int.ofNat 1230882,
    Int.ofNat 496135, Int.negSucc 840127, Int.ofNat 278335, Int.ofNat 112344, Int.negSucc 108093, Int.negSucc 64536, Int.ofNat 81110, Int.ofNat 81285,
    Int.negSucc 159575, Int.ofNat 121119, Int.ofNat 37548, Int.negSucc 161903, Int.ofNat 153455, Int.negSucc 21608, Int.negSucc 72386, Int.ofNat 130379,
    Int.negSucc 78929, Int.negSucc 71210, Int.ofNat 52549, Int.ofNat 7197, Int.ofNat 8220, Int.negSucc 22913, Int.negSucc 41943, Int.ofNat 29351,
    Int.ofNat 18358, Int.negSucc 25454, Int.ofNat 1154, Int.ofNat 13875, Int.negSucc 2099, Int.ofNat 1227, Int.ofNat 5723, Int.negSucc 454,
    Int.negSucc 1371, Int.ofNat 542, Int.negSucc 561, Int.negSucc 631, Int.ofNat 114, Int.negSucc 251, Int.negSucc 194, Int.ofNat 30,
    Int.negSucc 82, Int.negSucc 2, Int.ofNat 5, Int.negSucc 12, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 58712511183, Int.negSucc 107433887477, Int.ofNat 79740857351, Int.negSucc 40603683067, Int.negSucc 1355423567, Int.ofNat 37388952759, Int.negSucc 60880437118, Int.ofNat 68944014763,
    Int.negSucc 62856198611, Int.ofNat 47191854863, Int.negSucc 28014894279, Int.ofNat 10830271599, Int.ofNat 939701336, Int.negSucc 6472436662, Int.ofNat 7044838048, Int.negSucc 4926965000,
    Int.ofNat 2252411681, Int.negSucc 321520759, Int.negSucc 514976528, Int.ofNat 545130469, Int.negSucc 253085058, Int.negSucc 3401235, Int.ofNat 97857265, Int.negSucc 71114471,
    Int.ofNat 13086768, Int.ofNat 19155403, Int.negSucc 18632437, Int.ofNat 4889697, Int.ofNat 4359179, Int.negSucc 4703644, Int.ofNat 998353, Int.ofNat 1460684,
    Int.negSucc 1315240, Int.ofNat 70974, Int.ofNat 571079, Int.negSucc 429900, Int.ofNat 20118, Int.ofNat 114575, Int.negSucc 27921, Int.ofNat 2209,
    Int.negSucc 47314, Int.ofNat 124467, Int.negSucc 60804, Int.negSucc 79988, Int.ofNat 165349, Int.negSucc 88659, Int.negSucc 27180, Int.ofNat 123692,
    Int.negSucc 119285, Int.negSucc 36731, Int.ofNat 71811, Int.negSucc 5670, Int.negSucc 3719, Int.negSucc 27753, Int.negSucc 26673, Int.ofNat 34949,
    Int.ofNat 6928, Int.negSucc 24435, Int.ofNat 6935, Int.ofNat 11658, Int.negSucc 2635, Int.ofNat 2460, Int.ofNat 4426, Int.negSucc 1124,
    Int.negSucc 929, Int.ofNat 315, Int.negSucc 718, Int.negSucc 296, Int.negSucc 4, Int.negSucc 296, Int.negSucc 46, Int.negSucc 53,
    Int.negSucc 41, Int.ofNat 8, Int.negSucc 13, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc7_p3 : List (List Int) := [
  [
    Int.ofNat 47312503871, Int.negSucc 96258052985, Int.ofNat 99992028045, Int.negSucc 102786465536, Int.ofNat 100940838641, Int.negSucc 91650415301, Int.ofNat 74311770052, Int.negSucc 51019524368,
    Int.ofNat 25981573224, Int.negSucc 4047656317, Int.negSucc 11026514904, Int.ofNat 17811836654, Int.negSucc 17415835288, Int.ofNat 12666414671, Int.negSucc 6758848332, Int.ofNat 2050229477,
    Int.ofNat 499143874, Int.negSucc 1150921772, Int.ofNat 769970262, Int.negSucc 187646265, Int.negSucc 149182923, Int.ofNat 188194748, Int.negSucc 80794901, Int.negSucc 18359110,
    Int.ofNat 47713918, Int.negSucc 26796953, Int.negSucc 1129279, Int.ofNat 11963942, Int.negSucc 7393411, Int.negSucc 267997, Int.ofNat 3203988, Int.negSucc 1701130,
    Int.negSucc 483367, Int.ofNat 1013518, Int.negSucc 333531, Int.negSucc 358847, Int.ofNat 391970, Int.negSucc 107384, Int.negSucc 72514, Int.ofNat 93885,
    Int.negSucc 38583, Int.ofNat 67784, Int.negSucc 65768, Int.ofNat 157, Int.ofNat 109718, Int.negSucc 113971, Int.ofNat 35329, Int.ofNat 70778,
    Int.negSucc 137426, Int.ofNat 22415, Int.ofNat 67288, Int.negSucc 26283, Int.negSucc 4415, Int.negSucc 30859, Int.negSucc 13284, Int.ofNat 40137,
    Int.negSucc 5706, Int.negSucc 23220, Int.ofNat 14066, Int.ofNat 9404, Int.negSucc 4361, Int.ofNat 3652, Int.ofNat 3815, Int.negSucc 2023,
    Int.negSucc 715, Int.ofNat 365, Int.negSucc 761, Int.negSucc 206, Int.negSucc 38, Int.negSucc 249, Int.negSucc 37, Int.negSucc 52,
    Int.negSucc 16, Int.negSucc 1, Int.negSucc 6, Int.ofNat 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 55361923686, Int.ofNat 105076152376, Int.negSucc 88777135340, Int.ofNat 63843856346, Int.negSucc 33760551782, Int.ofNat 3230151590, Int.ofNat 22656993378, Int.negSucc 39717616179,
    Int.ofNat 45940620018, Int.negSucc 42114665060, Int.ofNat 31455961367, Int.negSucc 18357496593, Int.ofNat 6815620881, Int.ofNat 775412574, Int.negSucc 4003613349, Int.ofNat 3981049047,
    Int.negSucc 2425345524, Int.ofNat 793394753, Int.ofNat 171510773, Int.negSucc 414353085, Int.ofNat 251134923, Int.negSucc 24481584, Int.negSucc 86922265, Int.ofNat 77206330,
    Int.negSucc 20974032, Int.negSucc 17749290, Int.ofNat 21997933, Int.negSucc 7982653, Int.negSucc 3895723, Int.ofNat 5998748, Int.negSucc 2216762, Int.negSucc 1163401,
    Int.ofNat 1580733, Int.negSucc 372936, Int.negSucc 548277, Int.ofNat 446650, Int.ofNat 47329, Int.negSucc 314247, Int.ofNat 226530, Int.ofNat 6079,
    Int.negSucc 115299, Int.ofNat 136167, Int.negSucc 73558, Int.ofNat 13268, Int.ofNat 76311, Int.negSucc 101702, Int.ofNat 57590, Int.ofNat 9074,
    Int.negSucc 111464, Int.ofNat 67638, Int.ofNat 41835, Int.negSucc 34826, Int.negSucc 5369, Int.negSucc 33983, Int.ofNat 6313, Int.ofNat 38445,
    Int.negSucc 21281, Int.negSucc 15707, Int.ofNat 20836, Int.ofNat 3942, Int.negSucc 5188, Int.ofNat 5848, Int.ofNat 2338, Int.negSucc 2964,
    Int.negSucc 53, Int.ofNat 327, Int.negSucc 845, Int.negSucc 163, Int.ofNat 30, Int.negSucc 247, Int.negSucc 68, Int.ofNat 20,
    Int.negSucc 48, Int.ofNat 6, Int.ofNat 4, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 5612793979, Int.ofNat 17384396694, Int.negSucc 33616225819, Int.ofNat 54016011862, Int.negSucc 71187880648, Int.ofNat 78922266021, Int.negSucc 74351522442, Int.ofNat 58767788897,
    Int.negSucc 36842740767, Int.ofNat 14655077872, Int.ofNat 2588270165, Int.negSucc 12187427173, Int.ofNat 14363757561, Int.negSucc 11483046808, Int.ofNat 6639079221, Int.negSucc 2332942997,
    Int.negSucc 217395865, Int.ofNat 1021382412, Int.negSucc 775160770, Int.ofNat 247035777, Int.ofNat 101156607, Int.negSucc 172898733, Int.ofNat 86750449, Int.ofNat 10271511,
    Int.negSucc 46806531, Int.ofNat 31088077, Int.negSucc 2412374, Int.negSucc 12010275, Int.ofNat 9668031, Int.negSucc 1470054, Int.negSucc 3256707, Int.ofNat 2791660,
    Int.negSucc 406342, Int.negSucc 953160, Int.ofNat 684019, Int.ofNat 54395, Int.negSucc 352238, Int.ofNat 122803, Int.ofNat 191788, Int.negSucc 232821,
    Int.ofNat 69750, Int.ofNat 135723, Int.negSucc 174223, Int.ofNat 106253, Int.ofNat 44793, Int.negSucc 127041, Int.ofNat 88355, Int.negSucc 32792,
    Int.negSucc 85092, Int.ofNat 99192, Int.ofNat 17486, Int.negSucc 44429, Int.negSucc 8817, Int.negSucc 24357, Int.ofNat 23214, Int.ofNat 24403,
    Int.negSucc 30069, Int.negSucc 2437, Int.ofNat 21528, Int.negSucc 2521, Int.negSucc 2648, Int.ofNat 6811, Int.negSucc 222, Int.negSucc 2804,
    Int.ofNat 724, Int.negSucc 69, Int.negSucc 965, Int.ofNat 187, Int.negSucc 91, Int.negSucc 307, Int.ofNat 85, Int.negSucc 56,
    Int.negSucc 25, Int.ofNat 23, Int.negSucc 16, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 54932768997, Int.negSucc 104942603273, Int.ofNat 90966528526, Int.negSucc 70153309408, Int.ofNat 45702225443, Int.negSucc 21193114409, Int.negSucc 53079992, Int.ofNat 15547392635,
    Int.negSucc 24055022435, Int.ofNat 25777819679, Int.negSucc 22216864679, Int.ofNat 15699454083, Int.negSucc 8680632619, Int.ofNat 3050420734, Int.ofNat 294525972, Int.negSucc 1465211209,
    Int.ofNat 1226659996, Int.negSucc 489686505, Int.negSucc 97118333, Int.ofNat 300972633, Int.negSucc 212516760, Int.ofNat 39182160, Int.ofNat 67983582, Int.negSucc 75042673,
    Int.ofNat 28741282, Int.ofNat 12812814, Int.negSucc 23716926, Int.ofNat 12129351, Int.ofNat 2093722, Int.negSucc 7230297, Int.ofNat 4137221, Int.ofNat 507452,
    Int.negSucc 2312959, Int.ofNat 1293825, Int.ofNat 193847, Int.negSucc 675000, Int.ofNat 273427, Int.ofNat 154495, Int.negSucc 145459, Int.negSucc 82993,
    Int.ofNat 194564, Int.negSucc 45684, Int.negSucc 127345, Int.ofNat 201108, Int.negSucc 71422, Int.negSucc 98676, Int.ofNat 126272, Int.negSucc 97989,
    Int.negSucc 37043, Int.ofNat 124830, Int.negSucc 24647, Int.negSucc 49292, Int.negSucc 1051, Int.negSucc 12208, Int.ofNat 29966, Int.ofNat 7888,
    Int.negSucc 30567, Int.ofNat 9965, Int.ofNat 17634, Int.negSucc 6601, Int.ofNat 685, Int.ofNat 5994, Int.negSucc 2283, Int.negSucc 1862,
    Int.ofNat 1059, Int.negSucc 688, Int.negSucc 628, Int.ofNat 337, Int.negSucc 339, Int.negSucc 146, Int.ofNat 106, Int.negSucc 115,
    Int.ofNat 32, Int.ofNat 2, Int.negSucc 16, Int.ofNat 13, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 11516409820, Int.ofNat 17891607076, Int.negSucc 3861147003, Int.negSucc 15257016403, Int.ofNat 34306318757, Int.negSucc 48253016982, Int.ofNat 53671256363, Int.negSucc 49740475790,
    Int.ofNat 38367883166, Int.negSucc 23361869567, Int.ofNat 8981123739, Int.ofNat 1535950510, Int.negSucc 6863838893, Int.ofNat 7607878790, Int.negSucc 5580335025, Int.ofNat 2787193627,
    Int.negSucc 627574262, Int.negSucc 401771034, Int.ofNat 518193590, Int.negSucc 228149120, Int.negSucc 48236049, Int.ofNat 140978795, Int.negSucc 88019990, Int.ofNat 1310788,
    Int.ofNat 42749863, Int.negSucc 35273406, Int.ofNat 7321561, Int.ofNat 11206477, Int.negSucc 11953760, Int.ofNat 3480933, Int.ofNat 3131778, Int.negSucc 3861972,
    Int.ofNat 1132895, Int.ofNat 1087219, Int.negSucc 1302053, Int.ofNat 374554, Int.ofNat 334928, Int.negSucc 353408, Int.ofNat 86645, Int.ofNat 42694,
    Int.ofNat 30654, Int.negSucc 61123, Int.negSucc 1057, Int.ofNat 140938, Int.negSucc 142496, Int.negSucc 4990, Int.ofNat 95791, Int.negSucc 144111,
    Int.ofNat 44355, Int.ofNat 111584, Int.negSucc 75829, Int.negSucc 32923, Int.ofNat 11260, Int.negSucc 6654, Int.ofNat 30260, Int.negSucc 5269,
    Int.negSucc 26442, Int.ofNat 18843, Int.ofNat 12818, Int.negSucc 8700, Int.ofNat 2748, Int.ofNat 4734, Int.negSucc 3117, Int.negSucc 1202,
    Int.ofNat 870, Int.negSucc 722, Int.negSucc 328, Int.ofNat 105, Int.negSucc 257, Int.negSucc 38, Int.negSucc 6, Int.negSucc 29,
    Int.ofNat 11, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 25528446677, Int.ofNat 52213086525, Int.negSucc 54671596302, Int.ofNat 55897828348, Int.negSucc 53089504877, Int.ofNat 44607661402, Int.negSucc 30906412989, Int.ofNat 14515873433,
    Int.ofNat 917477552, Int.negSucc 12075301896, Int.ofNat 17213979126, Int.negSucc 16654255874, Int.ofNat 12358787654, Int.negSucc 6899168124, Int.ofNat 2373630244, Int.ofNat 226373771,
    Int.negSucc 1013980850, Int.ofNat 736468438, Int.negSucc 194011857, Int.negSucc 138370848, Int.ofNat 174528797, Int.negSucc 56753230, Int.negSucc 49450407, Int.ofNat 72422980,
    Int.negSucc 34611693, Int.negSucc 8883798, Int.ofNat 24826007, Int.negSucc 15319194, Int.negSucc 295740, Int.ofNat 7548336, Int.negSucc 5335758, Int.ofNat 153534,
    Int.ofNat 2393990, Int.negSucc 1651708, Int.negSucc 96908, Int.ofNat 900857, Int.negSucc 564673, Int.negSucc 34235, Int.ofNat 289067, Int.negSucc 197657,
    Int.ofNat 69719, Int.ofNat 2636, Int.negSucc 10752, Int.ofNat 84208, Int.negSucc 131103, Int.ofNat 45910, Int.ofNat 35977, Int.negSucc 127806,
    Int.ofNat 109149, Int.ofNat 54367, Int.negSucc 103576, Int.negSucc 446, Int.ofNat 13164, Int.negSucc 2123, Int.ofNat 28947, Int.negSucc 19777,
    Int.negSucc 17517, Int.ofNat 27647, Int.ofNat 4553, Int.negSucc 10391, Int.ofNat 6168, Int.ofNat 3187, Int.negSucc 4460, Int.negSucc 259,
    Int.ofNat 1071, Int.negSucc 1034, Int.negSucc 197, Int.ofNat 156, Int.negSucc 264, Int.negSucc 31, Int.ofNat 14, Int.negSucc 18,
    Int.negSucc 4, Int.ofNat 4, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 21418563101, Int.negSucc 38849467808, Int.ofNat 27610098636, Int.negSucc 11221215566, Int.negSucc 7105541354, Int.ofNat 23631039271, Int.negSucc 34977932291, Int.ofNat 39096452769,
    Int.negSucc 35912351856, Int.ofNat 27314727245, Int.negSucc 16421405355, Int.ofNat 6418001015, Int.ofNat 515544261, Int.negSucc 3735146745, Int.ofNat 3963103689, Int.negSucc 2617119951,
    Int.ofNat 1044045613, Int.negSucc 25358984, Int.negSucc 299173862, Int.ofNat 191877943, Int.ofNat 9433079, Int.negSucc 106898573, Int.ofNat 81184484, Int.negSucc 9066760,
    Int.negSucc 36687964, Int.ofNat 35950496, Int.negSucc 10810473, Int.negSucc 9601745, Int.ofNat 13087745, Int.negSucc 5476924, Int.negSucc 2202512, Int.ofNat 4184178,
    Int.negSucc 1902859, Int.negSucc 673436, Int.ofNat 1329633, Int.negSucc 494898, Int.negSucc 371219, Int.ofNat 529776, Int.negSucc 170760, Int.negSucc 163064,
    Int.ofNat 256418, Int.negSucc 129452, Int.ofNat 6894, Int.ofNat 84163, Int.negSucc 136789, Int.ofNat 69185, Int.negSucc 3918, Int.negSucc 76937,
    Int.ofNat 128497, Int.negSucc 17426, Int.negSucc 95750, Int.ofNat 28841, Int.ofNat 6790, Int.ofNat 7243, Int.ofNat 18772, Int.negSucc 32012,
    Int.ofNat 1105, Int.ofNat 29897, Int.negSucc 7953, Int.negSucc 7160, Int.ofNat 10030, Int.negSucc 975, Int.negSucc 4853, Int.ofNat 1714,
    Int.ofNat 430, Int.negSucc 1381, Int.ofNat 202, Int.ofNat 174, Int.negSucc 407, Int.ofNat 54, Int.ofNat 76, Int.negSucc 103,
    Int.ofNat 48, Int.negSucc 3, Int.negSucc 13, Int.ofNat 13, Int.negSucc 7, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 8392128734, Int.negSucc 20062711479, Int.ofNat 28481562563, Int.negSucc 38370992851, Int.ofNat 45304940584, Int.negSucc 45888075192, Int.ofNat 39083762032, Int.negSucc 26536039414,
    Int.ofNat 11787368210, Int.ofNat 1214004678, Int.negSucc 9622359260, Int.ofNat 12566520792, Int.negSucc 11087828698, Int.ofNat 7317603472, Int.negSucc 3397163844, Int.ofNat 676210299,
    Int.ofNat 520839392, Int.negSucc 613598031, Int.ofNat 262432716, Int.ofNat 41398160, Int.negSucc 125665988, Int.ofNat 56391417, Int.ofNat 32208855, Int.negSucc 61533334,
    Int.ofNat 34828052, Int.ofNat 4473300, Int.negSucc 22900675, Int.ofNat 16798396, Int.negSucc 1855209, Int.negSucc 7112230, Int.ofNat 6476830, Int.negSucc 1435040,
    Int.negSucc 2056310, Int.ofNat 2119630, Int.negSucc 453990, Int.negSucc 695558, Int.ofNat 626934, Int.ofNat 12797, Int.negSucc 371806, Int.ofNat 257407,
    Int.ofNat 83765, Int.negSucc 240651, Int.ofNat 178657, Int.negSucc 15153, Int.negSucc 148073, Int.ofNat 132897, Int.negSucc 47628, Int.negSucc 32595,
    Int.ofNat 123169, Int.negSucc 76037, Int.negSucc 72474, Int.ofNat 50891, Int.ofNat 5657, Int.ofNat 6835, Int.ofNat 1095, Int.negSucc 26427,
    Int.ofNat 18360, Int.ofNat 19159, Int.negSucc 14487, Int.ofNat 959, Int.ofNat 8164, Int.negSucc 4811, Int.negSucc 2312, Int.ofNat 2243,
    Int.negSucc 772, Int.negSucc 988, Int.ofNat 660, Int.negSucc 290, Int.negSucc 285, Int.ofNat 247, Int.negSucc 125, Int.negSucc 0,
    Int.ofNat 40, Int.negSucc 33, Int.ofNat 15, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc7_p4 : List (List Int) := [
  [
    Int.negSucc 30577660835, Int.ofNat 56673185104, Int.negSucc 44336331781, Int.ofNat 27103694759, Int.negSucc 8831354703, Int.negSucc 6873211710, Int.ofNat 17568138160, Int.negSucc 22397549820,
    Int.ofNat 21983464547, Int.negSucc 17943481345, Int.ofNat 12262583617, Int.negSucc 6719576499, Int.ofNat 2499377539, Int.negSucc 48647848, Int.negSucc 830492684, Int.ofNat 716524354,
    Int.negSucc 248615972, Int.negSucc 122557871, Int.ofNat 231780715, Int.negSucc 141605719, Int.ofNat 2664042, Int.ofNat 73007726, Int.negSucc 63397364, Int.ofNat 12195642,
    Int.ofNat 27270840, Int.negSucc 32072990, Int.ofNat 12955068, Int.ofNat 6759545, Int.negSucc 13018375, Int.ofNat 7247563, Int.ofNat 1020528, Int.negSucc 4615336,
    Int.ofNat 3056281, Int.ofNat 31007, Int.negSucc 1506864, Int.ofNat 993754, Int.ofNat 80530, Int.negSucc 493015, Int.ofNat 194979, Int.ofNat 220880,
    Int.negSucc 227739, Int.negSucc 25056, Int.ofNat 223903, Int.negSucc 210899, Int.negSucc 25149, Int.ofNat 166672, Int.negSucc 135290, Int.ofNat 46647,
    Int.ofNat 100187, Int.negSucc 139633, Int.negSucc 23882, Int.ofNat 75107, Int.negSucc 12284, Int.negSucc 832, Int.negSucc 2716, Int.negSucc 15668,
    Int.ofNat 24105, Int.ofNat 8354, Int.negSucc 14244, Int.ofNat 5404, Int.ofNat 4659, Int.negSucc 5555, Int.negSucc 373, Int.ofNat 1686,
    Int.negSucc 1293, Int.negSucc 234, Int.ofNat 430, Int.negSucc 506, Int.ofNat 70, Int.ofNat 91, Int.negSucc 139, Int.ofNat 84,
    Int.negSucc 25, Int.negSucc 7, Int.ofNat 15, Int.negSucc 12, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 507023467, Int.ofNat 1699418392, Int.negSucc 9020628895, Int.ofNat 18720930231, Int.negSucc 27805520118, Int.ofNat 33426440094, Int.negSucc 33801416358, Int.ofNat 28807791826,
    Int.negSucc 19987815706, Int.ofNat 9927622308, Int.negSucc 1259559013, Int.negSucc 4272343828, Int.ofNat 6280665048, Int.negSucc 5581178223, Int.ofNat 3581692509, Int.negSucc 1575816790,
    Int.ofNat 286548956, Int.ofNat 196237054, Int.negSucc 173769161, Int.ofNat 12668358, Int.ofNat 70511134, Int.negSucc 45941060, Int.negSucc 15506127, Int.ofNat 46287303,
    Int.negSucc 32220864, Int.ofNat 156723, Int.ofNat 19397239, Int.negSucc 17183272, Int.ofNat 3693252, Int.ofNat 6511456, Int.negSucc 7375388, Int.ofNat 2415208,
    Int.ofNat 2043197, Int.negSucc 2842124, Int.ofNat 1092442, Int.ofNat 603659, Int.negSucc 938572, Int.ofNat 338245, Int.ofNat 201985, Int.negSucc 189314,
    Int.negSucc 29740, Int.ofNat 110702, Int.ofNat 11867, Int.negSucc 195271, Int.ofNat 131946, Int.ofNat 49770, Int.negSucc 143893, Int.ofNat 151401,
    Int.negSucc 2879, Int.negSucc 158997, Int.ofNat 66887, Int.ofNat 56189, Int.negSucc 40698, Int.ofNat 11488, Int.negSucc 6583, Int.negSucc 9677,
    Int.ofNat 29984, Int.negSucc 2067, Int.negSucc 14695, Int.ofNat 10137, Int.ofNat 2070, Int.negSucc 6676, Int.ofNat 1163, Int.ofNat 1482,
    Int.negSucc 1450, Int.negSucc 97, Int.ofNat 307, Int.negSucc 321, Int.ofNat 16, Int.ofNat 48, Int.negSucc 44, Int.ofNat 18,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9886998586, Int.negSucc 20991406153, Int.ofNat 23761728350, Int.negSucc 25901571658, Int.ofNat 25073928540, Int.negSucc 20028467474, Int.ofNat 11301712759, Int.negSucc 1033730134,
    Int.negSucc 7978662456, Int.ofNat 13490640592, Int.negSucc 14676362764, Int.ofNat 12273734340, Int.negSucc 8027294922, Int.ofNat 3799087903, Int.negSucc 823993578, Int.negSucc 572768626,
    Int.ofNat 779253349, Int.negSucc 450241258, Int.ofNat 106284134, Int.ofNat 39026021, Int.negSucc 21941532, Int.negSucc 33769280, Int.ofNat 47289326, Int.negSucc 16718121,
    Int.negSucc 18612751, Int.ofNat 28731488, Int.negSucc 14453427, Int.negSucc 4709485, Int.ofNat 12716996, Int.negSucc 8114793, Int.negSucc 418206, Int.ofNat 4836506,
    Int.negSucc 3572933, Int.ofNat 134891, Int.ofNat 1817888, Int.negSucc 1457071, Int.ofNat 141871, Int.ofNat 628809, Int.negSucc 501644, Int.ofNat 94159,
    Int.ofNat 126394, Int.negSucc 97105, Int.ofNat 1901, Int.negSucc 67091, Int.ofNat 103863, Int.negSucc 31228, Int.negSucc 53111, Int.ofNat 142025,
    Int.negSucc 104554, Int.negSucc 82005, Int.ofNat 115568, Int.ofNat 1115, Int.negSucc 37743, Int.ofNat 19963, Int.negSucc 15657, Int.ofNat 6835,
    Int.ofNat 27474, Int.negSucc 17038, Int.negSucc 6746, Int.ofNat 13969, Int.negSucc 4278, Int.negSucc 5790, Int.ofNat 3638, Int.ofNat 354,
    Int.negSucc 1940, Int.ofNat 579, Int.ofNat 189, Int.negSucc 445, Int.ofNat 143, Int.ofNat 29, Int.negSucc 51, Int.ofNat 13,
    Int.ofNat 8, Int.negSucc 8, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 12040331789, Int.ofNat 20721383242, Int.negSucc 11460160018, Int.negSucc 1442958932, Int.ofNat 14834296736, Int.negSucc 25489379841, Int.ofNat 31015698101, Int.negSucc 30546417898,
    Int.ofNat 24947176298, Int.negSucc 16418428224, Int.ofNat 7636901887, Int.negSucc 797607979, Int.negSucc 3036616999, Int.ofNat 4038337686, Int.negSucc 3212620155, Int.ofNat 1764080632,
    Int.negSucc 568986620, Int.negSucc 36965844, Int.ofNat 154425732, Int.negSucc 58797043, Int.negSucc 29529240, Int.ofNat 36205483, Int.ofNat 4030888, Int.negSucc 33145322,
    Int.ofNat 27476162, Int.negSucc 2305392, Int.negSucc 16245845, Int.ofNat 16382131, Int.negSucc 4737475, Int.negSucc 5538265, Int.ofNat 7451577, Int.negSucc 3054064,
    Int.negSucc 1642403, Int.ofNat 2940819, Int.negSucc 1362949, Int.negSucc 579707, Int.ofNat 1192462, Int.negSucc 584509, Int.negSucc 183381, Int.ofNat 465373,
    Int.negSucc 286863, Int.negSucc 10574, Int.ofNat 111793, Int.negSucc 126869, Int.ofNat 98092, Int.negSucc 22093, Int.negSucc 24322, Int.ofNat 79992,
    Int.negSucc 120796, Int.ofNat 5729, Int.ofNat 107809, Int.negSucc 42049, Int.negSucc 21985, Int.ofNat 18717, Int.negSucc 13504, Int.ofNat 20899,
    Int.ofNat 11701, Int.negSucc 22869, Int.ofNat 6042, Int.ofNat 10684, Int.negSucc 10192, Int.negSucc 1387, Int.ofNat 4747, Int.negSucc 2043,
    Int.negSucc 1213, Int.ofNat 1155, Int.negSucc 264, Int.negSucc 439, Int.ofNat 331, Int.negSucc 24, Int.negSucc 132, Int.ofNat 115,
    Int.negSucc 43, Int.negSucc 5, Int.ofNat 19, Int.negSucc 15, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 1549561522, Int.ofNat 5866338752, Int.negSucc 12931138890, Int.ofNat 21129388989, Int.negSucc 26755841292, Int.ofNat 27153539289, Int.negSucc 21787697454, Int.ofNat 12347146986,
    Int.negSucc 1887495392, Int.negSucc 6522774081, Int.ofNat 10996610852, Int.negSucc 11347520691, Int.ofNat 8803036720, Int.negSucc 5186146153, Int.ofNat 2046727837, Int.negSucc 151906314,
    Int.negSucc 526102567, Int.ofNat 468507054, Int.negSucc 196402982, Int.ofNat 14068457, Int.ofNat 22228258, Int.ofNat 9933539, Int.negSucc 29792142, Int.ofNat 14832175,
    Int.ofNat 11734053, Int.negSucc 22809739, Int.ofNat 13334087, Int.ofNat 2979929, Int.negSucc 11386657, Int.ofNat 8423026, Int.negSucc 571039, Int.negSucc 4401647,
    Int.ofNat 3969217, Int.negSucc 753887, Int.negSucc 1581793, Int.ofNat 1618638, Int.negSucc 321927, Int.negSucc 665572, Int.ofNat 699551, Int.negSucc 161894,
    Int.negSucc 313784, Int.ofNat 337639, Int.negSucc 136173, Int.negSucc 79263, Int.ofNat 184929, Int.negSucc 117481, Int.ofNat 9821, Int.ofNat 48883,
    Int.negSucc 118576, Int.ofNat 79511, Int.ofNat 75128, Int.negSucc 76411, Int.negSucc 709, Int.ofNat 20706, Int.negSucc 7032, Int.ofNat 20980,
    Int.negSucc 4256, Int.negSucc 16457, Int.ofNat 14274, Int.ofNat 1394, Int.negSucc 10332, Int.ofNat 3912, Int.ofNat 2281, Int.negSucc 3093,
    Int.ofNat 317, Int.ofNat 979, Int.negSucc 894, Int.ofNat 68, Int.ofNat 353, Int.negSucc 312, Int.ofNat 108, Int.ofNat 27,
    Int.negSucc 59, Int.ofNat 40, Int.negSucc 15, Int.ofNat 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 17083705697, Int.negSucc 30826939826, Int.ofNat 21738980510, Int.negSucc 9369314627, Int.negSucc 3141295984, Int.ofNat 12995531351, Int.negSucc 18521728607, Int.ofNat 19469283944,
    Int.negSucc 16797176834, Int.ofNat 12130333670, Int.negSucc 7138694681, Int.ofNat 3057922542, Int.negSucc 467478268, Int.negSucc 670718281, Int.ofNat 792216485, Int.negSucc 447954757,
    Int.ofNat 73061835, Int.ofNat 122042203, Int.negSucc 131889361, Int.ofNat 55917973, Int.ofNat 7782863, Int.negSucc 20471355, Int.negSucc 653317, Int.ofNat 20184122,
    Int.negSucc 18921352, Int.ofNat 2573487, Int.ofNat 11866509, Int.negSucc 13675231, Int.ofNat 5189013, Int.ofNat 4079155, Int.negSucc 7094475, Int.ofNat 3891644,
    Int.ofNat 816355, Int.negSucc 2933344, Int.ofNat 1929883, Int.ofNat 149555, Int.negSucc 1164020, Int.ofNat 763224, Int.ofNat 134637, Int.negSucc 588919,
    Int.ofNat 312259, Int.ofNat 128738, Int.negSucc 339198, Int.ofNat 226581, Int.ofNat 59555, Int.negSucc 201561, Int.ofNat 131870, Int.negSucc 33907,
    Int.negSucc 90412, Int.ofNat 148402, Int.ofNat 3321, Int.negSucc 91722, Int.ofNat 35715, Int.ofNat 19483, Int.negSucc 8963, Int.ofNat 14838,
    Int.negSucc 10768, Int.negSucc 6034, Int.ofNat 13195, Int.negSucc 5693, Int.negSucc 5568, Int.ofNat 5325, Int.negSucc 631, Int.negSucc 2249,
    Int.ofNat 1372, Int.negSucc 103, Int.negSucc 688, Int.ofNat 575, Int.negSucc 167, Int.negSucc 119, Int.ofNat 180, Int.negSucc 114,
    Int.ofNat 34, Int.ofNat 9, Int.negSucc 19, Int.ofNat 15, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 4622702411, Int.negSucc 10004874073, Int.ofNat 12089444786, Int.negSucc 14915261341, Int.ofNat 17554983397, Int.negSucc 18932249062, Int.ofNat 18183117968, Int.negSucc 15050695350,
    Int.ofNat 10086349648, Int.negSucc 4495368012, Int.negSucc 337183242, Int.ofNat 3405839999, Int.negSucc 4438512195, Int.ofNat 3878645191, Int.negSucc 2551152904, Int.ofNat 1232325797,
    Int.negSucc 358912655, Int.negSucc 15966894, Int.ofNat 72453846, Int.negSucc 24315613, Int.negSucc 6054949, Int.ofNat 200788, Int.ofNat 11984715, Int.negSucc 8623648,
    Int.negSucc 5750991, Int.ofNat 14814243, Int.negSucc 10532525, Int.negSucc 1121264, Int.ofNat 9081914, Int.negSucc 8122833, Int.ofNat 1567140, Int.ofNat 3834238,
    Int.negSucc 4440805, Int.ofNat 1580435, Int.ofNat 1273908, Int.negSucc 1882337, Int.ofNat 763671, Int.ofNat 454898, Int.negSucc 723405, Int.ofNat 170038,
    Int.ofNat 286553, Int.negSucc 293798, Int.negSucc 19664, Int.ofNat 277405, Int.negSucc 196319, Int.negSucc 55299, Int.ofNat 171621, Int.negSucc 156671,
    Int.ofNat 21878, Int.ofNat 157232, Int.negSucc 103856, Int.negSucc 52022, Int.ofNat 78302, Int.negSucc 8842, Int.negSucc 12110, Int.ofNat 18647,
    Int.negSucc 15183, Int.negSucc 1598, Int.ofNat 12578, Int.negSucc 8720, Int.negSucc 3230, Int.ofNat 5756, Int.negSucc 1842, Int.negSucc 1466,
    Int.ofNat 1125, Int.negSucc 259, Int.negSucc 177, Int.ofNat 138, Int.negSucc 46, Int.ofNat 13, Int.negSucc 5, Int.negSucc 3,
    Int.ofNat 9, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6815079875, Int.ofNat 13728485955, Int.negSucc 13728243211, Int.ofNat 12920590979, Int.negSucc 10619782589, Int.ofNat 6625990586, Int.negSucc 1461326347, Int.negSucc 3759252289,
    Int.ofNat 7767945627, Int.negSucc 9674546436, Int.ofNat 9318643868, Int.negSucc 7275985184, Int.ofNat 4540048457, Int.negSucc 2068074903, Int.ofNat 428210121, Int.ofNat 302025464,
    Int.negSucc 395048794, Int.ofNat 222655445, Int.negSucc 53439329, Int.negSucc 16452973, Int.ofNat 13814339, Int.ofNat 2568753, Int.negSucc 2744352, Int.negSucc 7397173,
    Int.ofNat 11187758, Int.negSucc 3468207, Int.negSucc 7251183, Int.ofNat 10709203, Int.negSucc 5193097, Int.negSucc 2926992, Int.ofNat 6585822, Int.negSucc 4245775,
    Int.negSucc 416656, Int.ofNat 3111367, Int.negSucc 2442430, Int.ofNat 260531, Int.ofNat 1182488, Int.negSucc 1065855, Int.ofNat 142752, Int.ofNat 398161,
    Int.negSucc 318534, Int.negSucc 31345, Int.ofNat 180676, Int.negSucc 16186, Int.negSucc 163520, Int.ofNat 114888, Int.ofNat 33104, Int.negSucc 146434,
    Int.ofNat 149674, Int.ofNat 36731, Int.negSucc 153838, Int.ofNat 51079, Int.ofNat 62951, Int.negSucc 46083, Int.ofNat 11915, Int.ofNat 12171,
    Int.negSucc 24271, Int.ofNat 12381, Int.ofNat 8211, Int.negSucc 15305, Int.ofNat 3305, Int.ofNat 5986, Int.negSucc 4686, Int.negSucc 581,
    Int.ofNat 1934, Int.negSucc 722, Int.negSucc 404, Int.ofNat 478, Int.negSucc 124, Int.negSucc 84, Int.ofNat 86, Int.negSucc 26,
    Int.negSucc 7, Int.ofNat 10, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc7_p5 : List (List Int) := [
  [
    Int.ofNat 10519186955, Int.negSucc 17873685618, Int.ofNat 9293953217, Int.ofNat 2248348180, Int.negSucc 13541835631, Int.ofNat 21629643678, Int.negSucc 24714107823, Int.ofNat 22634975356,
    Int.negSucc 16756003503, Int.ofNat 9326268328, Int.negSucc 2597681135, Int.negSucc 1930250152, Int.ofNat 3850369489, Int.negSucc 3700520226, Int.ofNat 2485572904, Int.negSucc 1149347743,
    Int.ofNat 240007746, Int.ofNat 138728230, Int.negSucc 163075424, Int.ofNat 67496423, Int.ofNat 1602460, Int.negSucc 13176582, Int.negSucc 555938, Int.ofNat 6614145,
    Int.ofNat 857519, Int.negSucc 9345475, Int.ofNat 8450619, Int.negSucc 20498, Int.negSucc 7118505, Int.ofNat 7126031, Int.negSucc 1702110, Int.negSucc 3375907,
    Int.ofNat 4319491, Int.negSucc 1697221, Int.negSucc 1200639, Int.ofNat 2096496, Int.negSucc 1075580, Int.negSucc 321626, Int.ofNat 820089, Int.negSucc 470925,
    Int.negSucc 55326, Int.ofNat 245557, Int.negSucc 107165, Int.negSucc 47324, Int.ofNat 6820, Int.ofNat 61464, Int.negSucc 49503, Int.negSucc 4071,
    Int.ofNat 121644, Int.negSucc 102355, Int.negSucc 71640, Int.ofNat 107274, Int.negSucc 2818, Int.negSucc 37076, Int.ofNat 28154, Int.negSucc 11780,
    Int.negSucc 10366, Int.ofNat 20827, Int.negSucc 9101, Int.negSucc 10507, Int.ofNat 11570, Int.negSucc 464, Int.negSucc 6024, Int.ofNat 3183,
    Int.ofNat 839, Int.negSucc 1816, Int.ofNat 673, Int.ofNat 305, Int.negSucc 418, Int.ofNat 136, Int.ofNat 63, Int.negSucc 90,
    Int.ofNat 41, Int.negSucc 1, Int.negSucc 12, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8670555360, Int.ofNat 13392779162, Int.negSucc 3245658164, Int.negSucc 8801432670, Int.ofNat 17828278046, Int.negSucc 20464764135, Int.ofNat 16207869535, Int.negSucc 7329070394,
    Int.negSucc 2440756108, Int.ofNat 9681738097, Int.negSucc 12620175417, Int.ofNat 11485280744, Int.negSucc 7916470838, Int.ofNat 3908193028, Int.negSucc 897473476, Int.negSucc 619813725,
    Int.ofNat 925278008, Int.negSucc 627471098, Int.ofNat 246791382, Int.negSucc 26777923, Int.negSucc 28075665, Int.ofNat 10792064, Int.ofNat 5017497, Int.negSucc 1915985,
    Int.negSucc 5272866, Int.ofNat 3777541, Int.ofNat 3788865, Int.negSucc 7998525, Int.ofNat 4699660, Int.ofNat 2001855, Int.negSucc 5629114, Int.ofNat 3990427,
    Int.ofNat 214623, Int.negSucc 2874611, Int.ofNat 2457588, Int.negSucc 368449, Int.negSucc 1209609, Int.ofNat 1241724, Int.negSucc 351252, Int.negSucc 390686,
    Int.ofNat 516799, Int.negSucc 213934, Int.negSucc 83378, Int.ofNat 113823, Int.negSucc 72896, Int.ofNat 45580, Int.negSucc 437, Int.ofNat 29601,
    Int.ofNat 22380, Int.negSucc 115892, Int.ofNat 21185, Int.ofNat 88579, Int.negSucc 41870, Int.negSucc 16941, Int.ofNat 21971, Int.negSucc 13188,
    Int.ofNat 3541, Int.ofNat 8460, Int.negSucc 13682, Int.ofNat 1875, Int.ofNat 8625, Int.negSucc 6658, Int.negSucc 1096, Int.ofNat 3741,
    Int.negSucc 1739, Int.negSucc 557, Int.ofNat 984, Int.negSucc 322, Int.negSucc 204, Int.ofNat 255, Int.negSucc 90, Int.negSucc 32,
    Int.ofNat 58, Int.negSucc 35, Int.ofNat 10, Int.ofNat 0, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 10089360834, Int.ofNat 17761891958, Int.negSucc 11170303980, Int.ofNat 2168778046, Int.ofNat 6931503171, Int.negSucc 13981068737, Int.ofNat 17604018471, Int.negSucc 17514328371,
    Int.ofNat 14454210471, Int.negSucc 9811756326, Int.ofNat 5086036206, Int.negSucc 1406684693, Int.negSucc 727771346, Int.ofNat 1435037893, Int.negSucc 1217949932, Int.ofNat 657125417,
    Int.negSucc 171298202, Int.negSucc 72776913, Int.ofNat 109293302, Int.negSucc 54403710, Int.ofNat 2981342, Int.ofNat 12211978, Int.negSucc 4754791, Int.negSucc 2431782,
    Int.ofNat 548718, Int.ofNat 4577910, Int.negSucc 5100313, Int.ofNat 189086, Int.ofNat 4920190, Int.negSucc 5421347, Int.ofNat 1638109, Int.ofNat 2550270,
    Int.negSucc 3695956, Int.ofNat 1729818, Int.ofNat 901337, Int.negSucc 2006531, Int.ofNat 1201848, Int.ofNat 222814, Int.negSucc 948961, Int.ofNat 711108,
    Int.negSucc 29977, Int.negSucc 416801, Int.ofNat 355322, Int.negSucc 111385, Int.negSucc 97105, Int.ofNat 185205, Int.negSucc 79479, Int.ofNat 13377,
    Int.ofNat 4047, Int.negSucc 96003, Int.ofNat 80494, Int.ofNat 50981, Int.negSucc 71496, Int.ofNat 5524, Int.ofNat 25449, Int.negSucc 15924,
    Int.ofNat 3146, Int.ofNat 2704, Int.negSucc 8933, Int.ofNat 6389, Int.ofNat 1930, Int.negSucc 5881, Int.ofNat 2332, Int.ofNat 1562,
    Int.negSucc 2100, Int.ofNat 489, Int.ofNat 766, Int.negSucc 807, Int.ofNat 237, Int.ofNat 199, Int.negSucc 283, Int.ofNat 167,
    Int.negSucc 40, Int.negSucc 22, Int.ofNat 33, Int.negSucc 23, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 4954708282, Int.ofNat 10003258554, Int.negSucc 10291408725, Int.ofNat 10728872686, Int.negSucc 11096857707, Int.ofNat 10976324326, Int.negSucc 9907930947, Int.ofNat 7673292520,
    Int.negSucc 4509619122, Int.ofNat 1088578712, Int.ofNat 1759301830, Int.negSucc 3419983780, Int.ofNat 3751069230, Int.negSucc 3080303942, Int.ofNat 1978159006, Int.negSucc 963021523,
    Int.ofNat 308012348, Int.negSucc 23293729, Int.negSucc 31132794, Int.ofNat 7091253, Int.ofNat 10863548, Int.negSucc 7943028, Int.negSucc 236201, Int.ofNat 2169215,
    Int.ofNat 216950, Int.negSucc 669802, Int.negSucc 2098847, Int.ofNat 4357478, Int.negSucc 2868477, Int.negSucc 1143577, Int.ofNat 3974715, Int.negSucc 3300944,
    Int.ofNat 260961, Int.ofNat 2188828, Int.negSucc 2302095, Int.ofNat 600126, Int.ofNat 1024962, Int.negSucc 1303417, Int.ofNat 472762, Int.ofNat 462190,
    Int.negSucc 725530, Int.ofNat 296695, Int.ofNat 191555, Int.negSucc 371560, Int.ofNat 236968, Int.ofNat 67380, Int.negSucc 188231, Int.ofNat 117717,
    Int.negSucc 51407, Int.negSucc 59268, Int.ofNat 138352, Int.negSucc 29919, Int.negSucc 78275, Int.ofNat 54043, Int.ofNat 10356, Int.negSucc 29032,
    Int.ofNat 12155, Int.ofNat 1916, Int.negSucc 8137, Int.ofNat 6239, Int.ofNat 3, Int.negSucc 4382, Int.ofNat 3039, Int.ofNat 114,
    Int.negSucc 1696, Int.ofNat 1406, Int.negSucc 441, Int.negSucc 261, Int.ofNat 451, Int.negSucc 309, Int.ofNat 101, Int.ofNat 24,
    Int.negSucc 55, Int.ofNat 39, Int.negSucc 18, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9508020729, Int.negSucc 17403741177, Int.ofNat 13081999849, Int.negSucc 7363032271, Int.ofNat 1788043515, Int.ofNat 2467388764, Int.negSucc 4923266146, Int.ofNat 5755291128,
    Int.negSucc 5496510660, Int.ofNat 4701583278, Int.negSucc 3749165282, Int.ofNat 2822553392, Int.negSucc 1992293832, Int.ofNat 1296805649, Int.negSucc 768187488, Int.ofNat 416582939,
    Int.negSucc 215784201, Int.ofNat 113756021, Int.negSucc 60104563, Int.ofNat 25872102, Int.negSucc 3693558, Int.negSucc 5812176, Int.ofNat 5242980, Int.negSucc 1481154,
    Int.ofNat 17698, Int.negSucc 1037342, Int.ofNat 1559475, Int.ofNat 258525, Int.negSucc 2843380, Int.ofNat 3487126, Int.negSucc 1355434, Int.negSucc 1677133,
    Int.ofNat 2975636, Int.negSucc 1798366, Int.negSucc 460870, Int.ofNat 1762991, Int.negSucc 1297628, Int.negSucc 34247, Int.ofNat 920107, Int.negSucc 780671,
    Int.ofNat 735, Int.ofNat 506303, Int.negSucc 433069, Int.ofNat 47697, Int.ofNat 302090, Int.negSucc 267415, Int.ofNat 6654, Int.ofNat 121749,
    Int.negSucc 152813, Int.ofNat 81714, Int.ofNat 107131, Int.negSucc 134120, Int.negSucc 2218, Int.ofNat 78847, Int.negSucc 39840, Int.negSucc 16950,
    Int.ofNat 27025, Int.negSucc 10148, Int.negSucc 7125, Int.ofNat 11097, Int.negSucc 4087, Int.negSucc 3659, Int.ofNat 4377, Int.negSucc 1221,
    Int.negSucc 749, Int.ofNat 735, Int.negSucc 248, Int.ofNat 80, Int.negSucc 82, Int.ofNat 48, Int.ofNat 12, Int.negSucc 39,
    Int.ofNat 30, Int.negSucc 12, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3746793724, Int.ofNat 6093429286, Int.negSucc 2255138232, Int.negSucc 3020175302, Int.ofNat 8342426394, Int.negSucc 12311558107, Int.ofNat 13934611126, Int.negSucc 12938412964,
    Int.ofNat 9840425415, Int.negSucc 5727229803, Int.ofNat 1824963240, Int.ofNat 947643682, Int.negSucc 2246632500, Int.ofNat 2292662550, Int.negSucc 1633671035, Int.ofNat 833846359,
    Int.negSucc 250663884, Int.negSucc 21929693, Int.ofNat 70383243, Int.negSucc 30761761, Int.negSucc 4848818, Int.ofNat 11114695, Int.negSucc 2198484, Int.negSucc 4068161,
    Int.ofNat 3316320, Int.negSucc 570173, Int.ofNat 279360, Int.negSucc 1603143, Int.ofNat 1575839, Int.ofNat 551511, Int.negSucc 2739232, Int.ofNat 2657620,
    Int.negSucc 470962, Int.negSucc 1750760, Int.ofNat 2173969, Int.negSucc 780949, Int.negSucc 799984, Int.ofNat 1268604, Int.negSucc 576210, Int.negSucc 400059,
    Int.ofNat 672187, Int.negSucc 268119, Int.negSucc 225515, Int.ofNat 418990, Int.negSucc 149262, Int.negSucc 194241, Int.ofNat 218768, Int.negSucc 94850,
    Int.negSucc 65971, Int.ofNat 191149, Int.negSucc 70758, Int.negSucc 115287, Int.ofNat 107729, Int.ofNat 13799, Int.negSucc 65361, Int.ofNat 28059,
    Int.ofNat 14111, Int.negSucc 24556, Int.ofNat 9900, Int.ofNat 7523, Int.negSucc 11196, Int.ofNat 2281, Int.ofNat 4660, Int.negSucc 3534,
    Int.negSucc 382, Int.ofNat 1804, Int.negSucc 850, Int.negSucc 226, Int.ofNat 463, Int.negSucc 223, Int.ofNat 3, Int.ofNat 59,
    Int.negSucc 39, Int.ofNat 11, Int.ofNat 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10911812392, Int.negSucc 18039405160, Int.ofNat 8284884786, Int.ofNat 3402626627, Int.negSucc 12423949080, Int.ofNat 15653355645, Int.negSucc 12637118162, Int.ofNat 5454349708,
    Int.ofNat 2540699978, Int.negSucc 8345685283, Int.ofNat 10479811024, Int.negSucc 9234496681, Int.ofNat 6083211981, Int.negSucc 2728693974, Int.ofNat 329818800, Int.ofNat 779126610,
    Int.negSucc 901161113, Int.ofNat 572624113, Int.negSucc 220746852, Int.ofNat 27609797, Int.ofNat 19753711, Int.negSucc 5424125, Int.negSucc 8362894, Int.ofNat 6481596,
    Int.ofNat 553275, Int.negSucc 2941414, Int.ofNat 1097111, Int.ofNat 163478, Int.ofNat 844206, Int.negSucc 2059006, Int.ofNat 1189122, Int.ofNat 1118570,
    Int.negSucc 2539539, Int.ofNat 1794457, Int.ofNat 280083, Int.negSucc 1641532, Int.ofNat 1373116, Int.negSucc 141473, Int.negSucc 821506, Int.ofNat 747340,
    Int.negSucc 82672, Int.negSucc 364617, Int.ofNat 347163, Int.ofNat 23284, Int.negSucc 271737, Int.ofNat 130303, Int.ofNat 71475, Int.negSucc 155212,
    Int.ofNat 129904, Int.ofNat 54079, Int.negSucc 170580, Int.ofNat 43478, Int.ofNat 97277, Int.negSucc 72430, Int.negSucc 17432, Int.ofNat 43678,
    Int.negSucc 19163, Int.negSucc 8173, Int.ofNat 17047, Int.negSucc 7666, Int.negSucc 6344, Int.ofNat 8701, Int.negSucc 1012, Int.negSucc 4620,
    Int.ofNat 3495, Int.ofNat 16, Int.negSucc 1577, Int.ofNat 1053, Int.negSucc 144, Int.negSucc 233, Int.ofNat 185, Int.negSucc 52,
    Int.negSucc 13, Int.ofNat 20, Int.negSucc 9, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7855811992, Int.negSucc 13803032038, Int.ofNat 8521760726, Int.negSucc 1107087051, Int.negSucc 6688316152, Int.ofNat 13037303192, Int.negSucc 16543559865, Int.ofNat 16651563974,
    Int.negSucc 13792075648, Int.ofNat 9178335005, Int.negSucc 4324665292, Int.ofNat 493970975, Int.ofNat 1684579445, Int.negSucc 2283259077, Int.ofNat 1850372915, Int.negSucc 1052212096,
    Int.ofNat 376360425, Int.negSucc 14295276, Int.negSucc 79656501, Int.ofNat 46537388, Int.negSucc 1372110, Int.negSucc 12382014, Int.ofNat 4075695, Int.ofNat 4740044,
    Int.negSucc 5066395, Int.ofNat 977462, Int.ofNat 1179923, Int.negSucc 408699, Int.negSucc 583872, Int.negSucc 202981, Int.ofNat 1741051, Int.negSucc 1916593,
    Int.ofNat 349770, Int.ofNat 1540901, Int.negSucc 1981609, Int.ofNat 799537, Int.ofNat 676458, Int.negSucc 1261824, Int.ofNat 689671, Int.ofNat 224820,
    Int.negSucc 570727, Int.ofNat 358132, Int.ofNat 70353, Int.negSucc 277868, Int.ofNat 85960, Int.ofNat 96070, Int.negSucc 89860, Int.ofNat 33426,
    Int.ofNat 89947, Int.negSucc 121540, Int.negSucc 49642, Int.ofNat 124333, Int.negSucc 14173, Int.negSucc 71585, Int.ofNat 36639, Int.ofNat 14833,
    Int.negSucc 22660, Int.ofNat 8923, Int.ofNat 4184, Int.negSucc 10307, Int.ofNat 4916, Int.ofNat 4346, Int.negSucc 6296, Int.ofNat 1369,
    Int.ofNat 2612, Int.negSucc 2296, Int.ofNat 219, Int.ofNat 831, Int.negSucc 590, Int.ofNat 41, Int.ofNat 205, Int.negSucc 168,
    Int.ofNat 57, Int.ofNat 9, Int.negSucc 26, Int.ofNat 20, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0
]
]

private def st_HH_ccc7_p6 : List (List Int) := [
  [
    Int.negSucc 10603241235, Int.ofNat 17648025629, Int.negSucc 8369072183, Int.negSucc 3059408482, Int.ofNat 12445396733, Int.negSucc 16719550150, Int.ofNat 15064509268, Int.negSucc 8969652656,
    Int.ofNat 1299789775, Int.ofNat 5076623776, Int.negSucc 8416421718, Int.ofNat 8524481910, Int.negSucc 6423060743, Int.ofNat 3590736995, Int.negSucc 1226348129, Int.negSucc 130380988,
    Int.ofNat 557748889, Int.negSucc 451456505, Int.ofNat 205528144, Int.negSucc 37337566, Int.negSucc 16121333, Int.ofNat 8286456, Int.ofNat 5706701, Int.negSucc 6253378,
    Int.negSucc 191190, Int.ofNat 3515572, Int.negSucc 2144862, Int.ofNat 14219, Int.ofNat 162840, Int.ofNat 732292, Int.negSucc 556006, Int.negSucc 787390,
    Int.ofNat 1834233, Int.negSucc 1341473, Int.negSucc 287798, Int.ofNat 1431664, Int.negSucc 1299492, Int.ofNat 224192, Int.ofNat 737915, Int.negSucc 780183,
    Int.ofNat 271157, Int.ofNat 233919, Int.negSucc 378352, Int.ofNat 102860, Int.ofNat 108675, Int.negSucc 83542, Int.ofNat 35055, Int.ofNat 55275,
    Int.negSucc 69550, Int.negSucc 67783, Int.ofNat 73397, Int.ofNat 50833, Int.negSucc 72644, Int.negSucc 15291, Int.ofNat 44432, Int.negSucc 5659,
    Int.negSucc 15687, Int.ofNat 7673, Int.negSucc 753, Int.negSucc 1634, Int.ofNat 3693, Int.negSucc 2468, Int.negSucc 1215, Int.ofNat 2370,
    Int.negSucc 372, Int.negSucc 1387, Int.ofNat 1154, Int.negSucc 20, Int.negSucc 611, Int.ofNat 517, Int.negSucc 176, Int.negSucc 44,
    Int.ofNat 95, Int.negSucc 64, Int.ofNat 27, Int.negSucc 6, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8845595892, Int.ofNat 15625739942, Int.negSucc 10110418342, Int.ofNat 2897944702, Int.ofNat 3910069581, Int.negSucc 8657041884, Int.ofNat 10635083030, Int.negSucc 10123291016,
    Int.ofNat 8039368457, Int.negSucc 5444242811, Int.ofNat 3147855256, Int.negSucc 1542808964, Int.ofNat 651742220, Int.negSucc 284332897, Int.ofNat 198510920, Int.negSucc 203503856,
    Int.ofNat 196511012, Int.negSucc 151564601, Int.ofNat 86855113, Int.negSucc 30929271, Int.ofNat 175307, Int.ofNat 6687887, Int.negSucc 1920469, Int.negSucc 2898419,
    Int.ofNat 3163437, Int.negSucc 755409, Int.negSucc 950646, Int.ofNat 958096, Int.negSucc 317251, Int.ofNat 388344, Int.negSucc 899629, Int.ofNat 874715,
    Int.ofNat 35862, Int.negSucc 1205410, Int.ofNat 1440945, Int.negSucc 604715, Int.negSucc 560593, Int.ofNat 1150678, Int.negSucc 728153, Int.negSucc 74218,
    Int.ofNat 566718, Int.negSucc 537997, Int.ofNat 96968, Int.ofNat 227774, Int.negSucc 206322, Int.ofNat 95195, Int.ofNat 40286, Int.negSucc 97852,
    Int.negSucc 6153, Int.ofNat 34168, Int.ofNat 40964, Int.negSucc 18975, Int.negSucc 55743, Int.ofNat 26336, Int.ofNat 37595, Int.negSucc 26748,
    Int.negSucc 13175, Int.ofNat 14776, Int.ofNat 1878, Int.negSucc 5067, Int.negSucc 57, Int.ofNat 1628, Int.negSucc 710, Int.ofNat 689,
    Int.negSucc 720, Int.negSucc 173, Int.ofNat 1027, Int.negSucc 955, Int.ofNat 299, Int.ofNat 218, Int.negSucc 333, Int.ofNat 209,
    Int.negSucc 64, Int.negSucc 12, Int.ofNat 29, Int.negSucc 21, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 1281011319, Int.ofNat 2826543480, Int.negSucc 3565615605, Int.ofNat 4604927110, Int.negSucc 5642505724, Int.ofNat 6296588497, Int.negSucc 6228742266, Int.ofNat 5298623623,
    Int.negSucc 3659104343, Int.ofNat 1720473472, Int.ofNat 14099598, Int.negSucc 1157601081, Int.ofNat 1581208329, Int.negSucc 1420854331, Int.ofNat 962606269, Int.negSucc 487074509,
    Int.ofNat 159411776, Int.negSucc 8566742, Int.negSucc 23193002, Int.ofNat 9971038, Int.ofNat 2325379, Int.negSucc 2966521, Int.negSucc 857275, Int.ofNat 2075095,
    Int.negSucc 192988, Int.negSucc 1565976, Int.ofNat 1575553, Int.negSucc 497277, Int.negSucc 190126, Int.ofNat 207983, Int.negSucc 261687, Int.ofNat 604959,
    Int.negSucc 941802, Int.ofNat 593271, Int.ofNat 337661, Int.negSucc 1048853, Int.ofNat 1008108, Int.negSucc 193346, Int.negSucc 643088, Int.ofNat 806294,
    Int.negSucc 399043, Int.negSucc 218123, Int.ofNat 515707, Int.negSucc 290109, Int.negSucc 20604, Int.ofNat 201190, Int.negSucc 210768, Int.ofNat 10873,
    Int.ofNat 103227, Int.negSucc 34479, Int.ofNat 17660, Int.negSucc 30170, Int.negSucc 32961, Int.ofNat 66018, Int.ofNat 1465, Int.negSucc 51583,
    Int.ofNat 16820, Int.ofNat 24019, Int.negSucc 16410, Int.negSucc 6542, Int.ofNat 10180, Int.negSucc 1575, Int.negSucc 2930, Int.ofNat 1779,
    Int.negSucc 224, Int.ofNat 62, Int.negSucc 207, Int.ofNat 26, Int.ofNat 206, Int.negSucc 231, Int.ofNat 113, Int.negSucc 4,
    Int.negSucc 38, Int.ofNat 34, Int.negSucc 18, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6286068096, Int.negSucc 11519631226, Int.ofNat 8763770060, Int.negSucc 5301439419, Int.ofNat 2225984657, Int.negSucc 232705059, Int.negSucc 602709272, Int.ofNat 691745773,
    Int.negSucc 584645844, Int.ofNat 643674638, Int.negSucc 916642136, Int.ofNat 1227877666, Int.negSucc 1372094984, Int.ofNat 1262941835, Int.negSucc 961435806, Int.ofNat 604050595,
    Int.negSucc 309246413, Int.ofNat 125760821, Int.negSucc 39200857, Int.ofNat 9059152, Int.negSucc 1260931, Int.negSucc 505441, Int.ofNat 610713, Int.ofNat 307489,
    Int.negSucc 1010351, Int.ofNat 723144, Int.ofNat 238309, Int.negSucc 928248, Int.ofNat 844305, Int.negSucc 487013, Int.ofNat 183225, Int.negSucc 14248,
    Int.negSucc 288170, Int.ofNat 733499, Int.negSucc 797147, Int.ofNat 338069, Int.ofNat 439191, Int.negSucc 927228, Int.ofNat 637344, Int.ofNat 41893,
    Int.negSucc 593732, Int.ofNat 628734, Int.negSucc 129761, Int.negSucc 292376, Int.ofNat 359378, Int.negSucc 183660, Int.negSucc 119830, Int.ofNat 221446,
    Int.negSucc 67627, Int.negSucc 37231, Int.ofNat 55710, Int.negSucc 74299, Int.ofNat 36640, Int.ofNat 60862, Int.negSucc 73925, Int.negSucc 12533,
    Int.ofNat 56744, Int.negSucc 15465, Int.negSucc 25963, Int.ofNat 18664, Int.ofNat 4599, Int.negSucc 9831, Int.ofNat 1826, Int.ofNat 3217,
    Int.negSucc 1936, Int.negSucc 547, Int.ofNat 1130, Int.negSucc 455, Int.negSucc 133, Int.ofNat 248, Int.negSucc 130, Int.ofNat 21,
    Int.ofNat 18, Int.negSucc 17, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1892960425, Int.ofNat 3443868503, Int.negSucc 2390077142, Int.ofNat 611126413, Int.ofNat 1741672671, Int.negSucc 4256661311, Int.ofNat 6326637227, Int.negSucc 7372487950,
    Int.ofNat 7105401455, Int.negSucc 5672842863, Int.ofNat 3596429785, Int.negSucc 1536804461, Int.ofNat 16479046, Int.ofNat 754272203, Int.negSucc 879286670, Int.ofNat 639937324,
    Int.negSucc 320582731, Int.ofNat 92530100, Int.ofNat 6116458, Int.negSucc 18860788, Int.ofNat 4273128, Int.ofNat 4511327, Int.negSucc 2951122, Int.negSucc 906806,
    Int.ofNat 1520595, Int.ofNat 257267, Int.negSucc 1469707, Int.ofNat 854294, Int.ofNat 344949, Int.negSucc 874984, Int.ofNat 627933, Int.negSucc 237739,
    Int.ofNat 179503, Int.negSucc 89598, Int.negSucc 253672, Int.ofNat 651762, Int.negSucc 696187, Int.ofNat 121751, Int.ofNat 553983, Int.negSucc 752689,
    Int.ofNat 387161, Int.ofNat 275406, Int.negSucc 587866, Int.ofNat 351591, Int.ofNat 50106, Int.negSucc 333278, Int.ofNat 289760, Int.ofNat 5670,
    Int.negSucc 170542, Int.ofNat 122637, Int.negSucc 39834, Int.negSucc 43706, Int.ofNat 106977, Int.negSucc 52438, Int.negSucc 64107, Int.ofNat 77126,
    Int.ofNat 7088, Int.negSucc 51682, Int.ofNat 18794, Int.ofNat 18570, Int.negSucc 16154, Int.negSucc 2524, Int.ofNat 8369, Int.negSucc 2169,
    Int.negSucc 3124, Int.ofNat 2891, Int.negSucc 457, Int.negSucc 896, Int.ofNat 823, Int.negSucc 298, Int.negSucc 33, Int.ofNat 107,
    Int.negSucc 70, Int.ofNat 26, Int.negSucc 4, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16344726270, Int.negSucc 28167596227, Int.ofNat 16290847395, Int.negSucc 1389080151, Int.negSucc 11417371495, Int.ofNat 18295303045, Int.negSucc 18052203132, Int.ofNat 12228763519,
    Int.negSucc 4039862884, Int.negSucc 3198872864, Int.ofNat 7375142934, Int.negSucc 8089413396, Int.ofNat 6321004986, Int.negSucc 3608050674, Int.ofNat 1244221865, Int.ofNat 149781376,
    Int.negSucc 604633699, Int.ofNat 501576047, Int.negSucc 240637505, Int.ofNat 52636485, Int.ofNat 15063606, Int.negSucc 12628292, Int.negSucc 2346967, Int.ofNat 5559430,
    Int.negSucc 763205, Int.negSucc 2456082, Int.ofNat 1242684, Int.ofNat 1139227, Int.negSucc 1630179, Int.ofNat 480527, Int.ofNat 604341, Int.negSucc 642846,
    Int.ofNat 233483, Int.negSucc 141951, Int.ofNat 268046, Int.negSucc 212177, Int.negSucc 265491, Int.ofNat 691156, Int.negSucc 515694, Int.negSucc 62475,
    Int.ofNat 598771, Int.negSucc 591186, Int.ofNat 63522, Int.ofNat 369077, Int.negSucc 423520, Int.ofNat 153210, Int.ofNat 207791, Int.negSucc 279723,
    Int.ofNat 83655, Int.ofNat 71982, Int.negSucc 123502, Int.ofNat 96215, Int.ofNat 12792, Int.negSucc 109820, Int.ofNat 66089, Int.ofNat 46565,
    Int.negSucc 69477, Int.ofNat 4371, Int.ofNat 36633, Int.negSucc 17094, Int.negSucc 11537, Int.ofNat 12913, Int.ofNat 194, Int.negSucc 6383,
    Int.ofNat 3314, Int.ofNat 900, Int.negSucc 1899, Int.ofNat 840, Int.ofNat 136, Int.negSucc 367, Int.ofNat 200, Int.negSucc 27,
    Int.negSucc 37, Int.ofNat 35, Int.negSucc 16, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 13130444080, Int.ofNat 22735147308, Int.negSucc 13823513510, Int.ofNat 3643734662, Int.ofNat 3368466424, Int.negSucc 4644319890, Int.ofNat 546301981, Int.ofNat 6155200996,
    Int.negSucc 11939403624, Int.ofNat 14311786266, Int.negSucc 12762895409, Int.ofNat 8570447755, Int.negSucc 3786421559, Int.ofNat 114098009, Int.ofNat 1731271158, Int.negSucc 1995023208,
    Int.ofNat 1413354391, Int.negSucc 689858257, Int.ofNat 203808985, Int.negSucc 6248124, Int.negSucc 20376433, Int.ofNat 359501, Int.ofNat 7941085, Int.negSucc 2374860,
    Int.negSucc 2836336, Int.ofNat 2032469, Int.ofNat 923506, Int.negSucc 1563356, Int.ofNat 52644, Int.ofNat 1204105, Int.negSucc 949394, Int.ofNat 1858,
    Int.ofNat 404147, Int.negSucc 259798, Int.ofNat 99693, Int.negSucc 254461, Int.ofNat 402326, Int.negSucc 87483, Int.negSucc 409471, Int.ofNat 623002,
    Int.negSucc 306959, Int.negSucc 299174, Int.ofNat 563184, Int.negSucc 324642, Int.negSucc 100867, Int.ofNat 377349, Int.negSucc 274495, Int.negSucc 38531,
    Int.ofNat 196867, Int.negSucc 146249, Int.ofNat 19714, Int.ofNat 93009, Int.negSucc 122310, Int.ofNat 21643, Int.ofNat 88468, Int.negSucc 69431,
    Int.negSucc 22568, Int.ofNat 52350, Int.negSucc 9749, Int.negSucc 24103, Int.ofNat 15289, Int.ofNat 5177, Int.negSucc 9631, Int.ofNat 2436,
    Int.ofNat 2638, Int.negSucc 2067, Int.negSucc 110, Int.ofNat 875, Int.negSucc 401, Int.negSucc 157, Int.ofNat 308, Int.negSucc 191,
    Int.ofNat 46, Int.ofNat 25, Int.negSucc 37, Int.ofNat 25, Int.negSucc 13, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 7377457240, Int.ofNat 12587126025, Int.negSucc 6665248042, Int.negSucc 1400558074, Int.ofNat 9375411922, Int.negSucc 15033297080, Int.ofNat 16868906823, Int.negSucc 14622168445,
    Int.ofNat 9355599739, Int.negSucc 3001670002, Int.negSucc 2433035185, Int.ofNat 5629472069, Int.negSucc 6329146164, Int.ofNat 5190016934, Int.negSucc 3281463016, Int.ofNat 1534354200,
    Int.negSucc 421378687, Int.negSucc 47313694, Int.ofNat 116282702, Int.negSucc 49023125, Int.negSucc 4366927, Int.ofNat 12583809, Int.negSucc 1176331, Int.negSucc 5133707,
    Int.ofNat 2539405, Int.ofNat 1476017, Int.negSucc 1768148, Int.negSucc 281663, Int.ofNat 1365426, Int.negSucc 604036, Int.negSucc 597057, Int.ofNat 822645,
    Int.negSucc 293394, Int.negSucc 121135, Int.ofNat 100326, Int.ofNat 39203, Int.ofNat 134247, Int.negSucc 398720, Int.ofNat 328468, Int.ofNat 72798,
    Int.negSucc 486731, Int.ofNat 461288, Int.negSucc 17347, Int.negSucc 357166, Int.ofNat 392661, Int.negSucc 109449, Int.negSucc 223572, Int.ofNat 271366,
    Int.negSucc 79734, Int.negSucc 91407, Int.ofNat 146847, Int.negSucc 88914, Int.negSucc 40522, Int.ofNat 114542, Int.negSucc 49065, Int.negSucc 53316,
    Int.ofNat 59823, Int.ofNat 4176, Int.negSucc 36312, Int.ofNat 14340, Int.ofNat 11753, Int.negSucc 12270, Int.ofNat 745, Int.ofNat 4311,
    Int.negSucc 1812, Int.negSucc 1104, Int.ofNat 1252, Int.negSucc 78, Int.negSucc 611, Int.ofNat 526, Int.negSucc 180, Int.negSucc 44,
    Int.ofNat 98, Int.negSucc 69, Int.ofNat 32, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_ccc7_p7 : List (List Int) := [
  [
    Int.ofNat 10108969910, Int.negSucc 17528393083, Int.ofNat 10618839931, Int.negSucc 2404491143, Int.negSucc 3832783746, Int.ofNat 5936081482, Int.negSucc 3723426300, Int.negSucc 1168916896,
    Int.ofNat 6264528274, Int.negSucc 9464807755, Int.ofNat 9879476118, Int.negSucc 7939331665, Int.ofNat 4882378263, Int.negSucc 2005521580, Int.ofNat 101654624, Int.ofNat 697433020,
    Int.negSucc 722882953, Int.ofNat 432912546, Int.negSucc 156938171, Int.ofNat 16372119, Int.ofNat 14213031, Int.negSucc 3248080, Int.negSucc 5107774, Int.ofNat 2933552,
    Int.ofNat 1354735, Int.negSucc 1900514, Int.negSucc 9345, Int.ofNat 978554, Int.negSucc 257871, Int.negSucc 730523, Int.ofNat 730372, Int.negSucc 36036,
    Int.negSucc 411499, Int.ofNat 355325, Int.negSucc 106216, Int.ofNat 66048, Int.negSucc 135424, Int.negSucc 7618, Int.ofNat 268993, Int.negSucc 402831,
    Int.ofNat 187305, Int.ofNat 238326, Int.negSucc 423765, Int.ofNat 250708, Int.ofNat 90723, Int.negSucc 319750, Int.ofNat 225306, Int.ofNat 34944,
    Int.negSucc 180335, Int.ofNat 150208, Int.negSucc 18274, Int.negSucc 101043, Int.ofNat 115707, Int.negSucc 11980, Int.negSucc 81718, Int.ofNat 57570,
    Int.ofNat 22979, Int.negSucc 47059, Int.ofNat 10118, Int.ofNat 19858, Int.negSucc 14365, Int.negSucc 2039, Int.ofNat 6458, Int.negSucc 1477,
    Int.negSucc 2151, Int.ofNat 1456, Int.ofNat 418, Int.negSucc 1034, Int.ofNat 546, Int.ofNat 37, Int.negSucc 249, Int.ofNat 187,
    Int.negSucc 68, Int.negSucc 2, Int.ofNat 21, Int.negSucc 17, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 3976795173, Int.ofNat 7271522391, Int.negSucc 5639361997, Int.ofNat 4033623643, Int.negSucc 3372645487, Int.ofNat 3946162543, Int.negSucc 5255522848, Int.ofNat 6342921937,
    Int.negSucc 6373891091, Int.ofNat 5098832527, Int.negSucc 2934056416, Int.ofNat 665977458, Int.ofNat 993695812, Int.negSucc 1726490637, Int.ofNat 1653144522, Int.negSucc 1149709660,
    Int.ofNat 596508359, Int.negSucc 212809757, Int.ofNat 34530367, Int.ofNat 9321542, Int.negSucc 3675662, Int.negSucc 3353871, Int.ofNat 1994963, Int.ofNat 1225520,
    Int.negSucc 1588699, Int.ofNat 74815, Int.ofNat 680625, Int.negSucc 183999, Int.negSucc 420444, Int.ofNat 302568, Int.ofNat 242215, Int.negSucc 470497,
    Int.ofNat 260672, Int.ofNat 52750, Int.negSucc 168162, Int.ofNat 118982, Int.negSucc 139669, Int.ofNat 191766, Int.negSucc 121435, Int.negSucc 95066,
    Int.ofNat 319235, Int.negSucc 284581, Int.ofNat 1276, Int.ofNat 256769, Int.negSucc 298058, Int.ofNat 89262, Int.ofNat 167016, Int.negSucc 227668,
    Int.ofNat 96383, Int.ofNat 66049, Int.negSucc 138149, Int.ofNat 88512, Int.ofNat 32512, Int.negSucc 99002, Int.ofNat 44528, Int.ofNat 42843,
    Int.negSucc 54005, Int.ofNat 3572, Int.ofNat 27977, Int.negSucc 15841, Int.negSucc 5228, Int.ofNat 8764, Int.negSucc 1074, Int.negSucc 3460,
    Int.ofNat 1951, Int.ofNat 770, Int.negSucc 1497, Int.ofNat 714, Int.ofNat 101, Int.negSucc 356, Int.ofNat 243, Int.negSucc 77,
    Int.negSucc 11, Int.ofNat 30, Int.negSucc 21, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1139052593, Int.negSucc 2218455509, Int.ofNat 2074154790, Int.negSucc 1915302914, Int.ofNat 1776143470, Int.negSucc 1609598582, Int.ofNat 1312587301, Int.negSucc 808258370,
    Int.ofNat 124433199, Int.ofNat 593826556, Int.negSucc 1150432341, Int.ofNat 1400641608, Int.negSucc 1322076432, Int.ofNat 1013775563, Int.negSucc 631810733, Int.ofNat 309285902,
    Int.negSucc 107734801, Int.ofNat 18311360, Int.ofNat 3745477, Int.negSucc 1756532, Int.negSucc 1238012, Int.ofNat 593813, Int.ofNat 728316, Int.negSucc 726472,
    Int.negSucc 55942, Int.ofNat 410277, Int.negSucc 163671, Int.negSucc 79709, Int.negSucc 258, Int.ofNat 228281, Int.negSucc 233595, Int.ofNat 8858,
    Int.ofNat 194583, Int.negSucc 240899, Int.ofNat 141709, Int.negSucc 55189, Int.negSucc 1283, Int.ofNat 103252, Int.negSucc 192541, Int.ofNat 212915,
    Int.negSucc 69249, Int.negSucc 165245, Int.ofNat 263941, Int.negSucc 167424, Int.negSucc 53261, Int.ofNat 221488, Int.negSucc 179431, Int.ofNat 6786,
    Int.ofNat 126636, Int.negSucc 138532, Int.ofNat 38646, Int.ofNat 73804, Int.negSucc 100033, Int.ofNat 21496, Int.ofNat 60886, Int.negSucc 55198,
    Int.negSucc 5589, Int.ofNat 35524, Int.negSucc 16110, Int.negSucc 9076, Int.ofNat 11187, Int.negSucc 460, Int.negSucc 5057, Int.ofNat 2575,
    Int.ofNat 1184, Int.negSucc 2080, Int.ofNat 942, Int.ofNat 175, Int.negSucc 495, Int.ofNat 319, Int.negSucc 89, Int.negSucc 24,
    Int.ofNat 42, Int.negSucc 27, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 192409365, Int.negSucc 398723449, Int.ofNat 438184960, Int.negSucc 498588619, Int.ofNat 576864697, Int.negSucc 671001006, Int.ofNat 773923466, Int.negSucc 866583804,
    Int.ofNat 918862308, Int.negSucc 901141094, Int.ofNat 800995605, Int.negSucc 633359661, Int.ofNat 436368967, Int.negSucc 254550123, Int.ofNat 119734529, Int.negSucc 40916387,
    Int.ofNat 7079685, Int.ofNat 1238902, Int.negSucc 662849, Int.negSucc 377445, Int.ofNat 185448, Int.ofNat 204933, Int.negSucc 126846, Int.negSucc 167488,
    Int.ofNat 264760, Int.negSucc 112464, Int.negSucc 18621, Int.ofNat 31273, Int.ofNat 2863, Int.ofNat 43286, Int.negSucc 152519, Int.ofNat 188027,
    Int.negSucc 121579, Int.negSucc 11582, Int.ofNat 113449, Int.negSucc 146791, Int.ofNat 150911, Int.negSucc 104619, Int.ofNat 10867, Int.ofNat 112880,
    Int.negSucc 204207, Int.ofNat 155254, Int.ofNat 7535, Int.negSucc 165489, Int.ofNat 206665, Int.negSucc 85021, Int.negSucc 84821, Int.ofNat 160614,
    Int.negSucc 103548, Int.negSucc 20328, Int.ofNat 99731, Int.negSucc 82047, Int.negSucc 7921, Int.ofNat 72731, Int.negSucc 48682, Int.negSucc 16600,
    Int.ofNat 40804, Int.negSucc 14406, Int.negSucc 13228, Int.ofNat 13192, Int.ofNat 493, Int.negSucc 6798, Int.ofNat 3216, Int.ofNat 1666,
    Int.negSucc 2752, Int.ofNat 1214, Int.ofNat 258, Int.negSucc 662, Int.ofNat 414, Int.negSucc 105, Int.negSucc 40, Int.ofNat 58,
    Int.negSucc 34, Int.ofNat 12, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 313190888, Int.ofNat 624812851, Int.negSucc 619641406, Int.ofNat 609524617, Int.negSucc 592538243, Int.ofNat 566139129, Int.negSucc 527346621, Int.ofNat 473390593,
    Int.negSucc 403525055, Int.ofNat 320863068, Int.negSucc 233182650, Int.ofNat 151087910, Int.negSucc 84468652, Int.ofNat 38668454, Int.negSucc 13067978, Int.ofNat 2328850,
    Int.ofNat 304005, Int.negSucc 152522, Int.negSucc 163082, Int.ofNat 124660, Int.negSucc 14152, Int.ofNat 42801, Int.negSucc 99395, Int.ofNat 87870,
    Int.ofNat 9388, Int.negSucc 83661, Int.ofNat 101837, Int.negSucc 97477, Int.ofNat 93548, Int.negSucc 94348, Int.ofNat 46532, Int.ofNat 39035,
    Int.negSucc 115830, Int.ofNat 150764, Int.negSucc 113472, Int.ofNat 45933, Int.ofNat 33495, Int.negSucc 114907, Int.ofNat 144418, Int.negSucc 122035,
    Int.ofNat 19376, Int.ofNat 111086, Int.negSucc 164449, Int.ofNat 119318, Int.ofNat 10698, Int.negSucc 126011, Int.ofNat 127244, Int.negSucc 38077,
    Int.negSucc 63307, Int.ofNat 101538, Int.negSucc 48434, Int.negSucc 36713, Int.ofNat 74646, Int.negSucc 34600, Int.negSucc 27669, Int.ofNat 42302,
    Int.negSucc 10367, Int.negSucc 17148, Int.ofNat 14200, Int.ofNat 1902, Int.negSucc 8493, Int.ofNat 3714, Int.ofNat 2235, Int.negSucc 3465,
    Int.ofNat 1498, Int.ofNat 353, Int.negSucc 852, Int.ofNat 524, Int.negSucc 124, Int.negSucc 60, Int.ofNat 78, Int.negSucc 43,
    Int.ofNat 14, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 134085849, Int.negSucc 265194433, Int.ofNat 256269792, Int.negSucc 241529940, Int.ofNat 221218231, Int.negSucc 195872445, Int.ofNat 166378270, Int.negSucc 134202091,
    Int.ofNat 101398885, Int.negSucc 70533761, Int.ofNat 44140046, Int.negSucc 24072172, Int.ofNat 10875764, Int.negSucc 3695520, Int.ofNat 722447, Int.ofNat 26620,
    Int.negSucc 7433, Int.negSucc 50747, Int.ofNat 24016, Int.ofNat 31890, Int.negSucc 45411, Int.ofNat 54323, Int.negSucc 73374, Int.ofNat 98798,
    Int.negSucc 104704, Int.ofNat 71794, Int.negSucc 31110, Int.negSucc 18314, Int.ofNat 56343, Int.negSucc 94602, Int.ofNat 120815, Int.negSucc 109011,
    Int.ofNat 64840, Int.ofNat 12590, Int.negSucc 82726, Int.ofNat 120728, Int.negSucc 121962, Int.ofNat 69407, Int.ofNat 9073, Int.negSucc 91260,
    Int.ofNat 138035, Int.negSucc 102312, Int.ofNat 10347, Int.ofNat 88140, Int.negSucc 128916, Int.ofNat 72084, Int.ofNat 24709, Int.negSucc 91082,
    Int.ofNat 82185, Int.negSucc 8321, Int.negSucc 56904, Int.ofNat 65133, Int.negSucc 15505, Int.negSucc 36316, Int.ofNat 39143, Int.negSucc 4302,
    Int.negSucc 20141, Int.ofNat 13746, Int.ofNat 3783, Int.negSucc 9910, Int.ofNat 3894, Int.ofNat 2904, Int.negSucc 4158, Int.ofNat 1750,
    Int.ofNat 470, Int.negSucc 1055, Int.ofNat 642, Int.negSucc 144, Int.negSucc 83, Int.ofNat 102, Int.negSucc 55, Int.ofNat 16,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 36212505, Int.ofNat 71176256, Int.negSucc 67502202, Int.ofNat 61651556, Int.negSucc 54012876, Int.ofNat 45139667, Int.negSucc 35686072, Int.ofNat 26400266,
    Int.negSucc 17991931, Int.ofNat 11068253, Int.negSucc 5950973, Int.ofNat 2664855, Int.negSucc 888785, Int.ofNat 155317, Int.ofNat 46365, Int.negSucc 53624,
    Int.ofNat 52559, Int.negSucc 65349, Int.ofNat 80807, Int.negSucc 82950, Int.ofNat 72401, Int.negSucc 63027, Int.ofNat 40203, Int.negSucc 14805,
    Int.negSucc 26444, Int.ofNat 59787, Int.negSucc 84840, Int.ofNat 93338, Int.negSucc 81542, Int.ofNat 55991, Int.negSucc 8653, Int.negSucc 43517,
    Int.ofNat 86747, Int.negSucc 105993, Int.ofNat 84364, Int.negSucc 36284, Int.negSucc 27716, Int.ofNat 86518, Int.negSucc 106121, Int.ofNat 87441,
    Int.negSucc 21742, Int.negSucc 55496, Int.ofNat 93846, Int.negSucc 80572, Int.ofNat 12067, Int.ofNat 58283, Int.negSucc 76282, Int.ofNat 39736,
    Int.ofNat 23927, Int.negSucc 62850, Int.ofNat 46001, Int.ofNat 4225, Int.negSucc 40166, Int.ofNat 31486, Int.ofNat 2758, Int.negSucc 21479,
    Int.ofNat 11623, Int.ofNat 5991, Int.negSucc 10803, Int.ofNat 3611, Int.ofNat 3671, Int.negSucc 4760, Int.ofNat 1917, Int.ofNat 616,
    Int.negSucc 1261, Int.ofNat 757, Int.negSucc 161, Int.negSucc 108, Int.ofNat 127, Int.negSucc 67, Int.ofNat 19, Int.ofNat 0,
    Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7203198, Int.negSucc 14072641, Int.ofNat 13122493, Int.negSucc 11635533, Int.ofNat 9779871, Int.negSucc 7724509, Int.ofNat 5686286, Int.negSucc 3831830,
    Int.ofNat 2317839, Int.negSucc 1200512, Int.ofNat 490857, Int.negSucc 105389, Int.negSucc 50285, Int.ofNat 90069, Int.negSucc 83210, Int.ofNat 68262,
    Int.negSucc 54548, Int.ofNat 33119, Int.negSucc 11542, Int.negSucc 19723, Int.ofNat 42958, Int.negSucc 69526, Int.ofNat 84467, Int.negSucc 93208,
    Int.ofNat 87469, Int.negSucc 64371, Int.ofNat 32626, Int.ofNat 12027, Int.negSucc 50880, Int.ofNat 84249, Int.negSucc 99174, Int.ofNat 86307,
    Int.negSucc 53860, Int.negSucc 1973, Int.ofNat 53865, Int.negSucc 88557, Int.ofNat 96213, Int.negSucc 60711, Int.ofNat 9402, Int.ofNat 49719,
    Int.negSucc 84123, Int.ofNat 68669, Int.negSucc 22846, Int.negSucc 39006, Int.ofNat 73161, Int.negSucc 51538, Int.ofNat 2926, Int.ofNat 46312,
    Int.negSucc 58733, Int.ofNat 22168, Int.ofNat 19807, Int.negSucc 37918, Int.ofNat 20667, Int.ofNat 9284, Int.negSucc 20609, Int.ofNat 7989,
    Int.ofNat 8206, Int.negSucc 10948, Int.ofNat 2790, Int.ofNat 4497, Int.negSucc 5196, Int.ofNat 1952, Int.ofNat 800, Int.negSucc 1457,
    Int.ofNat 857, Int.negSucc 171, Int.negSucc 137, Int.ofNat 154, Int.negSucc 80, Int.ofNat 22, Int.ofNat 2, Int.negSucc 6,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc7_p8 : List (List Int) := [
  [
    Int.negSucc 1101531, Int.ofNat 2137708, Int.negSucc 1956099, Int.ofNat 1676856, Int.negSucc 1342696, Int.ofNat 988598, Int.negSucc 662356, Int.ofNat 386750,
    Int.negSucc 188753, Int.ofNat 59470, Int.ofNat 948, Int.negSucc 24287, Int.ofNat 16469, Int.negSucc 5921, Int.negSucc 13950, Int.ofNat 27218,
    Int.negSucc 45720, Int.ofNat 58163, Int.negSucc 70133, Int.ofNat 75507, Int.negSucc 72806, Int.ofNat 65115, Int.negSucc 44616, Int.ofNat 22784,
    Int.ofNat 9528, Int.negSucc 36052, Int.ofNat 60824, Int.negSucc 72299, Int.ofNat 68717, Int.negSucc 50921, Int.ofNat 17141, Int.ofNat 20495,
    Int.negSucc 54693, Int.ofNat 74294, Int.negSucc 68685, Int.ofNat 42497, Int.negSucc 1031, Int.negSucc 42036, Int.ofNat 62769, Int.negSucc 61732,
    Int.ofNat 28656, Int.ofNat 15443, Int.negSucc 43546, Int.ofNat 49293, Int.negSucc 17968, Int.negSucc 21204, Int.ofNat 41147, Int.negSucc 34365,
    Int.ofNat 1550, Int.ofNat 27752, Int.negSucc 30026, Int.ofNat 8948, Int.ofNat 13708, Int.negSucc 17387, Int.ofNat 3385, Int.ofNat 9982,
    Int.negSucc 10198, Int.ofNat 1459, Int.ofNat 5303, Int.negSucc 5398, Int.ofNat 1822, Int.ofNat 1020, Int.negSucc 1628, Int.ofNat 931,
    Int.negSucc 170, Int.negSucc 167, Int.ofNat 180, Int.negSucc 92, Int.ofNat 24, Int.ofNat 3, Int.negSucc 8, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 151898, Int.negSucc 298118, Int.ofNat 268580, Int.negSucc 233946, Int.ofNat 186350, Int.negSucc 147132, Int.ofNat 107550, Int.negSucc 85820,
    Int.ofNat 68160, Int.negSucc 67176, Int.ofNat 65722, Int.negSucc 73068, Int.ofNat 74449, Int.negSucc 77812, Int.ofNat 74369, Int.negSucc 68524,
    Int.ofNat 58024, Int.negSucc 41402, Int.ofNat 23766, Int.ofNat 1171, Int.negSucc 21803, Int.ofNat 46125, Int.negSucc 60892, Int.ofNat 71318,
    Int.negSucc 69855, Int.ofNat 56149, Int.negSucc 34532, Int.ofNat 1396, Int.ofNat 29220, Int.negSucc 57916, Int.ofNat 73728, Int.negSucc 70236,
    Int.ofNat 53659, Int.negSucc 17405, Int.negSucc 17802, Int.ofNat 46814, Int.negSucc 60557, Int.ofNat 44428, Int.negSucc 19383, Int.negSucc 17873,
    Int.ofNat 41921, Int.negSucc 38126, Int.ofNat 18740, Int.ofNat 17543, Int.negSucc 42240, Int.ofNat 35814, Int.negSucc 14967, Int.negSucc 16406,
    Int.ofNat 33584, Int.negSucc 18702, Int.negSucc 1112, Int.ofNat 14957, Int.negSucc 12226, Int.negSucc 1359, Int.ofNat 10865, Int.negSucc 8533,
    Int.negSucc 238, Int.ofNat 5971, Int.negSucc 5311, Int.ofNat 1515, Int.ofNat 1268, Int.negSucc 1758, Int.ofNat 967, Int.negSucc 153,
    Int.negSucc 199, Int.ofNat 205, Int.negSucc 103, Int.ofNat 25, Int.ofNat 5, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 45796, Int.ofNat 92955, Int.negSucc 87655, Int.ofNat 86106, Int.negSucc 78862, Int.ofNat 77468, Int.negSucc 70760, Int.ofNat 71242,
    Int.negSucc 64980, Int.ofNat 65806, Int.negSucc 57325, Int.ofNat 55273, Int.negSucc 42080, Int.ofNat 34901, Int.negSucc 16778, Int.ofNat 4322,
    Int.ofNat 16139, Int.negSucc 31325, Int.ofNat 48353, Int.negSucc 60410, Int.ofNat 66099, Int.negSucc 67460, Int.ofNat 55936, Int.negSucc 42090,
    Int.ofNat 15626, Int.ofNat 8686, Int.negSucc 36096, Int.ofNat 55093, Int.negSucc 63924, Int.ofNat 60274, Int.negSucc 42231, Int.ofNat 15303,
    Int.ofNat 12925, Int.negSucc 37861, Int.ofNat 45777, Int.negSucc 39317, Int.ofNat 19110, Int.ofNat 12029, Int.negSucc 28921, Int.ofNat 40349,
    Int.negSucc 25803, Int.negSucc 703, Int.ofNat 21084, Int.negSucc 37817, Int.ofNat 26080, Int.negSucc 3254, Int.negSucc 14011, Int.ofNat 23462,
    Int.negSucc 12277, Int.negSucc 7471, Int.ofNat 12858, Int.negSucc 6067, Int.negSucc 5322, Int.ofNat 10537, Int.negSucc 6100, Int.negSucc 2065,
    Int.ofNat 6373, Int.negSucc 4910, Int.ofNat 1050, Int.ofNat 1521, Int.negSucc 1832, Int.ofNat 957, Int.negSucc 118, Int.negSucc 231,
    Int.ofNat 225, Int.negSucc 111, Int.ofNat 26, Int.ofNat 7, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9842, Int.negSucc 18519, Int.ofNat 18021, Int.negSucc 15337, Int.ofNat 13323, Int.negSucc 9460, Int.ofNat 6063, Int.negSucc 1239,
    Int.negSucc 3637, Int.ofNat 9278, Int.negSucc 15631, Int.ofNat 21507, Int.negSucc 28626, Int.ofNat 33301, Int.negSucc 39455, Int.ofNat 40735,
    Int.negSucc 43349, Int.ofNat 38971, Int.negSucc 35477, Int.ofNat 24565, Int.negSucc 14203, Int.negSucc 834, Int.ofNat 14965, Int.negSucc 27627,
    Int.ofNat 38211, Int.negSucc 40345, Int.ofNat 39510, Int.negSucc 27698, Int.ofNat 14362, Int.ofNat 3966, Int.negSucc 19258, Int.ofNat 28370,
    Int.negSucc 30049, Int.ofNat 20722, Int.negSucc 5943, Int.negSucc 10568, Int.ofNat 23074, Int.negSucc 25016, Int.ofNat 16243, Int.negSucc 1829,
    Int.negSucc 15989, Int.ofNat 22469, Int.negSucc 19540, Int.ofNat 8280, Int.ofNat 8905, Int.negSucc 13524, Int.ofNat 11090, Int.negSucc 1479,
    Int.negSucc 9470, Int.ofNat 8222, Int.negSucc 156, Int.negSucc 7742, Int.ofNat 8930, Int.negSucc 3208, Int.negSucc 3734, Int.ofNat 6399,
    Int.negSucc 4212, Int.ofNat 470, Int.ofNat 1750, Int.negSucc 1839, Int.ofNat 899, Int.negSucc 67, Int.negSucc 262, Int.ofNat 239,
    Int.negSucc 115, Int.ofNat 25, Int.ofNat 10, Int.negSucc 14, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 13689, Int.negSucc 27774, Int.ofNat 27845, Int.negSucc 28696, Int.ofNat 29042, Int.negSucc 30140, Int.ofNat 30390, Int.negSucc 31340,
    Int.ofNat 30957, Int.negSucc 31164, Int.ofNat 29456, Int.negSucc 28137, Int.ofNat 24390, Int.negSucc 20778, Int.ofNat 14605, Int.negSucc 8386,
    Int.ofNat 275, Int.ofNat 7793, Int.negSucc 15986, Int.ofNat 23620, Int.negSucc 28718, Int.ofNat 32451, Int.negSucc 31216, Int.ofNat 28145,
    Int.negSucc 19807, Int.ofNat 10422, Int.ofNat 989, Int.negSucc 11103, Int.ofNat 17668, Int.negSucc 20514, Int.ofNat 16470, Int.negSucc 9140,
    Int.negSucc 1722, Int.ofNat 11369, Int.negSucc 16677, Int.ofNat 16250, Int.negSucc 8797, Int.negSucc 2318, Int.ofNat 12743, Int.negSucc 18963,
    Int.ofNat 17329, Int.negSucc 9061, Int.negSucc 433, Int.ofNat 8613, Int.negSucc 8840, Int.ofNat 3837, Int.ofNat 1948, Int.negSucc 5350,
    Int.ofNat 1738, Int.ofNat 4311, Int.negSucc 8230, Int.ofNat 6281, Int.negSucc 275, Int.negSucc 4970, Int.ofNat 5990, Int.negSucc 3274,
    Int.negSucc 156, Int.ofNat 1921, Int.negSucc 1770, Int.ofNat 795, Int.negSucc 3, Int.negSucc 288, Int.ofNat 246, Int.negSucc 115,
    Int.ofNat 23, Int.ofNat 13, Int.negSucc 16, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6328, Int.ofNat 10246, Int.negSucc 11485, Int.ofNat 7852, Int.negSucc 7930, Int.ofNat 3038, Int.negSucc 1962, Int.negSucc 4098,
    Int.ofNat 6233, Int.negSucc 13065, Int.ofNat 15926, Int.negSucc 22632, Int.ofNat 25505, Int.negSucc 30603, Int.ofNat 32340, Int.negSucc 33966,
    Int.ofNat 33219, Int.negSucc 29838, Int.ofNat 25679, Int.negSucc 17273, Int.ofNat 10136, Int.ofNat 666, Int.negSucc 8281, Int.ofNat 16305,
    Int.negSucc 20326, Int.ofNat 20380, Int.negSucc 17548, Int.ofNat 8946, Int.negSucc 246, Int.negSucc 10261, Int.ofNat 18277, Int.negSucc 20342,
    Int.ofNat 19828, Int.negSucc 10261, Int.ofNat 591, Int.ofNat 9882, Int.negSucc 18637, Int.ofNat 16330, Int.negSucc 13869, Int.ofNat 2767,
    Int.ofNat 6080, Int.negSucc 7513, Int.ofNat 7910, Int.ofNat 792, Int.negSucc 7907, Int.ofNat 6313, Int.negSucc 4462, Int.negSucc 4163,
    Int.ofNat 11343, Int.negSucc 6889, Int.ofNat 3079, Int.ofNat 2257, Int.negSucc 5576, Int.ofNat 5162, Int.negSucc 2196, Int.negSucc 753,
    Int.ofNat 2003, Int.negSucc 1627, Int.ofNat 653, Int.ofNat 67, Int.negSucc 308, Int.ofNat 245, Int.negSucc 110, Int.ofNat 19,
    Int.ofNat 15, Int.negSucc 18, Int.ofNat 11, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 11095, Int.ofNat 24763, Int.negSucc 23349, Int.ofNat 27143, Int.negSucc 26638, Int.ofNat 31491, Int.negSucc 31435, Int.ofNat 36866,
    Int.negSucc 36535, Int.ofNat 41627, Int.negSucc 40030, Int.ofNat 43407, Int.negSucc 39438, Int.ofNat 39482, Int.negSucc 32347, Int.ofNat 27809,
    Int.negSucc 17740, Int.ofNat 8723, Int.ofNat 2300, Int.negSucc 13400, Int.ofNat 21584, Int.negSucc 30109, Int.ofNat 31229, Int.negSucc 32240,
    Int.ofNat 24581, Int.negSucc 16652, Int.ofNat 3822, Int.ofNat 7876, Int.negSucc 17523, Int.ofNat 23096, Int.negSucc 22355, Int.ofNat 15666,
    Int.negSucc 5989, Int.negSucc 6632, Int.ofNat 14842, Int.negSucc 18106, Int.ofNat 16425, Int.negSucc 4570, Int.negSucc 2590, Int.ofNat 13841,
    Int.negSucc 15275, Int.ofNat 8923, Int.negSucc 4080, Int.negSucc 7838, Int.ofNat 8636, Int.negSucc 4072, Int.negSucc 170, Int.ofNat 7815,
    Int.negSucc 7220, Int.negSucc 58, Int.ofNat 4030, Int.negSucc 5481, Int.ofNat 4009, Int.negSucc 1097, Int.negSucc 1244, Int.ofNat 1979,
    Int.negSucc 1418, Int.ofNat 486, Int.ofNat 138, Int.negSucc 318, Int.ofNat 236, Int.negSucc 101, Int.ofNat 13, Int.ofNat 18,
    Int.negSucc 19, Int.ofNat 12, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 13027, Int.negSucc 25888, Int.ofNat 25846, Int.negSucc 25463, Int.ofNat 25066, Int.negSucc 24323, Int.ofNat 23278, Int.negSucc 21932,
    Int.ofNat 19850, Int.negSucc 17644, Int.ofNat 14161, Int.negSucc 10979, Int.ofNat 5983, Int.negSucc 2063, Int.negSucc 3996, Int.ofNat 7876,
    Int.negSucc 13746, Int.ofNat 16300, Int.negSucc 20025, Int.ofNat 19944, Int.negSucc 19624, Int.ofNat 16549, Int.negSucc 11731, Int.ofNat 7192,
    Int.negSucc 92, Int.negSucc 2691, Int.ofNat 7632, Int.negSucc 5944, Int.ofNat 5104, Int.ofNat 145, Int.negSucc 5626, Int.ofNat 9344,
    Int.negSucc 13243, Int.ofNat 10782, Int.negSucc 7931, Int.ofNat 1179, Int.ofNat 5355, Int.negSucc 9268, Int.ofNat 10981, Int.negSucc 9234,
    Int.ofNat 4941, Int.negSucc 2541, Int.ofNat 1456, Int.negSucc 1005, Int.ofNat 5674, Int.negSucc 3243, Int.ofNat 2639, Int.ofNat 119,
    Int.negSucc 6673, Int.ofNat 4856, Int.negSucc 4754, Int.ofNat 2686, Int.negSucc 103, Int.negSucc 1574, Int.ofNat 1843, Int.negSucc 1160,
    Int.ofNat 310, Int.ofNat 201, Int.negSucc 317, Int.ofNat 219, Int.negSucc 88, Int.ofNat 7, Int.ofNat 20, Int.negSucc 20,
    Int.ofNat 12, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc7_p9 : List (List Int) := [
  [
    Int.negSucc 712, Int.negSucc 1290, Int.negSucc 182, Int.negSucc 3867, Int.ofNat 3476, Int.negSucc 8840, Int.ofNat 9286, Int.negSucc 15704,
    Int.ofNat 16571, Int.negSucc 23370, Int.ofNat 23995, Int.negSucc 29953, Int.ofNat 29416, Int.negSucc 32816, Int.ofNat 30142, Int.negSucc 29241,
    Int.ofNat 23901, Int.negSucc 17907, Int.ofNat 10536, Int.negSucc 861, Int.negSucc 6234, Int.ofNat 15356, Int.negSucc 18674, Int.ofNat 21530,
    Int.negSucc 18355, Int.ofNat 11644, Int.negSucc 2830, Int.negSucc 9878, Int.ofNat 18819, Int.negSucc 27028, Int.ofNat 29151, Int.negSucc 23696,
    Int.ofNat 17063, Int.negSucc 1783, Int.negSucc 7336, Int.ofNat 15566, Int.negSucc 18629, Int.ofNat 9765, Int.negSucc 6243, Int.negSucc 5124,
    Int.ofNat 7038, Int.negSucc 1223, Int.negSucc 2773, Int.ofNat 13309, Int.negSucc 15848, Int.ofNat 6723, Int.negSucc 1448, Int.negSucc 8581,
    Int.ofNat 13644, Int.negSucc 3584, Int.ofNat 1374, Int.ofNat 682, Int.negSucc 1714, Int.ofNat 1609, Int.negSucc 876, Int.ofNat 142,
    Int.ofNat 249, Int.negSucc 305, Int.ofNat 194, Int.negSucc 71, Int.ofNat 0, Int.ofNat 22, Int.negSucc 21, Int.ofNat 12,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10236, Int.ofNat 23561, Int.negSucc 21646, Int.ofNat 26026, Int.negSucc 24947, Int.ofNat 30479, Int.negSucc 29667, Int.ofNat 35849,
    Int.negSucc 34467, Int.ofNat 40330, Int.negSucc 37310, Int.ofNat 41411, Int.negSucc 35678, Int.ofNat 36371, Int.negSucc 27364, Int.ofNat 23478,
    Int.negSucc 11921, Int.ofNat 3797, Int.ofNat 7663, Int.negSucc 17298, Int.ofNat 24346, Int.negSucc 30660, Int.ofNat 29208, Int.negSucc 27596,
    Int.ofNat 17061, Int.negSucc 7110, Int.negSucc 7208, Int.ofNat 19080, Int.negSucc 27943, Int.ofNat 31394, Int.negSucc 28751, Int.ofNat 18812,
    Int.negSucc 8484, Int.negSucc 6322, Int.ofNat 13423, Int.negSucc 16572, Int.ofNat 14931, Int.negSucc 1917, Int.negSucc 1542, Int.ofNat 12401,
    Int.negSucc 9443, Int.ofNat 925, Int.ofNat 3825, Int.negSucc 15891, Int.ofNat 13445, Int.negSucc 5264, Int.negSucc 218, Int.ofNat 9383,
    Int.negSucc 9635, Int.ofNat 239, Int.ofNat 1198, Int.negSucc 1669, Int.ofNat 1306, Int.negSucc 594, Int.negSucc 2, Int.ofNat 278,
    Int.negSucc 280, Int.ofNat 165, Int.negSucc 54, Int.negSucc 6, Int.ofNat 24, Int.negSucc 20, Int.ofNat 12, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 11587, Int.negSucc 24968, Int.ofNat 23653, Int.negSucc 26006, Int.ofNat 24889, Int.negSucc 27662, Int.ofNat 26258, Int.negSucc 29070,
    Int.ofNat 26713, Int.negSucc 28934, Int.ofNat 24876, Int.negSucc 25725, Int.ofNat 19400, Int.negSucc 18205, Int.ofNat 9683, Int.negSucc 6328,
    Int.negSucc 3172, Int.ofNat 7778, Int.negSucc 15686, Int.ofNat 19506, Int.negSucc 22556, Int.ofNat 23170, Int.negSucc 19225, Int.ofNat 15493,
    Int.negSucc 5802, Int.negSucc 473, Int.ofNat 10599, Int.negSucc 14848, Int.ofNat 18966, Int.negSucc 17049, Int.ofNat 13165, Int.negSucc 5833,
    Int.negSucc 778, Int.ofNat 6922, Int.negSucc 8868, Int.ofNat 7100, Int.negSucc 4091, Int.negSucc 4151, Int.ofNat 4791, Int.negSucc 9502,
    Int.ofNat 4861, Int.ofNat 272, Int.negSucc 2449, Int.ofNat 9125, Int.negSucc 4485, Int.ofNat 2093, Int.ofNat 595, Int.negSucc 4458,
    Int.ofNat 1696, Int.ofNat 1432, Int.negSucc 1472, Int.ofNat 971, Int.negSucc 337, Int.negSucc 115, Int.ofNat 284, Int.negSucc 247,
    Int.ofNat 133, Int.negSucc 36, Int.negSucc 12, Int.ofNat 25, Int.negSucc 20, Int.ofNat 11, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6383, Int.ofNat 13061, Int.negSucc 12647, Int.ofNat 12840, Int.negSucc 12193, Int.ofNat 12217, Int.negSucc 11142, Int.ofNat 10868,
    Int.negSucc 9121, Int.ofNat 8418, Int.negSucc 5796, Int.ofNat 4621, Int.negSucc 1114, Int.negSucc 350, Int.ofNat 4376, Int.negSucc 5638,
    Int.ofNat 9317, Int.negSucc 9641, Int.ofNat 11746, Int.negSucc 10516, Int.ofNat 9997, Int.negSucc 7331, Int.ofNat 4156, Int.negSucc 1338,
    Int.negSucc 2950, Int.ofNat 3901, Int.negSucc 6758, Int.ofNat 4679, Int.negSucc 4458, Int.ofNat 696, Int.ofNat 1536, Int.negSucc 3626,
    Int.ofNat 4775, Int.negSucc 3155, Int.ofNat 1636, Int.ofNat 1710, Int.negSucc 3487, Int.ofNat 4932, Int.negSucc 3624, Int.ofNat 2906,
    Int.ofNat 22, Int.negSucc 506, Int.ofNat 55, Int.negSucc 745, Int.negSucc 2624, Int.ofNat 269, Int.negSucc 183, Int.negSucc 538,
    Int.ofNat 3364, Int.negSucc 1176, Int.ofNat 642, Int.negSucc 124, Int.negSucc 189, Int.ofNat 271, Int.negSucc 206, Int.ofNat 100,
    Int.negSucc 20, Int.negSucc 17, Int.ofNat 25, Int.negSucc 19, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 799, Int.negSucc 1051, Int.ofNat 1257, Int.negSucc 345, Int.ofNat 236, Int.ofNat 1043, Int.negSucc 1424, Int.ofNat 3018,
    Int.negSucc 3591, Int.ofNat 5333, Int.negSucc 5938, Int.ofNat 7500, Int.negSucc 7882, Int.ofNat 8771, Int.negSucc 8612, Int.ofNat 8295,
    Int.negSucc 7343, Int.ofNat 5537, Int.negSucc 3832, Int.ofNat 906, Int.ofNat 1015, Int.negSucc 3800, Int.ofNat 4964, Int.negSucc 5826,
    Int.ofNat 5354, Int.negSucc 3208, Int.ofNat 1184, Int.ofNat 2894, Int.negSucc 5005, Int.ofNat 7713, Int.negSucc 7981, Int.ofNat 6425,
    Int.negSucc 4422, Int.negSucc 185, Int.ofNat 2490, Int.negSucc 4959, Int.ofNat 5220, Int.negSucc 2702, Int.ofNat 1273, Int.ofNat 1645,
    Int.negSucc 2066, Int.ofNat 36, Int.ofNat 1492, Int.negSucc 3937, Int.ofNat 4905, Int.negSucc 1267, Int.negSucc 138, Int.ofNat 2684,
    Int.negSucc 4165, Int.ofNat 353, Int.ofNat 33, Int.negSucc 225, Int.ofNat 242, Int.negSucc 163, Int.ofNat 70, Int.negSucc 6,
    Int.negSucc 21, Int.ofNat 24, Int.negSucc 17, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2058, Int.negSucc 4826, Int.ofNat 4408, Int.negSucc 5444, Int.ofNat 5234, Int.negSucc 6571, Int.ofNat 6431, Int.negSucc 7959,
    Int.ofNat 7690, Int.negSucc 9179, Int.ofNat 8524, Int.negSucc 9626, Int.ofNat 8321, Int.negSucc 8622, Int.ofNat 6522, Int.negSucc 5709,
    Int.ofNat 2971, Int.negSucc 1096, Int.negSucc 1656, Int.ofNat 3944, Int.negSucc 5672, Int.ofNat 7167, Int.negSucc 6867, Int.ofNat 6377,
    Int.negSucc 3880, Int.ofNat 1252, Int.ofNat 2172, Int.negSucc 5320, Int.ofNat 7429, Int.negSucc 8392, Int.ofNat 7720, Int.negSucc 5116,
    Int.ofNat 2627, Int.ofNat 1381, Int.negSucc 3025, Int.ofNat 4071, Int.negSucc 3643, Int.ofNat 441, Int.ofNat 211, Int.negSucc 2913,
    Int.ofNat 1848, Int.ofNat 387, Int.negSucc 1742, Int.ofNat 4592, Int.negSucc 3933, Int.ofNat 1349, Int.ofNat 134, Int.negSucc 2445,
    Int.ofNat 2720, Int.ofNat 132, Int.negSucc 228, Int.ofNat 201, Int.negSucc 120, Int.ofNat 42, Int.ofNat 5, Int.negSucc 23,
    Int.ofNat 22, Int.negSucc 15, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2435, Int.ofNat 5401, Int.negSucc 5033, Int.ofNat 5755, Int.negSucc 5469, Int.ofNat 6357, Int.negSucc 6026, Int.ofNat 6986,
    Int.negSucc 6432, Int.ofNat 7299, Int.negSucc 6318, Int.ofNat 6863, Int.negSucc 5288, Int.ofNat 5289, Int.negSucc 3105, Int.ofNat 2458,
    Int.ofNat 58, Int.negSucc 1183, Int.ofNat 3390, Int.negSucc 4479, Int.ofNat 5509, Int.negSucc 5847, Int.ofNat 5056, Int.negSucc 4162,
    Int.ofNat 1738, Int.ofNat 92, Int.negSucc 2868, Int.ofNat 4415, Int.negSucc 5818, Int.ofNat 5661, Int.negSucc 4949, Int.ofNat 2861,
    Int.negSucc 1160, Int.negSucc 1137, Int.ofNat 1928, Int.negSucc 2048, Int.ofNat 1616, Int.ofNat 655, Int.negSucc 617, Int.ofNat 2284,
    Int.negSucc 941, Int.negSucc 481, Int.ofNat 1258, Int.negSucc 3270, Int.ofNat 2137, Int.negSucc 1048, Int.ofNat 6, Int.ofNat 1385,
    Int.negSucc 1109, Int.negSucc 206, Int.ofNat 156, Int.negSucc 81, Int.ofNat 20, Int.ofNat 13, Int.negSucc 23, Int.ofNat 20,
    Int.negSucc 13, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1720, Int.negSucc 3742, Int.ofNat 3504, Int.negSucc 3886, Int.ofNat 3659, Int.negSucc 4106, Int.ofNat 3806, Int.negSucc 4263,
    Int.ofNat 3780, Int.negSucc 4159, Int.ofNat 3374, Int.negSucc 3568, Int.ofNat 2406, Int.negSucc 2332, Int.ofNat 828, Int.negSucc 493,
    Int.negSucc 1124, Int.ofNat 1570, Int.negSucc 2868, Int.ofNat 3137, Int.negSucc 3597, Int.ofNat 3394, Int.negSucc 2711, Int.ofNat 1973,
    Int.negSucc 389, Int.negSucc 532, Int.ofNat 2172, Int.negSucc 2618, Int.ofNat 3355, Int.negSucc 2850, Int.ofNat 2426, Int.negSucc 1217,
    Int.ofNat 396, Int.ofNat 546, Int.negSucc 801, Int.ofNat 588, Int.negSucc 370, Int.negSucc 800, Int.ofNat 480, Int.negSucc 1262,
    Int.ofNat 260, Int.ofNat 361, Int.negSucc 675, Int.ofNat 1751, Int.negSucc 822, Int.ofNat 684, Int.negSucc 102, Int.negSucc 518,
    Int.ofNat 173, Int.ofNat 111, Int.negSucc 48, Int.ofNat 3, Int.ofNat 18, Int.negSucc 22, Int.ofNat 17, Int.negSucc 11,
    Int.ofNat 6, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_ccc7_M : List (List Int) := st_HH_ccc7_p0 ++ st_HH_ccc7_p1 ++ st_HH_ccc7_p2 ++ st_HH_ccc7_p3 ++ st_HH_ccc7_p4 ++ st_HH_ccc7_p5 ++ st_HH_ccc7_p6 ++ st_HH_ccc7_p7 ++ st_HH_ccc7_p8 ++ st_HH_ccc7_p9
def st_HH_ccc7 : List (List Int) × Nat := (st_HH_ccc7_M, 20355665838533201)
private def c2_HH_7_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 341608705092001161, Int.ofNat 647052200105614834, Int.negSucc 547419347472533413, Int.ofNat 407896534623114921, Int.negSucc 258984220845483935, Int.ofNat 128670052250384193, Int.negSucc 34937906819068432, Int.negSucc 17312583824588577,
    Int.ofNat 34527158710048322, Int.negSucc 29486939976573871, Int.ofNat 15566058774772029, Int.negSucc 2526074998439917, Int.negSucc 5055491765804660, Int.ofNat 6981573913403785, Int.negSucc 5394989254647097, Int.ofNat 2765318034716039,
    Int.negSucc 696343032797700, Int.negSucc 313574090303309, Int.ofNat 500713288738927, Int.negSucc 322232799991119, Int.ofNat 115747171958492, Int.negSucc 8472190047187, Int.negSucc 13682529966252, Int.ofNat 4177428139765,
    Int.ofNat 3232471191630, Int.negSucc 2538465892860, Int.negSucc 366407255238, Int.ofNat 1197856640422, Int.negSucc 330160574259, Int.negSucc 415528229934, Int.ofNat 325221810941, Int.ofNat 61409234647,
    Int.negSucc 199145052831, Int.ofNat 60300108803, Int.ofNat 78015742986, Int.negSucc 67108573713, Int.negSucc 784481280, Int.ofNat 39396604884, Int.negSucc 7193217724, Int.negSucc 10001751295,
    Int.ofNat 9563599135, Int.ofNat 9098938605, Int.negSucc 11271284137, Int.negSucc 7679596146, Int.ofNat 7421835861, Int.negSucc 8866569414, Int.negSucc 11963190418, Int.ofNat 8085857745,
    Int.ofNat 416146208, Int.negSucc 6954629465, Int.ofNat 10853154195, Int.ofNat 8637012655, Int.negSucc 6097041250, Int.ofNat 3997519563, Int.ofNat 7368087406, Int.negSucc 9902431027,
    Int.negSucc 9416485104, Int.ofNat 3694255385, Int.negSucc 754433228, Int.negSucc 9389437486, Int.ofNat 901408977, Int.ofNat 13986144007, Int.ofNat 9005121637, Int.negSucc 5210260384,
    Int.negSucc 9681896350, Int.negSucc 2847804497, Int.ofNat 2263560621, Int.ofNat 152256411, Int.negSucc 4591436506, Int.negSucc 5313846146, Int.negSucc 1553288477, Int.ofNat 2549593367,
    Int.ofNat 4807234698, Int.ofNat 4670671955, Int.ofNat 3333355669, Int.ofNat 1959333329, Int.ofNat 949717851, Int.ofNat 409593680, Int.ofNat 150090658, Int.ofNat 50528670
],
  [
    Int.ofNat 574633613323159395, Int.negSucc 1085799584091624860, Int.ofNat 911316682801856213, Int.negSucc 668088067065377889, Int.ofNat 410548109085937953, Int.negSucc 188191745141435566, Int.ofNat 32129961789525255, Int.ofNat 50223981525048404,
    Int.negSucc 71678047614057148, Int.ofNat 55931227928934474, Int.negSucc 27095607926129429, Int.ofNat 2210628128705257, Int.ofNat 11328976047349847, Int.negSucc 14019454817084152, Int.ofNat 10343781271969723, Int.negSucc 5059834587613040,
    Int.ofNat 1101260400521038, Int.ofNat 734988065815644, Int.negSucc 1003197051252532, Int.ofNat 614311939545761, Int.negSucc 207871897576288, Int.ofNat 7584565407439, Int.ofNat 28272667454821, Int.negSucc 7266974913941,
    Int.negSucc 6887607178102, Int.ofNat 4828797662296, Int.ofNat 965907837148, Int.negSucc 2436869029072, Int.ofNat 576805864313, Int.ofNat 851397997927, Int.negSucc 654779854867, Int.negSucc 128086205633,
    Int.ofNat 365445216770, Int.negSucc 89625189523, Int.negSucc 152890989630, Int.ofNat 119700705263, Int.ofNat 51096193442, Int.negSucc 84845118808, Int.ofNat 28920110302, Int.ofNat 55981710647,
    Int.negSucc 41388988222, Int.negSucc 763567883, Int.ofNat 24200780426, Int.negSucc 27025782509, Int.negSucc 7619734907, Int.ofNat 32438488, Int.negSucc 18217671477, Int.ofNat 2946403348,
    Int.ofNat 1983042474, Int.negSucc 5278147023, Int.ofNat 17844433229, Int.ofNat 12101563942, Int.negSucc 5805623132, Int.ofNat 7792132843, Int.ofNat 9534027830, Int.negSucc 16063614194,
    Int.negSucc 17487250599, Int.ofNat 4154966154, Int.negSucc 1017619234, Int.negSucc 16595584044, Int.ofNat 407689107, Int.ofNat 27560191183, Int.ofNat 18951922237, Int.negSucc 10859610297,
    Int.negSucc 19587108820, Int.negSucc 5684671757, Int.ofNat 5069419394, Int.negSucc 195155706, Int.negSucc 9207272267, Int.negSucc 10279873081, Int.negSucc 3422577984, Int.ofNat 5368140966,
    Int.ofNat 9571572142, Int.ofNat 9294376391, Int.ofNat 6708151709, Int.ofNat 3855733503, Int.ofNat 1916750468, Int.ofNat 800852708, Int.ofNat 303259268, Int.ofNat 98288420
],
  [
    Int.negSucc 293248573657851882, Int.ofNat 546607187099366693, Int.negSucc 437971512436319944, Int.ofNat 289657269017584684, Int.negSucc 138407039542631344, Int.ofNat 16354319971637106, Int.ofNat 58256973942348716, Int.negSucc 84131760487091200,
    Int.ofNat 73524718059064486, Int.negSucc 44853093370213517, Int.ofNat 14995824593871424, Int.ofNat 5683510823857613, Int.negSucc 14400605507881506, Int.ofNat 13863809782724849, Int.negSucc 8907710493842930, Int.ofNat 3671813790325667,
    Int.negSucc 283471718289396, Int.negSucc 1015561565701935, Int.ofNat 988980197857624, Int.negSucc 520224413618377, Int.ofNat 139445545508760, Int.ofNat 17872216758563, Int.negSucc 29865165251444, Int.ofNat 3826571428157,
    Int.ofNat 8032581267332, Int.negSucc 4160740308750, Int.negSucc 1579121373910, Int.ofNat 2364205973155, Int.negSucc 310203155849, Int.negSucc 961192191205, Int.ofNat 553348844007, Int.ofNat 222469561902,
    Int.negSucc 395816971790, Int.ofNat 72388278078, Int.ofNat 175839402285, Int.negSucc 118057867008, Int.negSucc 18849573820, Int.ofNat 77940920758, Int.negSucc 4374583573, Int.negSucc 24468421327,
    Int.ofNat 15334899851, Int.ofNat 22413713890, Int.negSucc 22994172077, Int.negSucc 17708663702, Int.ofNat 16127544189, Int.negSucc 17342601509, Int.negSucc 24536748762, Int.ofNat 16504540057,
    Int.ofNat 1116289784, Int.negSucc 13687855552, Int.ofNat 21777831145, Int.ofNat 17011285667, Int.negSucc 12181387808, Int.ofNat 8065775818, Int.ofNat 14367441610, Int.negSucc 20177105907,
    Int.negSucc 18596473997, Int.ofNat 7662460927, Int.negSucc 1773240848, Int.negSucc 18786689680, Int.ofNat 2495491078, Int.ofNat 28314600161, Int.ofNat 17390133692, Int.negSucc 11050743405,
    Int.negSucc 19275902618, Int.negSucc 5304499110, Int.ofNat 4602559277, Int.ofNat 82969702, Int.negSucc 9318714625, Int.negSucc 10548082255, Int.negSucc 2884160539, Int.ofNat 5286049464,
    Int.ofNat 9664612641, Int.ofNat 9303274283, Int.ofNat 6593000413, Int.ofNat 3854459634, Int.ofNat 1859826726, Int.ofNat 798048037, Int.ofNat 291373643, Int.ofNat 97557579
],
  [
    Int.negSucc 48942516365088541, Int.ofNat 107274533658389576, Int.negSucc 130975376829563682, Int.ofNat 157612206056955868, Int.negSucc 173990504846859254, Int.ofNat 170792447478683750, Int.negSucc 146245866020324478, Int.ofNat 106273893270126351,
    Int.negSucc 61418948084195858, Int.ofNat 22300810190935895, Int.ofNat 4201666287764544, Int.negSucc 16542240901601172, Int.ofNat 17663672763338842, Int.negSucc 12652525615915605, Int.ofNat 6277514115290061, Int.negSucc 1476164553395922,
    Int.negSucc 886836826040141, Int.ofNat 1347951789054554, Int.negSucc 908194479618375, Int.ofNat 355933702811027, Int.negSucc 35108604611521, Int.negSucc 51419275839813, Int.ofNat 28857457501433, Int.ofNat 2204494265969,
    Int.negSucc 9453660029287, Int.ofNat 2759201868378, Int.ofNat 2565093117726, Int.negSucc 2264370808264, Int.negSucc 129604788821, Int.ofNat 1070866694767, Int.negSucc 439318901680, Int.negSucc 319592054607,
    Int.ofNat 348901962539, Int.ofNat 10555511284, Int.negSucc 189502977567, Int.ofNat 86853798320, Int.ofNat 84710037016, Int.negSucc 82819181940, Int.ofNat 10823310367, Int.ofNat 61962743493,
    Int.negSucc 34080529658, Int.negSucc 7783970800, Int.ofNat 21786500116, Int.negSucc 21946889034, Int.negSucc 8878648588, Int.negSucc 3069051694, Int.negSucc 15399881275, Int.ofNat 4251006773,
    Int.negSucc 187979619, Int.negSucc 4234558073, Int.ofNat 19614858949, Int.ofNat 10366702472, Int.negSucc 6334404930, Int.ofNat 9224160081, Int.ofNat 8333712047, Int.negSucc 17489402103,
    Int.negSucc 16232341445, Int.ofNat 4766449320, Int.negSucc 2121304358, Int.negSucc 16370715171, Int.ofNat 2070080474, Int.ofNat 27950402443, Int.ofNat 17667257132, Int.negSucc 11975389389,
    Int.negSucc 19405643702, Int.negSucc 4973698786, Int.ofNat 5238866305, Int.negSucc 596953208, Int.negSucc 9540447653, Int.negSucc 10079719896, Int.negSucc 2966388754, Int.ofNat 5711508088,
    Int.ofNat 9688813264, Int.ofNat 9206215379, Int.ofNat 6560964744, Int.ofNat 3730613580, Int.ofNat 1835711619, Int.ofNat 760883472, Int.ofNat 285125001, Int.ofNat 91791486
],
  [
    Int.ofNat 324450408675670784, Int.negSucc 630302672168810325, Int.ofNat 576520932951341532, Int.negSucc 493541683829913637, Int.ofNat 390986078550406852, Int.negSucc 281101358890258376, Int.ofNat 176872752203372132, Int.negSucc 89528041394850540,
    Int.ofNat 26188910379217679, Int.ofNat 11438831481412677, Int.negSucc 26785009637630263, Int.ofNat 26659252199668066, Int.negSucc 18757038882069709, Int.ofNat 9415977537082722, Int.negSucc 2376197033043300, Int.negSucc 1247400576542601,
    Int.ofNat 2117693634132677, Int.negSucc 1558700506480016, Int.ofNat 701047893285103, Int.negSucc 122750974374245, Int.negSucc 87883511667326, Int.ofNat 80997655038751, Int.negSucc 21338617339296, Int.negSucc 10659972691061,
    Int.ofNat 10358280729881, Int.negSucc 552612116959, Int.negSucc 3700204516975, Int.ofNat 1839490218713, Int.ofNat 753905777563, Int.negSucc 1193602420857, Int.ofNat 191948782673, Int.ofNat 485063076719,
    Int.negSucc 342695311942, Int.negSucc 75730707164, Int.ofNat 215826302077, Int.negSucc 59434872001, Int.negSucc 65871559984, Int.ofNat 68318445611, Int.ofNat 26267436352, Int.negSucc 34549604859,
    Int.ofNat 2223823239, Int.ofNat 33949703324, Int.negSucc 22884035827, Int.negSucc 24730321796, Int.ofNat 19110944496, Int.negSucc 15724427407, Int.negSucc 25982204715, Int.ofNat 17040375891,
    Int.ofNat 1951173232, Int.negSucc 12693222142, Int.ofNat 21789489094, Int.ofNat 16045043718, Int.negSucc 11912522921, Int.ofNat 8241697585, Int.ofNat 13065958680, Int.negSucc 21137283991,
    Int.negSucc 17764544356, Int.ofNat 8336370419, Int.negSucc 2583311045, Int.negSucc 18655045481, Int.ofNat 4572862383, Int.ofNat 29191329052, Int.ofNat 15464016363, Int.negSucc 12870799863,
    Int.negSucc 18929977006, Int.negSucc 4131525899, Int.ofNat 4779997989, Int.negSucc 605360104, Int.negSucc 9699688044, Int.negSucc 10273876169, Int.negSucc 2211792002, Int.ofNat 5832394755,
    Int.ofNat 9797316713, Int.ofNat 9177969455, Int.ofNat 6370576273, Int.ofNat 3664457075, Int.ofNat 1744348048, Int.ofNat 737097799, Int.ofNat 266214854, Int.ofNat 87666281
],
  [
    Int.negSucc 446343152945788593, Int.ofNat 856104282727793205, Int.negSucc 753227678971417148, Int.ofNat 602909649558032675, Int.negSucc 431243096054464434, Int.ofNat 265232655524158426, Int.negSucc 126723397771360497, Int.ofNat 28275120856669258,
    Int.ofNat 28027884373517845, Int.negSucc 48838711476281289, Int.ofNat 45824100659886512, Int.negSucc 31421267120234228, Int.ofNat 15483694242397413, Int.negSucc 3656086297270826, Int.negSucc 2465725662872943, Int.ofNat 3985766577020312,
    Int.negSucc 3032268863761347, Int.ofNat 1471917552691791, Int.negSucc 331611536821310, Int.negSucc 157249487735653, Int.ofNat 202422312052731, Int.negSucc 92608685745426, Int.ofNat 4374518751216, Int.ofNat 20250266875817,
    Int.negSucc 9627433738698, Int.negSucc 2699123121022, Int.ofNat 4759767273295, Int.negSucc 1114427066430, Int.negSucc 1497106157655, Int.ofNat 1185028193379, Int.ofNat 109161492624, Int.negSucc 617565528928,
    Int.ofNat 228790496828, Int.ofNat 210668381070, Int.negSucc 222605296479, Int.ofNat 3657566709, Int.ofNat 140049262835, Int.negSucc 64739368186, Int.negSucc 25733878018, Int.ofNat 66658651496,
    Int.negSucc 15894375238, Int.negSucc 19656673302, Int.ofNat 14016221911, Int.negSucc 11468379679, Int.negSucc 9980568290, Int.negSucc 9987408272, Int.negSucc 10074770247, Int.ofNat 7334121855,
    Int.negSucc 4473678064, Int.negSucc 2396594412, Int.ofNat 23061078008, Int.ofNat 7011207405, Int.negSucc 7397535499, Int.ofNat 11958212690, Int.ofNat 5925527712, Int.negSucc 20225308059,
    Int.negSucc 13637842963, Int.ofNat 5919351069, Int.negSucc 4366948101, Int.negSucc 15753823153, Int.ofNat 5457277635, Int.ofNat 28477773933, Int.ofNat 14913338521, Int.negSucc 14061932431,
    Int.negSucc 18850010703, Int.negSucc 3564535150, Int.ofNat 5461190020, Int.negSucc 1430370536, Int.negSucc 10149299436, Int.negSucc 9620772388, Int.negSucc 2037131425, Int.ofNat 6367359243,
    Int.ofNat 9885515971, Int.ofNat 9011117477, Int.ofNat 6262865027, Int.ofNat 3486194175, Int.ofNat 1680450079, Int.ofNat 685576058, Int.ofNat 251497360, Int.ofNat 79890374
],
  [
    Int.ofNat 400500983852456296, Int.negSucc 759520312917253842, Int.ofNat 644330818092258440, Int.negSucc 480404815898019698, Int.ofNat 301053422411942102, Int.negSucc 138585924804229157, Int.ofNat 16179408034622903, Int.ofNat 56535897789578938,
    Int.negSucc 83230718999610229, Int.ofNat 76784524000592993, Int.negSucc 53390851180647378, Int.ofNat 27178412396641765, Int.negSucc 7005288615292914, Int.negSucc 4084615157296126, Int.ofNat 7357112952610479, Int.negSucc 6037170853879003,
    Int.ofNat 3262063550867423, Int.negSucc 979489403111518, Int.negSucc 179265807636814, Int.ofNat 434506367666485, Int.negSucc 275459893322561, Int.ofNat 75108394619364, Int.ofNat 21425268344467, Int.negSucc 28224050550124,
    Int.ofNat 6058127011844, Int.ofNat 6671622885697, Int.negSucc 5253167775059, Int.negSucc 205968697272, Int.ofNat 2289173347831, Int.negSucc 1033566163710, Int.negSucc 549183806334, Int.ofNat 754450800761,
    Int.negSucc 119864405345, Int.negSucc 307140847185, Int.ofNat 213835168617, Int.ofNat 61785181600, Int.negSucc 121964165151, Int.ofNat 30825608719, Int.ofNat 75450518599, Int.negSucc 39581251904,
    Int.negSucc 23772181786, Int.ofNat 48362405965, Int.negSucc 18135431757, Int.negSucc 35627338132, Int.ofNat 21028853098, Int.negSucc 11824841038, Int.negSucc 26911150729, Int.ofNat 16455275424,
    Int.ofNat 3162182267, Int.negSucc 9944992251, Int.ofNat 21196502204, Int.ofNat 13834701194, Int.negSucc 10728777097, Int.ofNat 8429792601, Int.ofNat 10266030622, Int.negSucc 22217227729,
    Int.negSucc 15978883588, Int.ofNat 8958364619, Int.negSucc 3975827527, Int.negSucc 17908990470, Int.ofNat 8001143657, Int.ofNat 30129692435, Int.ofNat 12065924895, Int.negSucc 15637623098,
    Int.negSucc 18091825543, Int.negSucc 2202272159, Int.ofNat 4911969502, Int.negSucc 1818241206, Int.negSucc 10240070956, Int.negSucc 9701857066, Int.negSucc 1080369294, Int.ofNat 6691518396,
    Int.ofNat 9960326139, Int.ofNat 8934490274, Int.ofNat 5997188463, Int.ofNat 3357234156, Int.ofNat 1562954503, Int.ofNat 643468643, Int.ofNat 228273153, Int.ofNat 73067687
],
  [
    Int.negSucc 240747149813247528, Int.ofNat 446458383868297791, Int.negSucc 350522590884535611, Int.ofNat 218104968928004233, Int.negSucc 80804374535740489, Int.negSucc 32490640063634522, Int.ofNat 103640382978505400, Int.negSucc 128769641279205727,
    Int.ofNat 116608145520507779, Int.negSucc 83066188453437757, Int.ofNat 44672641822556593, Int.negSucc 13455217109251123, Int.negSucc 5249761823188684, Int.ofNat 12055208808972818, Int.negSucc 10991926961306408, Int.ofNat 6713435613306379,
    Int.negSucc 2592365401867449, Int.ofNat 111137260983909, Int.ofNat 736552288197066, Int.negSucc 637518577371336, Int.ofNat 277137563539519, Int.negSucc 25481093970652, Int.negSucc 50748062646248, Int.ofNat 30702266504966,
    Int.ofNat 1025726398646, Int.negSucc 10788568502094, Int.ofNat 4704870652055, Int.ofNat 1959509410164, Int.negSucc 2910779485988, Int.ofNat 561425402507, Int.ofNat 1027152210368, Int.negSucc 774574161882,
    Int.negSucc 122734344006, Int.ofNat 458148637591, Int.negSucc 169013017606, Int.negSucc 143276118295, Int.ofNat 182522291619, Int.negSucc 7820309056, Int.negSucc 74055274623, Int.ofNat 54890275680,
    Int.ofNat 16860237434, Int.negSucc 30188896948, Int.negSucc 3950835353, Int.ofNat 3571958358, Int.negSucc 7977082227, Int.negSucc 21352702078, Int.negSucc 3336108239, Int.ofNat 12874918060,
    Int.negSucc 10345619157, Int.negSucc 320757695, Int.ofNat 27735846126, Int.ofNat 2450737985, Int.negSucc 8928326305, Int.ofNat 15548531013, Int.ofNat 2368729376, Int.negSucc 23908416724,
    Int.negSucc 9659079035, Int.ofNat 7422005499, Int.negSucc 7711745110, Int.negSucc 14412832381, Int.ofNat 10582282506, Int.ofNat 28625930422, Int.ofNat 10399655245, Int.negSucc 16789675069,
    Int.negSucc 17562583328, Int.negSucc 1520383225, Int.ofNat 5499292371, Int.negSucc 2732507957, Int.negSucc 10902253559, Int.negSucc 8793275786, Int.negSucc 615609065, Int.ofNat 7268453315,
    Int.ofNat 10087448713, Int.ofNat 8676068336, Int.ofNat 5810030052, Int.ofNat 3135159794, Int.ofNat 1464490584, Int.ofNat 583639235, Int.ofNat 207188428, Int.ofNat 64521815
]
]

private def c2_HH_7_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 53855642902143919, Int.negSucc 85456492185353643, Int.ofNat 26000812792288028, Int.ofNat 51519448861601839, Int.negSucc 123302903222821178, Int.ofNat 169374968429038013, Int.negSucc 179954855507831187, Int.ofNat 157393726377575834,
    Int.negSucc 113452135938948407, Int.ofNat 63647035367883324, Int.negSucc 21353671069943764, Int.negSucc 6010493645176785, Int.ofNat 17708856581635022, Int.negSucc 17805549745495526, Int.ofNat 12133531104740666, Int.negSucc 5650090192378644,
    Int.ofNat 1101536366177128, Int.ofNat 935684696125477, Int.negSucc 1187388957819188, Int.ofNat 696023445423793, Int.negSucc 195209644710856, Int.negSucc 46241063876885, Int.ofNat 73493516012728, Int.negSucc 24008458627271,
    Int.negSucc 11155379495391, Int.ofNat 13676135470478, Int.negSucc 2598399408312, Int.negSucc 4139664266085, Int.ofNat 3155608840683, Int.ofNat 186990689232, Int.negSucc 1525438247170, Int.ofNat 683959581132,
    Int.ofNat 373967440366, Int.negSucc 515279634585, Int.ofNat 72985010239, Int.ofNat 241098461033, Int.negSucc 138635843672, Int.negSucc 54892020984, Int.ofNat 127710082961, Int.negSucc 21884399305,
    Int.negSucc 62549671753, Int.ofNat 55521341022, Int.negSucc 3736514445, Int.negSucc 46862758745, Int.ofNat 17198439806, Int.negSucc 4961152281, Int.negSucc 24623257445, Int.ofNat 12920661722,
    Int.ofNat 4084816184, Int.negSucc 3963210154, Int.ofNat 19343142740, Int.ofNat 9513998537, Int.negSucc 7702643959, Int.ofNat 8525332468, Int.ofNat 5139668152, Int.negSucc 22669519761,
    Int.negSucc 12698337881, Int.ofNat 8781919869, Int.negSucc 5958883595, Int.negSucc 15754437567, Int.ofNat 12617864070, Int.ofNat 30290763620, Int.ofNat 7028617500, Int.negSucc 18854113171,
    Int.negSucc 16420954645, Int.ofNat 361483312, Int.ofNat 4756036195, Int.negSucc 3605246617, Int.negSucc 10779825980, Int.negSucc 8672952737, Int.ofNat 504689917, Int.ofNat 7773916429,
    Int.ofNat 10070557001, Int.ofNat 8529333420, Int.ofNat 5474164669, Int.ofNat 2949128729, Int.ofNat 1331795681, Int.ofNat 528109049, Int.ofNat 182775109, Int.ofNat 56133796
],
  [
    Int.ofNat 84144389525758321, Int.negSucc 177169441519844034, Int.ofNat 199138904305853797, Int.negSucc 222294011179354685, Int.ofNat 232833456638296049, Int.negSucc 221091338392824642, Int.ofNat 185523782228195016, Int.negSucc 133008748242637010,
    Int.ofNat 75642124693267862, Int.negSucc 25787237417024236, Int.negSucc 8289731593389139, Int.ofNat 24463536840725375, Int.negSucc 26054986136243706, Int.ofNat 19266072618652561, Int.negSucc 10243452484575644, Int.ofNat 3066982732443481,
    Int.ofNat 796798275485487, Int.negSucc 1840908707404835, Int.ofNat 1375292866910183, Int.negSucc 574134314600764, Int.ofNat 46479530762712, Int.ofNat 117345254496914, Int.negSucc 78398418946317, Int.ofNat 6869399568908,
    Int.ofNat 21998246940774, Int.negSucc 13829573634709, Int.negSucc 1175041182213, Int.ofNat 6118841031300, Int.negSucc 2686093887701, Int.negSucc 1297125712937, Int.ofNat 1885297405896, Int.negSucc 375201269300,
    Int.negSucc 722716694238, Int.ofNat 575787003392, Int.ofNat 65921091514, Int.negSucc 316742992867, Int.ofNat 147772317842, Int.ofNat 101076994760, Int.negSucc 108595573103, Int.ofNat 7274327695,
    Int.ofNat 60292143079, Int.negSucc 27483149589, Int.negSucc 35466223286, Int.ofNat 18627311692, Int.ofNat 1025296872, Int.negSucc 35961933752, Int.ofNat 2339086452, Int.ofNat 21011991276,
    Int.negSucc 16083438522, Int.ofNat 1163046548, Int.ofNat 32347682636, Int.negSucc 2314777297, Int.negSucc 10614290912, Int.ofNat 18912673091, Int.negSucc 2088155495, Int.negSucc 27687195688,
    Int.negSucc 4528098135, Int.ofNat 8867557128, Int.negSucc 11794831184, Int.negSucc 11873234526, Int.ofNat 17176218552, Int.ofNat 27622252964, Int.ofNat 3907970316, Int.negSucc 19586194214,
    Int.negSucc 15099764859, Int.ofNat 976848560, Int.ofNat 5004114804, Int.negSucc 4501204563, Int.negSucc 11567997977, Int.negSucc 7455795911, Int.ofNat 1290648823, Int.ofNat 8303113739,
    Int.ofNat 10188946227, Int.ofNat 8162978026, Int.ofNat 5205117448, Int.ofNat 2698537785, Int.ofNat 1207513873, Int.ofNat 466726126, Int.ofNat 158295679, Int.ofNat 48026331
],
  [
    Int.negSucc 137790086043815388, Int.ofNat 274699274662161046, Int.negSucc 269867737031310441, Int.ofNat 255858266041846781, Int.negSucc 227686893187519308, Int.ofNat 184043584739012054, Int.negSucc 129012053567247292, Int.ofNat 71161756431422533,
    Int.negSucc 20487581213173468, Int.negSucc 15257394422256586, Int.ofNat 33099206294609502, Int.negSucc 35221506855834571, Int.ofNat 27302411317776767, Int.negSucc 15855793695296797, Int.ofNat 5892007914419001, Int.ofNat 208265650528690,
    Int.negSucc 2473782947360453, Int.ofNat 2285522937824384, Int.negSucc 1215567582469586, Int.ofNat 298803489510255, Int.ofNat 121395594359551, Int.negSucc 158965382440892, Int.ofNat 58001585379490, Int.ofNat 17712425278962,
    Int.negSucc 29761132260514, Int.ofNat 9843779778280, Int.ofNat 6157418137654, Int.negSucc 7366865120995, Int.ofNat 1364027429713, Int.ofNat 2491975712297, Int.negSucc 1960315886709, Int.negSucc 127810123985,
    Int.ofNat 1008800047376, Int.negSucc 457781611094, Int.negSucc 268733019271, Int.ofNat 395627229488, Int.negSucc 45378467056, Int.negSucc 182688174073, Int.ofNat 143645820416, Int.ofNat 34886904547,
    Int.negSucc 101124942162, Int.ofNat 39501165309, Int.ofNat 21693538117, Int.negSucc 50023696234, Int.ofNat 2455578680, Int.ofNat 3434435281, Int.negSucc 15191670652, Int.ofNat 5139572882,
    Int.ofNat 3225207415, Int.ofNat 6616648815, Int.ofNat 15922550678, Int.ofNat 2143430635, Int.negSucc 2067567017, Int.ofNat 8466049615, Int.negSucc 3076829445, Int.negSucc 21604658408,
    Int.negSucc 7370254397, Int.ofNat 6889155072, Int.negSucc 8413080600, Int.negSucc 11179667099, Int.ofNat 17978449411, Int.ofNat 28477929466, Int.ofNat 357421633, Int.negSucc 21680202864,
    Int.negSucc 13569091815, Int.ofNat 3237755103, Int.ofNat 4000491932, Int.negSucc 5933149460, Int.negSucc 11070255919, Int.negSucc 7002054651, Int.ofNat 2494391753, Int.ofNat 8935650985,
    Int.ofNat 10023039513, Int.ofNat 7918957510, Int.ofNat 4812782202, Int.ofNat 2466115823, Int.ofNat 1072124309, Int.ofNat 404303640, Int.ofNat 135631644, Int.ofNat 39377547
],
  [
    Int.ofNat 116572918862612671, Int.negSucc 227687420713137809, Int.ofNat 210883628079681209, Int.negSucc 182117594712519466, Int.ofNat 142132418593258765, Int.negSucc 94370786594361902, Int.ofNat 45074415257280509, Int.negSucc 1817358922855877,
    Int.negSucc 28927251630703092, Int.ofNat 44006060405599749, Int.negSucc 44502513228678500, Int.ofNat 34957569952474377, Int.negSucc 21361613289941034, Int.ofNat 8929995935869915, Int.negSucc 636791171796284, Int.negSucc 3038152670402849,
    Int.ofNat 3346286254114699, Int.negSucc 2104374846445089, Int.ofNat 752376003281534, Int.ofNat 37616602151761, Int.negSucc 245306760241753, Int.ofNat 149290635134591, Int.negSucc 14740622608789, Int.negSucc 41904378552252,
    Int.ofNat 30097879450212, Int.negSucc 1608507966672, Int.negSucc 11074311672946, Int.ofNat 6945459685052, Int.ofNat 859755923709, Int.negSucc 3601995085376, Int.ofNat 1605433423769, Int.ofNat 817089805942,
    Int.negSucc 1233229931768, Int.ofNat 283629542110, Int.ofNat 473734923270, Int.negSucc 382365764607, Int.negSucc 29343657054, Int.ofNat 229638662299, Int.negSucc 81296980867, Int.negSucc 83891249463,
    Int.ofNat 93184839740, Int.ofNat 2803766419, Int.negSucc 75560318389, Int.ofNat 23656030751, Int.ofNat 19207373524, Int.negSucc 48437730784, Int.ofNat 3223758655, Int.ofNat 29967664350,
    Int.negSucc 18193490638, Int.ofNat 1340733397, Int.ofNat 34227714883, Int.negSucc 5563563964, Int.negSucc 11646129164, Int.ofNat 20049450219, Int.negSucc 6900856758, Int.negSucc 29965642778,
    Int.ofNat 962925002, Int.ofNat 9539182405, Int.negSucc 15628278612, Int.negSucc 7599272315, Int.ofNat 24352257580, Int.ofNat 24517426602, Int.negSucc 4411269834, Int.negSucc 21605398638,
    Int.negSucc 11098473317, Int.ofNat 3548214593, Int.ofNat 3567168533, Int.negSucc 6626363342, Int.negSucc 11798078154, Int.negSucc 5473356334, Int.ofNat 3606461834, Int.ofNat 9310414459,
    Int.ofNat 10065564910, Int.ofNat 7442073654, Int.ofNat 4465192070, Int.ofNat 2206509818, Int.ofNat 933837518, Int.ofNat 347737187, Int.ofNat 111031640, Int.ofNat 32624741
],
  [
    Int.negSucc 57569069116226847, Int.ofNat 109482653615808241, Int.negSucc 92978043592841986, Int.ofNat 67219543160695181, Int.negSucc 35328463719387468, Int.ofNat 1998536250691128, Int.ofNat 27221426285294984, Int.negSucc 47358168812521286,
    Int.ofNat 55595379393091915, Int.negSucc 52230920201064811, Int.ofNat 40486098195928230, Int.negSucc 25213754106369485, Int.ofNat 11105749325272963, Int.negSucc 1211698951935911, Int.negSucc 3646171195706343, Int.ofNat 4480388477036136,
    Int.negSucc 3154480333917517, Int.ofNat 1384107622395214, Int.negSucc 158016143933435, Int.negSucc 309764509916860, Int.ofNat 274190312775699, Int.negSucc 86327545422616, Int.negSucc 37667115265466, Int.ofNat 55538271484819,
    Int.negSucc 20663571539919, Int.negSucc 9209259485531, Int.ofNat 14047142771742, Int.negSucc 4487250634436, Int.negSucc 3533247015466, Int.ofNat 4073708538285, Int.negSucc 698753698939, Int.negSucc 1556937226959,
    Int.ofNat 1226461205220, Int.ofNat 106672233843, Int.negSucc 685701677951, Int.ofNat 346199944258, Int.ofNat 191160132585, Int.negSucc 282120687516, Int.ofNat 68868722034, Int.ofNat 123253635144,
    Int.negSucc 106970925387, Int.negSucc 13214423261, Int.ofNat 48561524128, Int.negSucc 32632167198, Int.negSucc 24453815126, Int.ofNat 8118485148, Int.ofNat 4710852362, Int.negSucc 5757697827,
    Int.negSucc 1544521467, Int.ofNat 21608973305, Int.ofNat 11580307791, Int.negSucc 8576355008, Int.ofNat 5969266254, Int.ofNat 8232289600, Int.negSucc 14390377964, Int.negSucc 18313037563,
    Int.ofNat 183405029, Int.ofNat 2559988056, Int.negSucc 10929303107, Int.negSucc 3296168217, Int.ofNat 23174389651, Int.ofNat 23324533222, Int.negSucc 7531355858, Int.negSucc 22924253406,
    Int.negSucc 9349993037, Int.ofNat 5806603777, Int.ofNat 2336937047, Int.negSucc 8584403979, Int.negSucc 10778176662, Int.negSucc 4536141925, Int.ofNat 4762073032, Int.ofNat 9974365290,
    Int.ofNat 9707944011, Int.ofNat 7076892157, Int.ofNat 4040513780, Int.ofNat 1944248114, Int.ofNat 808148279, Int.ofNat 285602910, Int.ofNat 92309989, Int.ofNat 24887906
],
  [
    Int.ofNat 262166306814971, Int.ofNat 2988334192725868, Int.negSucc 12867153313930414, Int.ofNat 27165275998860222, Int.negSucc 42827263036992338, Int.ofNat 56187969234176889, Int.negSucc 63842879446378624, Int.ofNat 63680383681305669,
    Int.negSucc 55649159082782171, Int.ofNat 41849222679643309, Int.negSucc 25815579660018676, Int.ofNat 11264768481996216, Int.negSucc 852369893971244, Int.negSucc 4523848468358931, Int.ofNat 5638220117893988, Int.negSucc 4228758466085991,
    Int.ofNat 2094866586249615, Int.negSucc 437375297988778, Int.negSucc 338532281592866, Int.ofNat 416808617472871, Int.negSucc 197030435245228, Int.negSucc 6608401322043, Int.ofNat 77851054532904, Int.negSucc 50624525235407,
    Int.ofNat 2718685531334, Int.ofNat 19025226289940, Int.negSucc 13313044323132, Int.ofNat 21238114524, Int.ofNat 5964813281070, Int.negSucc 3655962803935, Int.negSucc 623046965168, Int.ofNat 2137867237906,
    Int.negSucc 941756078609, Int.negSucc 516838512852, Int.ofNat 786406733955, Int.negSucc 150983686985, Int.negSucc 322774588474, Int.ofNat 272062484519, Int.ofNat 49652935330, Int.negSucc 186132267505,
    Int.ofNat 76352457954, Int.ofNat 63677166268, Int.negSucc 103473733634, Int.ofNat 6229094944, Int.ofNat 41771786993, Int.negSucc 48248346680, Int.negSucc 3555643214, Int.ofNat 34577863725,
    Int.negSucc 11975898937, Int.ofNat 528711675, Int.ofNat 29340912936, Int.negSucc 5268915192, Int.negSucc 10555221633, Int.ofNat 16184669653, Int.negSucc 11239904223, Int.negSucc 28382772778,
    Int.ofNat 5309222449, Int.ofNat 8423134651, Int.negSucc 17379548843, Int.negSucc 1192036149, Int.ofNat 30276919139, Int.ofNat 18411643080, Int.negSucc 13658983931, Int.negSucc 21798083305,
    Int.negSucc 5551364662, Int.ofNat 5573004528, Int.ofNat 854528263, Int.negSucc 8813152781, Int.negSucc 11146665105, Int.negSucc 2778853901, Int.ofNat 6145556295, Int.ofNat 10087014992,
    Int.ofNat 9598013762, Int.ofNat 6507696247, Int.ofNat 3628271156, Int.ofNat 1697253568, Int.ofNat 669522575, Int.ofNat 238724195, Int.ofNat 70501763, Int.ofNat 19951100
],
  [
    Int.ofNat 31934888339498648, Int.negSucc 64912863240171668, Int.ofNat 67564222940588293, Int.negSucc 70495380055640260, Int.ofNat 71852875231960823, Int.negSucc 69794187513827866, Int.ofNat 63133728749698509, Int.negSucc 51880830091523322,
    Int.ofNat 37412721933014517, Int.negSucc 22133191502898550, Int.ofNat 8699811454727335, Int.ofNat 870056377513775, Int.negSucc 5821663287880389, Int.ofNat 6749617331934540, Int.negSucc 5153738074645638, Int.ofNat 2724437608496335,
    Int.negSucc 714293481533006, Int.negSucc 347978870765204, Int.ofNat 562113327664868, Int.negSucc 334467216150211, Int.ofNat 52412405094568, Int.ofNat 89471926674067, Int.negSucc 87336144625583, Int.ofNat 26657801427064,
    Int.ofNat 17668692407333, Int.negSucc 23548048163514, Int.ofNat 8050731687550, Int.ofNat 5270516076814, Int.negSucc 7113670871345, Int.ofNat 2022482568377, Int.ofNat 2168943928934, Int.negSucc 2338507034486,
    Int.ofNat 345419338254, Int.ofNat 1002912642170, Int.negSucc 770233124615, Int.negSucc 53269521881, Int.ofNat 457122159882, Int.negSucc 219982893055, Int.negSucc 113544588349, Int.ofNat 185483299215,
    Int.negSucc 40233957842, Int.negSucc 93763670369, Int.ofNat 52239982662, Int.ofNat 13405665283, Int.negSucc 54164296934, Int.ofNat 956374810, Int.ofNat 33380013644, Int.negSucc 14340082144,
    Int.negSucc 11421587048, Int.ofNat 37172188663, Int.ofNat 8203001986, Int.negSucc 21033108502, Int.ofNat 14209998695, Int.ofNat 7690624078, Int.negSucc 27013234071, Int.negSucc 12768645992,
    Int.ofNat 9138643043, Int.negSucc 4041202569, Int.negSucc 12609586501, Int.ofNat 7963225651, Int.ofNat 26704381844, Int.ofNat 13809565210, Int.negSucc 15568687282, Int.negSucc 21247415392,
    Int.negSucc 3971560149, Int.ofNat 7139332795, Int.negSucc 400533101, Int.negSucc 11058554211, Int.negSucc 9532368140, Int.negSucc 1244646586, Int.ofNat 7076374912, Int.ofNat 10644792720,
    Int.ofNat 9036847007, Int.ofNat 6012391083, Int.ofNat 3204390343, Int.ofNat 1427124356, Int.ofNat 563719690, Int.ofNat 183440414, Int.ofNat 56805399, Int.ofNat 13908447
],
  [
    Int.negSucc 36331705029929564, Int.ofNat 72102713841846409, Int.negSucc 70216645126569009, Int.ofNat 66483021779810617, Int.negSucc 60311050250594151, Int.ofNat 51385774169381858, Int.negSucc 39986959460763230, Int.ofNat 27132979547864498,
    Int.negSucc 14436420771526865, Int.ofNat 3674749081349737, Int.ofNat 3774233864624195, Int.negSucc 7388460542482198, Int.ofNat 7635876961852917, Int.negSucc 5723167956775224, Int.ofNat 3086028723669153, Int.negSucc 868045829749056,
    Int.negSucc 382173339369679, Int.ofNat 703259178928013, Int.negSucc 477946097370909, Int.ofNat 128485445686072, Int.ofNat 88651618277163, Int.negSucc 125153129059902, Int.ofNat 60683476362774, Int.ofNat 7537863408213,
    Int.negSucc 32167358647355, Int.ofNat 19898008205909, Int.ofNat 538390049518, Int.negSucc 9593259972023, Int.ofNat 6229275935232, Int.ofNat 470604512501, Int.negSucc 3353707377736, Int.ofNat 1913715167320,
    Int.ofNat 510061605254, Int.negSucc 1291770836096, Int.ofNat 534100693844, Int.ofNat 394204447677, Int.negSucc 517185129924, Int.ofNat 99360610657, Int.ofNat 247425610443, Int.negSucc 211950297496,
    Int.negSucc 20159293052, Int.ofNat 125426286753, Int.negSucc 85291164101, Int.negSucc 36392875825, Int.ofNat 52380708425, Int.negSucc 23992114204, Int.negSucc 15605942093, Int.ofNat 26712012316,
    Int.ofNat 5486463257, Int.ofNat 1091426481, Int.ofNat 13865199143, Int.negSucc 432723741, Int.negSucc 5559434711, Int.ofNat 4904360032, Int.negSucc 14204054788, Int.negSucc 20456842952,
    Int.ofNat 6578672658, Int.ofNat 4524523545, Int.negSucc 14584017626, Int.ofNat 7236487624, Int.ofNat 32129247682, Int.ofNat 8888465621, Int.negSucc 21885707761, Int.negSucc 19169392141,
    Int.ofNat 855425525, Int.ofNat 6246985062, Int.negSucc 3159549962, Int.negSucc 10532910697, Int.negSucc 9162764790, Int.ofNat 547589927, Int.ofNat 8584568933, Int.ofNat 10414285746,
    Int.ofNat 8707473967, Int.ofNat 5392419769, Int.ofNat 2754876849, Int.ofNat 1212843421, Int.ofNat 438193116, Int.ofNat 148783261, Int.ofNat 39746652, Int.ofNat 10776728
]
]

private def c2_HH_7_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 23955130217392341, Int.negSucc 46851202555967353, Int.ofNat 43669818956394705, Int.negSucc 38399126568777118, Int.ofNat 31226547764737878, Int.negSucc 22624682775455903, Int.ofNat 13415964188363336, Int.negSucc 4699778756526445,
    Int.negSucc 2376564604755055, Int.ofNat 6941575202137644, Int.negSucc 8686915223510612, Int.ofNat 7978477938515747, Int.negSucc 5719995662139423, Int.ofNat 3017048817359415, Int.negSucc 790502564154945, Int.negSucc 488171914384407,
    Int.ofNat 837713063363358, Int.negSucc 602676618767131, Int.ofNat 200375575560903, Int.ofNat 82248137581601, Int.negSucc 160620065388821, Int.ofNat 100196586936107, Int.negSucc 10783464124598, Int.negSucc 36745912378912,
    Int.ofNat 33599997922924, Int.negSucc 8490490487771, Int.negSucc 9539893289816, Int.ofNat 10956011974687, Int.negSucc 3135369377552, Int.negSucc 3230075803365, Int.ofNat 3779501196166, Int.negSucc 884855478447,
    Int.negSucc 1351689603676, Int.ofNat 1350000826025, Int.negSucc 128361307807, Int.negSucc 623170641739, Int.ofNat 460288945288, Int.ofNat 82856929966, Int.negSucc 303683422173, Int.ofNat 125959784094,
    Int.ofNat 100473161750, Int.negSucc 151609100860, Int.ofNat 5583478895, Int.ofNat 75085643626, Int.negSucc 63942049961, Int.negSucc 22182310348, Int.ofNat 58743618695, Int.negSucc 11685769532,
    Int.negSucc 23472904512, Int.ofNat 44551911237, Int.ofNat 8057610445, Int.negSucc 30432107492, Int.ofNat 18037324541, Int.ofNat 6249878092, Int.negSucc 36488893851, Int.negSucc 6103702334,
    Int.ofNat 17032739771, Int.negSucc 11043118281, Int.negSucc 11966341991, Int.ofNat 20865105834, Int.ofNat 26559287671, Int.ofNat 155870771, Int.negSucc 21933358162, Int.negSucc 15707522663,
    Int.ofNat 1741802188, Int.ofNat 6191256011, Int.negSucc 4038740681, Int.negSucc 12544248426, Int.negSucc 7032903614, Int.ofNat 2673416820, Int.ofNat 9100645761, Int.ofNat 10704178554,
    Int.ofNat 7975010734, Int.ofNat 4784332075, Int.ofNat 2368572636, Int.ofNat 959592393, Int.ofNat 358301072, Int.ofNat 105004345, Int.ofNat 30996150, Int.ofNat 6690742
],
  [
    Int.negSucc 8515517507869768, Int.ofNat 16208257091074144, Int.negSucc 13817439685508957, Int.ofNat 10101007628108126, Int.negSucc 5483703298256703, Int.ofNat 567739482863028, Int.ofNat 3928179037331570, Int.negSucc 7300278620518599,
    Int.ofNat 9038839612003064, Int.negSucc 8991883802878636, Int.ofNat 7435201721340207, Int.negSucc 4996824293983051, Int.ofNat 2448359431131950, Int.negSucc 444175801341372, Int.negSucc 678424119770013, Int.ofNat 952886145482851,
    Int.negSucc 680949250080252, Int.ofNat 241747756067651, Int.ofNat 83618798763127, Int.negSucc 193732954207440, Int.ofNat 139393268389701, Int.negSucc 33226921003354, Int.negSucc 37248685674651, Int.ofNat 47228845243150,
    Int.negSucc 20874322524731, Int.negSucc 6179456224248, Int.ofNat 14964122233452, Int.negSucc 8295448132546, Int.negSucc 1330075181543, Int.ofNat 5150439897059, Int.negSucc 2961854821932, Int.negSucc 608887286635,
    Int.ofNat 1992037832441, Int.negSucc 998461193586, Int.negSucc 400131739998, Int.ofNat 829507075245, Int.negSucc 301611498644, Int.negSucc 265181371328, Int.ofNat 342153807584, Int.negSucc 72312082947,
    Int.negSucc 160751384262, Int.ofNat 121687063506, Int.negSucc 816984615, Int.negSucc 80736290802, Int.ofNat 28523357932, Int.ofNat 24343087841, Int.negSucc 21658700075, Int.ofNat 602652478,
    Int.ofNat 29982621790, Int.ofNat 7044786697, Int.negSucc 11910737746, Int.ofNat 6960594183, Int.ofNat 4042334207, Int.negSucc 13427920278, Int.negSucc 15192611841, Int.negSucc 5288587413,
    Int.ofNat 3430451999, Int.negSucc 2320263443, Int.negSucc 5220239601, Int.ofNat 16519716231, Int.ofNat 26792186786, Int.negSucc 3369058881, Int.negSucc 26206322316, Int.negSucc 13267164362,
    Int.ofNat 6518758785, Int.ofNat 4818463605, Int.negSucc 7906525959, Int.negSucc 11061332564, Int.negSucc 5576533464, Int.ofNat 4205367267, Int.ofNat 10483965098, Int.ofNat 10109616461,
    Int.ofNat 7395094771, Int.ofNat 4173275938, Int.ofNat 1921307482, Int.ofNat 792266200, Int.ofNat 256442799, Int.ofNat 82512393, Int.ofNat 19358174, Int.ofNat 5005143
],
  [
    Int.negSucc 1457864137961117, Int.ofNat 3281347963105660, Int.negSucc 4304061747432744, Int.ofNat 5768949948154764, Int.negSucc 7346341616247952, Int.ofNat 8644377590057085, Int.negSucc 9290968572552702, Int.ofNat 9034044904329655,
    Int.negSucc 7830397976099902, Int.ofNat 5883681273781042, Int.negSucc 3601421859647415, Int.ofNat 1472353707909255, Int.ofNat 94708206098646, Int.negSucc 903459295495064, Int.ofNat 1014579141189842, Int.negSucc 683918418470300,
    Int.ofNat 229110125623024, Int.ofNat 106020837160526, Int.negSucc 225899400557613, Int.ofNat 172308950055770, Int.negSucc 53444948601802, Int.negSucc 36110866558297, Int.ofNat 59606257127000, Int.negSucc 34676439109005,
    Int.negSucc 89625618284, Int.ofNat 17506719440634, Int.negSucc 14211406912692, Int.ofNat 2353470698691, Int.ofNat 5468077020012, Int.negSucc 5346082736930, Int.ofNat 1104662492603, Int.ofNat 2031366516833,
    Int.negSucc 2005212260801, Int.ofNat 307929733033, Int.ofNat 903102209050, Int.negSucc 755527036714, Int.negSucc 8450754400, Int.ofNat 450863506551, Int.negSucc 290038198186, Int.negSucc 90343679029,
    Int.ofNat 224276537007, Int.negSucc 112370512959, Int.negSucc 84681157977, Int.ofNat 107457970998, Int.negSucc 30257210696, Int.negSucc 49695112712, Int.ofNat 58929426149, Int.ofNat 7961801912,
    Int.negSucc 27978987473, Int.ofNat 32861352097, Int.ofNat 11308032410, Int.negSucc 29259719405, Int.ofNat 11959334920, Int.ofNat 2617586614, Int.negSucc 36218775962, Int.negSucc 580327810,
    Int.ofNat 19812006720, Int.negSucc 14561465946, Int.negSucc 7231102846, Int.ofNat 31143031801, Int.ofNat 20752407268, Int.negSucc 15149930158, Int.negSucc 24324304900, Int.negSucc 6622784329,
    Int.ofNat 6297578045, Int.ofNat 2291111800, Int.negSucc 7880687376, Int.negSucc 12060193410, Int.negSucc 3221111769, Int.ofNat 6712628100, Int.ofNat 10440362618, Int.ofNat 9987943737,
    Int.ofNat 6570003450, Int.ofNat 3501767102, Int.ofNat 1604449158, Int.ofNat 578547777, Int.ofNat 203283110, Int.ofNat 52092134, Int.ofNat 14591877, Int.ofNat 2662373
],
  [
    Int.ofNat 4428549481862245, Int.negSucc 8885104103009309, Int.ofNat 8930664172556830, Int.negSucc 8888247325974719, Int.ofNat 8614394800784767, Int.negSucc 7972879842725530, Int.ofNat 6887676684426405, Int.negSucc 5388186491753686,
    Int.ofNat 3627348996074880, Int.negSucc 1857063212078532, Int.ofNat 360281196553552, Int.ofNat 639935809881902, Int.negSucc 1057850368974053, Int.ofNat 972410077074747, Int.negSucc 588915267067793, Int.ofNat 151011757519853,
    Int.ofNat 154568164306485, Int.negSucc 255896300797540, Int.ofNat 192770596026542, Int.negSucc 64371340303420, Int.negSucc 37375847617413, Int.ofNat 70780610768079, Int.negSucc 47886298677130, Int.ofNat 7236243200995,
    Int.ofNat 18521433890010, Int.negSucc 19972615291166, Int.ofNat 7259959062879, Int.ofNat 4499798183503, Int.negSucc 7474853964936, Int.ofNat 3507365786936, Int.ofNat 1313727244377, Int.negSucc 2874313728520,
    Int.ofNat 1427482945709, Int.ofNat 558254195408, Int.negSucc 1165659560499, Int.ofNat 512058257536, Int.ofNat 317306122624, Int.negSucc 499401908245, Int.ofNat 139113112231, Int.ofNat 188234890411,
    Int.negSucc 217417847055, Int.ofNat 1686382671, Int.ofNat 111780212406, Int.negSucc 78143490752, Int.negSucc 34812357064, Int.ofNat 71669960692, Int.negSucc 6287237701, Int.negSucc 36598082986,
    Int.ofNat 46492154773, Int.ofNat 20289623902, Int.negSucc 38794108487, Int.ofNat 11035733526, Int.ofNat 15494411963, Int.negSucc 32873803207, Int.negSucc 14176267661, Int.ofNat 13961745196,
    Int.negSucc 3244322825, Int.negSucc 10244549943, Int.ofNat 10213920082, Int.ofNat 23934765083, Int.ofNat 12635955872, Int.negSucc 16004793637, Int.negSucc 23756567787, Int.negSucc 4805599940,
    Int.ofNat 9130702833, Int.ofNat 1023352448, Int.negSucc 12045663169, Int.negSucc 9667599274, Int.negSucc 550813456, Int.ofNat 7652184833, Int.ofNat 11382805158, Int.ofNat 9094037907,
    Int.ofNat 5769285327, Int.ofNat 2963702169, Int.ofNat 1203845514, Int.ofNat 463177618, Int.ofNat 130424997, Int.ofNat 39600091, Int.ofNat 7822941, Int.ofNat 1920621
],
  [
    Int.negSucc 3171777482139260, Int.ofNat 6244344318157199, Int.negSucc 5938980962235253, Int.ofNat 5410156500471014, Int.negSucc 4647034820958605, Int.ofNat 3666392798776048, Int.negSucc 2530764325969109, Int.ofNat 1353830828802898,
    Int.negSucc 285621875899637, Int.negSucc 523223984878428, Int.ofNat 968239847078071, Int.negSucc 1030626413489249, Int.ofNat 789306696703272, Int.negSucc 395698409705373, Int.ofNat 18229468367845, Int.ofNat 219068993682676,
    Int.negSucc 275731902552701, Int.ofNat 193599405162793, Int.negSucc 59640246204276, Int.negSucc 45010726460372, Int.ofNat 81319274354854, Int.negSucc 58610708987098, Int.ofNat 13584684461128, Int.ofNat 18938973571105,
    Int.negSucc 25196360137165, Int.ofNat 12687887365650, Int.ofNat 2409796291740, Int.negSucc 8965665754406, Int.ofNat 6229246648513, Int.negSucc 199781826106, Int.negSucc 3244818006876, Int.ofNat 2664768546421,
    Int.negSucc 210878213007, Int.negSucc 1322164569195, Int.ofNat 1109727563576, Int.negSucc 33423553752, Int.negSucc 619606266784, Int.ofNat 459385482597, Int.ofNat 32797597646, Int.negSucc 309538567449,
    Int.ofNat 178307341509, Int.ofNat 40110177010, Int.negSucc 146314384551, Int.ofNat 58199024771, Int.ofNat 40457290795, Int.negSucc 50651425260, Int.ofNat 17792891494, Int.ofNat 36186895205,
    Int.negSucc 11966718561, Int.negSucc 1564014234, Int.ofNat 13368682690, Int.negSucc 11828142048, Int.negSucc 5959599226, Int.negSucc 4586369654, Int.negSucc 20895371571, Int.ofNat 1463197803,
    Int.ofNat 13597402060, Int.negSucc 9980477771, Int.ofNat 2516854060, Int.ofNat 32612057318, Int.ofNat 8479112719, Int.negSucc 27008532780, Int.negSucc 20823327929, Int.ofNat 3619102400,
    Int.ofNat 7874935278, Int.negSucc 4137743692, Int.negSucc 10677780818, Int.negSucc 8840347900, Int.ofNat 1540427749, Int.ofNat 10090700924, Int.ofNat 10748914376, Int.ofNat 8495543383,
    Int.ofNat 4961483483, Int.ofNat 2304173485, Int.ofNat 974543294, Int.ofNat 303793251, Int.ofNat 100073327, Int.ofNat 21500642, Int.ofNat 5692554, Int.ofNat 822089
],
  [
    Int.ofNat 1056496459034008, Int.negSucc 2027872656170152, Int.ofNat 1778322294965701, Int.negSucc 1383447119986808, Int.ofNat 879482246218201, Int.negSucc 322744191378713, Int.negSucc 212414404147679, Int.ofNat 643755163934708,
    Int.negSucc 899668610769772, Int.ofNat 941383801152936, Int.negSucc 780327370725876, Int.ofNat 480737355156071, Int.negSucc 142613452167628, Int.negSucc 131642344155812, Int.ofNat 273501957122843, Int.negSucc 271341456272754,
    Int.ofNat 168209791942797, Int.negSucc 36088483254045, Int.negSucc 60342084726367, Int.ofNat 90712228115382, Int.negSucc 64783296262782, Int.ofNat 16536905251968, Int.ofNat 20169124784866, Int.negSucc 29816680364143,
    Int.ofNat 17751824109998, Int.negSucc 72873691434, Int.negSucc 9908212332983, Int.ofNat 8966409562215, Int.negSucc 2299602902148, Int.negSucc 3044483261666, Int.ofNat 3839385295353, Int.negSucc 1386414522777,
    Int.negSucc 1052456501997, Int.ofNat 1614292624804, Int.negSucc 600754490243, Int.negSucc 484977458034, Int.ofNat 710203489988, Int.negSucc 224329101427, Int.negSucc 282931701370, Int.ofNat 321228428933,
    Int.negSucc 71829889198, Int.negSucc 172537994542, Int.ofNat 148245059964, Int.ofNat 965198074, Int.negSucc 96190888663, Int.ofNat 73459601311, Int.ofNat 32127121813, Int.negSucc 57906638973,
    Int.ofNat 35296753065, Int.ofNat 34243371613, Int.negSucc 48497092983, Int.ofNat 4806106127, Int.ofNat 21138453015, Int.negSucc 41664629060, Int.negSucc 11535213018, Int.ofNat 28665915098,
    Int.negSucc 9101691373, Int.negSucc 14657873832, Int.ofNat 26494771922, Int.ofNat 25326825602, Int.negSucc 7939823729, Int.negSucc 24972693958, Int.negSucc 13632289511, Int.ofNat 3914964100,
    Int.ofNat 6647523335, Int.negSucc 4405970921, Int.negSucc 13660566991, Int.negSucc 5969688444, Int.ofNat 5118649072, Int.ofNat 10189812795, Int.ofNat 10966468356, Int.ofNat 7451517054,
    Int.ofNat 4039405139, Int.ofNat 1888642900, Int.ofNat 657840204, Int.ofNat 235459630, Int.ofNat 55311881, Int.ofNat 15791151, Int.ofNat 2459698, Int.ofNat 571276
],
  [
    Int.ofNat 128537488135449, Int.negSucc 288734798110826, Int.ofNat 377257545353896, Int.negSucc 503811834913134, Int.ofNat 638866257901395, Int.negSucc 746260233220559, Int.ofNat 790044827172547, Int.negSucc 744094540366361,
    Int.ofNat 601869300801990, Int.negSucc 382906551716320, Int.ofNat 131361618803837, Int.ofNat 94933527705694, Int.negSucc 243323662850469, Int.ofNat 285590293526515, Int.negSucc 229387741694204, Int.ofNat 114642628711857,
    Int.ofNat 3854171344349, Int.negSucc 80467225092558, Int.ofNat 96584831731259, Int.negSucc 64277229783261, Int.ofNat 14213884450078, Int.ofNat 23347094389369, Int.negSucc 33849598771258, Int.ofNat 21643181387778,
    Int.negSucc 2110370819821, Int.negSucc 10572007417935, Int.ofNat 11402841622188, Int.negSucc 4544908086561, Int.negSucc 2434856110262, Int.ofNat 4802084873965, Int.negSucc 2740343746733, Int.negSucc 435248835392,
    Int.ofNat 1964805861264, Int.negSucc 1316719543631, Int.negSucc 93349934004, Int.ofNat 848861670054, Int.negSucc 593124869258, Int.negSucc 71181940049, Int.ofNat 386229482748, Int.negSucc 252559670043,
    Int.negSucc 72768995640, Int.ofNat 181989092917, Int.negSucc 83713557228, Int.negSucc 63442897502, Int.ofNat 91079420590, Int.ofNat 722770647, Int.negSucc 47580798399, Int.ofNat 46948627713,
    Int.ofNat 26521036345, Int.negSucc 43315557645, Int.ofNat 6218901803, Int.ofNat 17239615851, Int.negSucc 28618303714, Int.negSucc 14712531108, Int.ofNat 7245309955, Int.negSucc 351878003,
    Int.negSucc 1447964969, Int.ofNat 4478315951, Int.ofNat 15355339363, Int.ofNat 20300027481, Int.negSucc 8268118382, Int.negSucc 29220642615, Int.negSucc 11311258693, Int.ofNat 10635409527,
    Int.ofNat 5194979678, Int.negSucc 11005029446, Int.negSucc 10937896170, Int.negSucc 2907083861, Int.ofNat 6388596911, Int.ofNat 11953265282, Int.ofNat 9871672612, Int.ofNat 6442901169,
    Int.ofNat 3357762847, Int.ofNat 1322434230, Int.ofNat 515450545, Int.ofNat 133237207, Int.ofNat 41025047, Int.ofNat 6920197, Int.ofNat 1725928, Int.ofNat 175163
],
  [
    Int.negSucc 289044144727785, Int.ofNat 575993086960479, Int.negSucc 567046774016552, Int.ofNat 543921019944827, Int.negSucc 496982479869017, Int.ofNat 417743657801670, Int.negSucc 303257216970169, Int.ofNat 159806070394731,
    Int.negSucc 4672727056962, Int.negSucc 136139397018013, Int.ofNat 234290148225263, Int.negSucc 268775595755612, Int.ofNat 234809543022878, Int.negSucc 148097634125889, Int.ofNat 40706414822324, Int.ofNat 50332955117119,
    Int.negSucc 97780480524716, Int.ofNat 94552714972813, Int.negSucc 54990267133993, Int.ofNat 5591572585879, Int.ofNat 28914743577105, Int.negSucc 37154788273917, Int.ofNat 23682421137307, Int.negSucc 2883660816221,
    Int.negSucc 11420548918897, Int.ofNat 13491147384415, Int.negSucc 6616298059792, Int.negSucc 1606009558581, Int.ofNat 5463177771430, Int.negSucc 4054848295834, Int.ofNat 425001017294, Int.ofNat 2048493344099,
    Int.negSucc 1986255680577, Int.ofNat 448134173297, Int.ofNat 832410250218, Int.negSucc 946567364875, Int.ofNat 240721095234, Int.ofNat 378196328490, Int.negSucc 459009301805, Int.ofNat 101815460770,
    Int.ofNat 182228774915, Int.negSucc 213202908821, Int.ofNat 33861567704, Int.ofNat 102409899820, Int.negSucc 80319872270, Int.ofNat 8244853686, Int.ofNat 63497983594, Int.negSucc 31056992243,
    Int.negSucc 8046752915, Int.ofNat 32263771852, Int.negSucc 25266838483, Int.negSucc 12664491124, Int.ofNat 11791117429, Int.negSucc 28304697913, Int.negSucc 7510970385, Int.ofNat 27730538353,
    Int.negSucc 7545276443, Int.negSucc 9846399738, Int.ofNat 33718240996, Int.ofNat 16756966606, Int.negSucc 26942022686, Int.negSucc 25774379906, Int.ofNat 959550291, Int.ofNat 9362779822,
    Int.negSucc 1049846014, Int.negSucc 9495884415, Int.negSucc 11052294094, Int.negSucc 349315734, Int.ofNat 10049568957, Int.ofNat 11183293753, Int.ofNat 9250791700, Int.ofNat 5442734071,
    Int.ofNat 2462178239, Int.ofNat 1048402954, Int.ofNat 300511373, Int.ofNat 99850969, Int.ofNat 18325151, Int.ofNat 4905060, Int.ofNat 534873, Int.ofNat 117141
]
]

private def c2_HH_7_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 55937062296136, Int.negSucc 103770219962106, Int.ofNat 79452923724091, Int.negSucc 39404633832005, Int.negSucc 14587279984308, Int.ofNat 78083170452364, Int.negSucc 143282784643022, Int.ofNat 199046225192942,
    Int.negSucc 232844514942697, Int.ofNat 233999722544876, Int.negSucc 198118610331306, Int.ofNat 130271438653951, Int.negSucc 45741394595096, Int.negSucc 33786780544309, Int.ofNat 87153027800915, Int.negSucc 102072136979305,
    Int.ofNat 80092400477106, Int.negSucc 36149070995743, Int.negSucc 8493514516181, Int.ofNat 35787129123166, Int.negSucc 38774248040302, Int.ofNat 22995507619862, Int.negSucc 1602673035004, Int.negSucc 12939729219653,
    Int.ofNat 15248520204711, Int.negSucc 8172849217755, Int.negSucc 956868061505, Int.ofNat 6002169092304, Int.negSucc 5286396695378, Int.ofNat 1421709133473, Int.ofNat 1890580246721, Int.negSucc 2549576669397,
    Int.ofNat 1119870509462, Int.ofNat 589642260556, Int.negSucc 1173445010607, Int.ofNat 604856909467, Int.ofNat 222841215179, Int.negSucc 571736779069, Int.ofNat 287515684364, Int.ofNat 114308318506,
    Int.negSucc 287700580955, Int.ofNat 130199159234, Int.ofNat 88304116187, Int.negSucc 143252762625, Int.ofNat 54470175197, Int.ofNat 77932272538, Int.negSucc 78353862441, Int.ofNat 16674828928,
    Int.ofNat 62034343280, Int.negSucc 58471200313, Int.negSucc 13143746056, Int.ofNat 37804519495, Int.negSucc 39393276765, Int.negSucc 22602919245, Int.ofNat 33710315204, Int.negSucc 2750721599,
    Int.negSucc 17297459205, Int.ofNat 23231645532, Int.ofNat 24868710536, Int.negSucc 4213824387, Int.negSucc 23610692565, Int.negSucc 18488927078, Int.ofNat 1198013253, Int.ofNat 9924188954,
    Int.negSucc 1280419098, Int.negSucc 14820487441, Int.negSucc 7643525043, Int.ofNat 4462111606, Int.ofNat 10117235258, Int.ofNat 11742015275, Int.ofNat 7966048144, Int.ofNat 4230292206,
    Int.ofNat 1976743184, Int.ofNat 634337695, Int.ofNat 227666063, Int.ofNat 45707137, Int.ofNat 13125474, Int.ofNat 1543325, Int.ofNat 361578, Int.ofNat 19318
],
  [
    Int.ofNat 87188652692524, Int.negSucc 176588173234377, Int.ofNat 182534937067346, Int.negSucc 190349721624394, Int.ofNat 196794343006638, Int.negSucc 197686112409893, Int.ofNat 188311969105700, Int.negSucc 164789620793326,
    Int.ofNat 125420732527466, Int.negSucc 72453352224351, Int.ofNat 12650030410378, Int.ofNat 43237136837294, Int.negSucc 83317752241046, Int.ofNat 98363419905559, Int.negSucc 85952993781988, Int.ofNat 52165895426274,
    Int.negSucc 10211749256580, Int.negSucc 24663273255548, Int.ofNat 41269183027902, Int.negSucc 37162686449962, Int.ofNat 18892352242580, Int.ofNat 1967192850678, Int.negSucc 15128873549792, Int.ofNat 16439010215402,
    Int.negSucc 8803699090869, Int.negSucc 885658325967, Int.ofNat 6598719508731, Int.negSucc 6319373684111, Int.ofNat 2300934385461, Int.ofNat 1690511408847, Int.negSucc 3039543942601, Int.ofNat 1830066636663,
    Int.ofNat 210947530325, Int.negSucc 1316477252835, Int.ofNat 1021238632203, Int.negSucc 77134197574, Int.negSucc 582746126964, Int.ofNat 506394221422, Int.negSucc 68960020537, Int.negSucc 272056859705,
    Int.ofNat 233832032410, Int.negSucc 11753490505, Int.negSucc 135604111816, Int.ofNat 104130457867, Int.ofNat 34880165490, Int.negSucc 72444828469, Int.ofNat 42182423706, Int.ofNat 40402358452,
    Int.negSucc 53676599868, Int.ofNat 1331779500, Int.ofNat 22465233572, Int.negSucc 30111026878, Int.negSucc 13092957941, Int.ofNat 6056329230, Int.negSucc 1955973060, Int.ofNat 6930307522,
    Int.ofNat 5141120297, Int.ofNat 5820474666, Int.ofNat 22465857953, Int.negSucc 1890382855, Int.negSucc 33142235012, Int.negSucc 16275730674, Int.ofNat 12375204391, Int.ofNat 8388801545,
    Int.negSucc 10723002286, Int.negSucc 11513218826, Int.negSucc 3993794204, Int.ofNat 5837608120, Int.ofNat 12728504146, Int.ofNat 10360445535, Int.ofNat 6669482029, Int.ofNat 3442918806,
    Int.ofNat 1251890301, Int.ofNat 486039228, Int.ofNat 107432238, Int.ofNat 33092883, Int.ofNat 4212812, Int.ofNat 1054872, Int.ofNat 60321, Int.ofNat 12424
],
  [
    Int.negSucc 58647633883600, Int.ofNat 115221844004287, Int.negSucc 108824675933852, Int.ofNat 97472730780001, Int.negSucc 80495768330584, Int.ofNat 57405274948969, Int.negSucc 28608797208218, Int.negSucc 4228361894226,
    Int.ofNat 37646203208851, Int.negSucc 66724372135708, Int.ofNat 85741726094729, Int.negSucc 89967329121156, Int.ofNat 77381260520070, Int.negSucc 50397416495467, Int.ofNat 15833948229064, Int.ofNat 16553451325740,
    Int.negSucc 37559322547623, Int.ofNat 41950928676789, Int.negSucc 30889194695845, Int.ofNat 11264837028841, Int.ofNat 7406621656257, Int.negSucc 17536266146631, Int.ofNat 16743021841818, Int.negSucc 8261009797126,
    Int.negSucc 1568460541315, Int.ofNat 7313514631294, Int.negSucc 7066161713888, Int.ofNat 2888808336942, Int.ofNat 1551076453582, Int.negSucc 3419580462979, Int.ofNat 2431420621856, Int.negSucc 176748209086,
    Int.negSucc 1377586005754, Int.ofNat 1394293434787, Int.negSucc 404248205481, Int.negSucc 538548273412, Int.ofNat 716032994532, Int.negSucc 298692737992, Int.negSucc 219920198616, Int.ofNat 350811902426,
    Int.negSucc 160969415051, Int.negSucc 94597374095, Int.ofNat 179759997016, Int.negSucc 59987028413, Int.negSucc 49450354290, Int.ofNat 94953195760, Int.negSucc 23883831750, Int.negSucc 39112306477,
    Int.ofNat 50493487623, Int.negSucc 22425093376, Int.negSucc 32939246317, Int.ofNat 25285326120, Int.negSucc 23144198168, Int.negSucc 19776319555, Int.ofNat 37031687906, Int.ofNat 73974974,
    Int.negSucc 19827806128, Int.ofNat 32481702410, Int.ofNat 21780953858, Int.negSucc 28970486594, Int.negSucc 29116253658, Int.ofNat 767401694, Int.ofNat 10665899580, Int.ofNat 460749490,
    Int.negSucc 8585076681, Int.negSucc 12363030361, Int.negSucc 1147157074, Int.ofNat 10861415274, Int.ofNat 11629940616, Int.ofNat 9564691338, Int.ofNat 5509853163, Int.ofNat 2306003259,
    Int.ofNat 970561362, Int.ofNat 238007128, Int.ofNat 78649146, Int.ofNat 10890040, Int.ofNat 2912077, Int.ofNat 178780, Int.ofNat 39261, Int.ofNat 0
],
  [
    Int.negSucc 13604878611692, Int.ofNat 28908902674732, Int.negSucc 33939072482764, Int.ofNat 41808329707346, Int.negSucc 51770840219552, Int.ofNat 62466032429773, Int.negSucc 72127417657215, Int.ofNat 78412871062884,
    Int.negSucc 78985214482157, Int.ofNat 71835438801631, Int.negSucc 56309116128419, Int.ofNat 33570508780583, Int.negSucc 7155537811881, Int.negSucc 17720038669417, Int.ofNat 35289860337704, Int.negSucc 41381589036155,
    Int.ofNat 35054463775310, Int.negSucc 19490577232459, Int.ofNat 969841476425, Int.ofNat 13514505784311, Int.negSucc 19214151580097, Int.ofNat 15621508807325, Int.negSucc 6303862145253, Int.negSucc 3135615178014,
    Int.ofNat 8209953095759, Int.negSucc 7523217585779, Int.ofNat 3097388601771, Int.ofNat 1590971795816, Int.negSucc 3754012169459, Int.ofNat 2931725580123, Int.negSucc 550191106980, Int.negSucc 1343774197689,
    Int.ofNat 1674062515436, Int.negSucc 735458516387, Int.negSucc 408031490426, Int.ofNat 830612647601, Int.negSucc 507027308753, Int.negSucc 116376026702, Int.ofNat 408312687292, Int.negSucc 281414791651,
    Int.negSucc 37368373625, Int.ofNat 221170522443, Int.negSucc 138591085635, Int.negSucc 27904039830, Int.ofNat 137563858173, Int.negSucc 70231300451, Int.negSucc 32101434686, Int.ofNat 89967601459,
    Int.negSucc 52284476318, Int.negSucc 43393507310, Int.ofNat 52931813298, Int.negSucc 29139486371, Int.negSucc 36046803589, Int.ofNat 38928532579, Int.ofNat 5036236299, Int.negSucc 20710318112,
    Int.ofNat 22820978868, Int.ofNat 23574456795, Int.negSucc 6244138535, Int.negSucc 23045904279, Int.negSucc 20008763316, Int.negSucc 15064641, Int.ofNat 12321336835, Int.ofNat 802505782,
    Int.negSucc 16291634468, Int.negSucc 8396447853, Int.ofNat 5320139022, Int.ofNat 10577361140, Int.ofNat 12297218667, Int.ofNat 8035466689, Int.ofNat 3954173872, Int.ofNat 1809699583,
    Int.ofNat 496947047, Int.ofNat 176224271, Int.ofNat 26680593, Int.ofNat 7614419, Int.ofNat 503627, Int.ofNat 117784, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33526635297859, Int.negSucc 66931263333748, Int.ofNat 66377396769262, Int.negSucc 65040922734525, Int.ofNat 62251735008648, Int.negSucc 57308847929787, Int.ofNat 49442349662566, Int.negSucc 38237039560664,
    Int.ofNat 23731105299457, Int.negSucc 6866626933735, Int.negSucc 10548323889025, Int.ofNat 25816440162515, Int.negSucc 36021579988911, Int.ofNat 38746683688223, Int.negSucc 33176885514805, Int.ofNat 20672744243889,
    Int.negSucc 4832706562030, Int.negSucc 9552133703612, Int.ofNat 18131815370680, Int.negSucc 18767955035963, Int.ofNat 12461550741814, Int.negSucc 2862100731150, Int.negSucc 5414628783261, Int.ofNat 9078822864552,
    Int.negSucc 7477519257398, Int.ofNat 2727300485264, Int.ofNat 1995924782529, Int.negSucc 4147769269194, Int.ofNat 3314286792881, Int.negSucc 808532773694, Int.negSucc 1346038461478, Int.ofNat 1934316358729,
    Int.negSucc 1081048485450, Int.negSucc 215973397338, Int.ofNat 893520443227, Int.negSucc 725290916097, Int.ofNat 70333773683, Int.ofNat 384366430688, Int.negSucc 391494732974, Int.ofNat 77982651896,
    Int.ofNat 183659913024, Int.negSucc 188887256180, Int.ofNat 37298658892, Int.ofNat 118607461006, Int.negSucc 91035358178, Int.ofNat 1373775818, Int.ofNat 75050715719, Int.negSucc 61139085258,
    Int.negSucc 20001359219, Int.ofNat 39856066103, Int.negSucc 31568364570, Int.negSucc 19735725546, Int.ofNat 14797404955, Int.negSucc 2559423495, Int.ofNat 8305581210, Int.ofNat 10923426810,
    Int.negSucc 897541782, Int.ofNat 18699574884, Int.ofNat 1496556638, Int.negSucc 35913942827, Int.negSucc 19111213402, Int.ofNat 15650942796, Int.ofNat 10965342406, Int.negSucc 12309107175,
    Int.negSucc 12050275721, Int.negSucc 3309375981, Int.ofNat 6385542922, Int.ofNat 13805030497, Int.ofNat 10537826934, Int.ofNat 6286663799, Int.ofNat 3142465879, Int.ofNat 977466904,
    Int.ofNat 372210004, Int.ofNat 61996523, Int.ofNat 18873724, Int.ofNat 1350082, Int.ofNat 335904, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8667733762426, Int.ofNat 16499472301665, Int.negSucc 14038655073176, Int.ofNat 9898599150433, Int.negSucc 4185733528658, Int.negSucc 2968482374595, Int.ofNat 11104809999576, Int.negSucc 19568280410480,
    Int.ofNat 27270974350779, Int.negSucc 32969516319101, Int.ofNat 35273010379743, Int.negSucc 33188841472787, Int.ofNat 26365871742557, Int.negSucc 15627485650161, Int.ofNat 2918940265796, Int.ofNat 8889843312911,
    Int.negSucc 16881849309122, Int.ofNat 19057835517214, Int.negSucc 15224871934663, Int.ofNat 7272482390866, Int.ofNat 1533512006242, Int.negSucc 7754641413929, Int.ofNat 9426586691487, Int.negSucc 6669562078112,
    Int.ofNat 1691019661792, Int.ofNat 2735124572817, Int.negSucc 4518855546871, Int.ofNat 3445922670406, Int.negSucc 813741910133, Int.negSucc 1467256066126, Int.ofNat 2173255663594, Int.negSucc 1341441878806,
    Int.negSucc 76918605247, Int.ofNat 969597854502, Int.negSucc 942634191498, Int.ofNat 261746584764, Int.ofNat 348626287786, Int.negSucc 518197000677, Int.ofNat 233146761817, Int.ofNat 121972847344,
    Int.negSucc 248797930895, Int.ofNat 147746578135, Int.ofNat 61999018661, Int.negSucc 126071970088, Int.ofNat 76869642821, Int.ofNat 32352531239, Int.negSucc 79899058711, Int.ofNat 42180140758,
    Int.ofNat 6991007221, Int.negSucc 56691393833, Int.ofNat 24409783282, Int.negSucc 3115233191, Int.negSucc 30375305708, Int.ofNat 38313450642, Int.ofNat 12288130789, Int.negSucc 28004992858,
    Int.ofNat 28478436696, Int.ofNat 25316861544, Int.negSucc 34165282721, Int.negSucc 32297457799, Int.ofNat 4889254989, Int.ofNat 13180127411, Int.negSucc 713341768, Int.negSucc 8830656276,
    Int.negSucc 12485507146, Int.negSucc 580181441, Int.ofNat 12781936325, Int.ofNat 12138526618, Int.ofNat 9211069260, Int.ofNat 5061542993, Int.ofNat 1809608946, Int.ofNat 740696250,
    Int.ofNat 136701194, Int.ofNat 44376247, Int.ofNat 3447867, Int.ofNat 911740, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12918811324327, Int.ofNat 26133947275250, Int.negSucc 27016519819286, Int.ofNat 28267067422035, Int.negSucc 29644978187984, Int.ofNat 30698247175142, Int.negSucc 30965730512600, Int.ofNat 29855730874441,
    Int.negSucc 26904575574920, Int.ofNat 21773494051422, Int.negSucc 14544144698369, Int.ofNat 5758329160208, Int.ofNat 3453447946057, Int.negSucc 11545961138875, Int.ofNat 16874284835328, Int.negSucc 18180745140020,
    Int.ofNat 15164110369061, Int.negSucc 8703404487583, Int.ofNat 860541572664, Int.ofNat 5876930107364, Int.negSucc 9353895240223, Int.ofNat 8806211079642, Int.negSucc 5010654112798, Int.ofNat 101245691059,
    Int.ofNat 3651809813532, Int.negSucc 4751572360606, Int.ofNat 3292825067988, Int.negSucc 567565203722, Int.negSucc 1670125492068, Int.ofNat 2341522849937, Int.negSucc 1475106825551, Int.negSucc 14806241200,
    Int.ofNat 1022225403527, Int.negSucc 1092487541355, Int.ofNat 399090464926, Int.ofNat 315340126763, Int.negSucc 603029800636, Int.ofNat 355545365235, Int.ofNat 71374703375, Int.negSucc 297947688109,
    Int.ofNat 234282580437, Int.ofNat 15564849715, Int.negSucc 161200947373, Int.ofNat 146568420656, Int.ofNat 5736710349, Int.negSucc 106070879222, Int.ofNat 92565318799, Int.negSucc 12494263819,
    Int.negSucc 84261779238, Int.ofNat 57444853388, Int.negSucc 3080205659, Int.negSucc 53439917795, Int.ofNat 41945535351, Int.ofNat 18897617948, Int.negSucc 29048467848, Int.ofNat 22531280763,
    Int.ofNat 25759493783, Int.negSucc 14879161884, Int.negSucc 25806343288, Int.negSucc 16234824219, Int.ofNat 1933759427, Int.ofNat 13012949172, Int.ofNat 1173491012, Int.negSucc 18145574494,
    Int.negSucc 8192231367, Int.ofNat 8194210030, Int.ofNat 11706324661, Int.ofNat 12318277801, Int.ofNat 7516543845, Int.ofNat 3148724338, Int.ofNat 1387406255, Int.ofNat 286130219,
    Int.ofNat 99021129, Int.ofNat 8396884, Int.ofNat 2357948, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10524848588733, Int.negSucc 20800801950061, Int.ofNat 20006399673292, Int.negSucc 18609526400501, Int.ofNat 16483052079354, Int.negSucc 13537198134038, Int.ofNat 9694165120319, Int.negSucc 5011278716757,
    Int.negSucc 316338144208, Int.ofNat 5860403360634, Int.negSucc 10992290404004, Int.ofNat 14917041360069, Int.negSucc 16835409212249, Int.ofNat 16167610116791, Int.negSucc 12788879589297, Int.ofNat 7247498260021,
    Int.negSucc 722332368585, Int.negSucc 5144732887254, Int.ofNat 8824206580333, Int.negSucc 9341497007941, Int.ofNat 6851370168596, Int.negSucc 2487402456292, Int.negSucc 1862465508209, Int.ofNat 4566297916458,
    Int.negSucc 4734398299790, Int.ofNat 2813796100511, Int.negSucc 61657040182, Int.negSucc 1990143822217, Int.ofNat 2478267697694, Int.negSucc 1524845802642, Int.negSucc 15122791677, Int.ofNat 1072597481571,
    Int.negSucc 1202036487105, Int.ofNat 526196255742, Int.ofNat 252467026774, Int.negSucc 633468309882, Int.ofNat 449988251001, Int.negSucc 11724235300, Int.negSucc 291131330034, Int.ofNat 281382489733,
    Int.negSucc 38406769939, Int.negSucc 143478083236, Int.ofNat 174646037995, Int.negSucc 23999328205, Int.negSucc 97082704321, Int.ofNat 102067480035, Int.negSucc 28369136921, Int.negSucc 71331025212,
    Int.ofNat 58745378592, Int.negSucc 12966823759, Int.negSucc 42824283802, Int.ofNat 27879458657, Int.ofNat 7908616883, Int.negSucc 2129211127, Int.ofNat 17340830390, Int.negSucc 478749064,
    Int.ofNat 7772976151, Int.ofNat 78666858, Int.negSucc 35400770277, Int.negSucc 18866911320, Int.ofNat 20178504842, Int.ofNat 12860071362, Int.negSucc 16441106130, Int.negSucc 12834792518,
    Int.ofNat 24364369, Int.ofNat 8290750301, Int.ofNat 14794032262, Int.ofNat 10194421359, Int.ofNat 5138062660, Int.ofNat 2442320801, Int.ofNat 568609620, Int.ofNat 209760316,
    Int.ofNat 19519327, Int.ofNat 5816272, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 1931367896386, Int.negSucc 4139316554984, Int.ofNat 4929076355581, Int.negSucc 6215612259778, Int.ofNat 7890915545732, Int.negSucc 9842277086017, Int.ofNat 11844322472101, Int.negSucc 13638786715301,
    Int.ofNat 14871356746197, Int.negSucc 15187311949812, Int.ofNat 14258419499041, Int.negSucc 11897518688599, Int.ofNat 8170877362672, Int.negSucc 3441578619420, Int.negSucc 1550203555995, Int.ofNat 5897230015605,
    Int.negSucc 8602188933482, Int.ofNat 9068913991585, Int.negSucc 7158911865028, Int.ofNat 3577781466735, Int.ofNat 542255289865, Int.negSucc 3741444495255, Int.ofNat 5063598798678, Int.negSucc 4208109758595,
    Int.ofNat 1876736874755, Int.ofNat 734442619167, Int.negSucc 2410137668612, Int.ofNat 2548205932249, Int.negSucc 1417381879090, Int.negSucc 157196183578, Int.ofNat 1206093011447, Int.negSucc 1317832814817,
    Int.ofNat 624293381290, Int.ofNat 213738276335, Int.negSucc 686665568772, Int.ofNat 560817634951, Int.negSucc 119342811009, Int.negSucc 263308372489, Int.ofNat 343761128229, Int.negSucc 128856962348,
    Int.negSucc 88700448971, Int.ofNat 193342378098, Int.negSucc 92361687701, Int.negSucc 45135097510, Int.ofNat 104861743112, Int.negSucc 70966632422, Int.negSucc 20595696930, Int.ofNat 51222830946,
    Int.negSucc 54851799659, Int.negSucc 4564687355, Int.ofNat 25982314884, Int.negSucc 26999329031, Int.ofNat 25536826287, Int.ofNat 26189425744, Int.negSucc 31171704345, Int.ofNat 18337028819,
    Int.ofNat 27410212770, Int.negSucc 40114110371, Int.negSucc 35701419688, Int.ofNat 14114286635, Int.ofNat 17701990810, Int.negSucc 6238721584, Int.negSucc 10934758019, Int.negSucc 10089230205,
    Int.ofNat 1795883389, Int.ofNat 15472316708, Int.ofNat 12429311137, Int.ofNat 7837089464, Int.ofNat 4030958265, Int.ofNat 1072765553, Int.ofNat 421874653, Int.ofNat 43347026,
    Int.ofNat 13696384, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6681652209920, Int.ofNat 13362775327602, Int.negSucc 13328942387270, Int.ofNat 13219908433589, Int.negSucc 12930364472365, Int.ofNat 12362490086947, Int.negSucc 11367093739039, Int.ofNat 9851386460032,
    Int.negSucc 7711129267456, Int.ofNat 4987265256315, Int.negSucc 1768622841113, Int.negSucc 1625515768174, Int.ofNat 4827418453184, Int.negSucc 7275217143239, Int.ofNat 8533989462936, Int.negSucc 8211750284653,
    Int.ofNat 6350131733275, Int.negSucc 3268562441329, Int.negSucc 218023145345, Int.ofNat 3218358146337, Int.negSucc 4840361371302, Int.ofNat 4716884808445, Int.negSucc 3018033988219, Int.ofNat 557200007989,
    Int.ofNat 1646056888477, Int.negSucc 2723603764977, Int.ofNat 2400382298335, Int.negSucc 1070408173354, Int.negSucc 464451959391, Int.ofNat 1379837255238, Int.negSucc 1375579638826, Int.ofNat 607662808156,
    Int.ofNat 263077073668, Int.negSucc 768712590303, Int.ofNat 651860762403, Int.negSucc 174737597126, Int.negSucc 271027516627, Int.ofNat 419260382526, Int.negSucc 215357273687, Int.negSucc 59233755124,
    Int.ofNat 231745285611, Int.negSucc 168310163815, Int.ofNat 3773586796, Int.ofNat 129483514317, Int.negSucc 129626746285, Int.ofNat 20770155470, Int.ofNat 59363555628, Int.negSucc 103495267311,
    Int.ofNat 27459106089, Int.ofNat 41296511029, Int.negSucc 62185898402, Int.ofNat 30993495321, Int.ofNat 40759033909, Int.negSucc 39391115257, Int.ofNat 15582303245, Int.ofNat 33645823563,
    Int.negSucc 28023548471, Int.negSucc 33947722620, Int.negSucc 4451042914, Int.ofNat 8914330368, Int.ofNat 9079610279, Int.negSucc 1389914283, Int.negSucc 18815320015, Int.negSucc 6382005354,
    Int.ofNat 13119020436, Int.ofNat 13227922891, Int.ofNat 11118737190, Int.ofNat 6215539056, Int.ofNat 1920917273, Int.ofNat 805477406, Int.ofNat 92032281, Int.ofNat 30816866,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2113625149631, Int.negSucc 4078027278200, Int.ofNat 3653097793617, Int.negSucc 2922159093393, Int.ofNat 1909623747641, Int.negSucc 600601376899, Int.negSucc 939305639020, Int.ofNat 2661527326592,
    Int.negSucc 4406902530080, Int.ofNat 6024066580495, Int.negSucc 7250344437356, Int.ofNat 7877001874067, Int.negSucc 7654925686733, Int.ofNat 6514318321598, Int.negSucc 4468719688391, Int.ofNat 1832297926240,
    Int.ofNat 974758835178, Int.negSucc 3311708027926, Int.ofNat 4679439622337, Int.negSucc 4688564102327, Int.ofNat 3436681914262, Int.negSucc 1320932721991, Int.negSucc 867010283996, Int.ofNat 2400395548398,
    Int.negSucc 2767393503939, Int.ofNat 1982000608287, Int.negSucc 547741898639, Int.negSucc 839268060596, Int.ofNat 1505369170194, Int.negSucc 1325693706773, Int.ofNat 492094299621, Int.ofNat 362538622789,
    Int.negSucc 819509545791, Int.ofNat 677705242533, Int.negSucc 175629601898, Int.negSucc 291947249129, Int.ofNat 453006986552, Int.negSucc 255130547712, Int.negSucc 50455216690, Int.ofNat 257789490789,
    Int.negSucc 201862963063, Int.ofNat 26356503547, Int.ofNat 143562747131, Int.negSucc 161912939324, Int.ofNat 35200517279, Int.ofNat 66697128226, Int.negSucc 117831672311, Int.ofNat 37712807749,
    Int.ofNat 42965876930, Int.negSucc 69890728305, Int.ofNat 24428400964, Int.ofNat 38245801992, Int.negSucc 21625616924, Int.ofNat 14131079077, Int.ofNat 12065186044, Int.negSucc 9724989768,
    Int.negSucc 10189081984, Int.negSucc 26350798388, Int.negSucc 12540972761, Int.ofNat 22189789591, Int.ofNat 12446092490, Int.negSucc 22089831738, Int.negSucc 13223396774, Int.ofNat 6956672456,
    Int.ofNat 11500375990, Int.ofNat 14560169192, Int.ofNat 8905922951, Int.ofNat 3262616301, Int.ofNat 1459336927, Int.ofNat 186946894, Int.ofNat 66302954, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2818640359406, Int.negSucc 5694266604534, Int.ofNat 5888859104595, Int.negSucc 6162577510208, Int.ofNat 6505210571910, Int.negSucc 6816758635524, Int.ofNat 7053065798913, Int.negSucc 7073931595634,
    Int.ofNat 6821754429777, Int.negSucc 6153031175286, Int.ofNat 5064515344417, Int.negSucc 3498856540901, Int.ofNat 1612857474386, Int.ofNat 470999935280, Int.negSucc 2393192573437, Int.ofNat 3895735203097,
    Int.negSucc 4592953373483, Int.ofNat 4375757897871, Int.negSucc 3201291510411, Int.ofNat 1410422504173, Int.ofNat 556209579260, Int.negSucc 2099567473407, Int.ofNat 2782419451230, Int.negSucc 2454022892207,
    Int.ofNat 1305622948887, Int.ofNat 101887017938, Int.negSucc 1225172874675, Int.ofNat 1583146973636, Int.negSucc 1194954576575, Int.ofNat 320034564228, Int.ofNat 484370713933, Int.negSucc 862035074278,
    Int.ofNat 675218092635, Int.negSucc 172774220871, Int.negSucc 298311599368, Int.ofNat 462880306004, Int.negSucc 279585094785, Int.negSucc 17018235207, Int.ofNat 248342990777, Int.negSucc 214905573018,
    Int.ofNat 55142808913, Int.ofNat 115622186217, Int.negSucc 162151628996, Int.ofNat 58784874656, Int.ofNat 42819135938, Int.negSucc 101525537942, Int.ofNat 48100732188, Int.ofNat 8035433295,
    Int.negSucc 52291629979, Int.ofNat 34837821314, Int.ofNat 8469656672, Int.negSucc 1264435548, Int.ofNat 28376807111, Int.negSucc 20285170049, Int.ofNat 164294941, Int.ofNat 22175357861,
    Int.negSucc 39440267638, Int.negSucc 35921490732, Int.ofNat 25328273519, Int.ofNat 23000322091, Int.negSucc 16989867656, Int.negSucc 14900605666, Int.negSucc 2706024283, Int.ofNat 6528138668,
    Int.ofNat 17377654236, Int.ofNat 11758302404, Int.ofNat 5251055165, Int.ofNat 2507015977, Int.ofNat 363562110, Int.ofNat 136506083, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2559042393591, Int.ofNat 5088803855793, Int.negSucc 4922474951062, Int.ofNat 4678329952441, Int.negSucc 4260730263408, Int.ofNat 3720271028013, Int.negSucc 2960795068426, Int.ofNat 2050001568856,
    Int.negSucc 925259913398, Int.negSucc 290546989353, Int.ofNat 1586232529684, Int.negSucc 2759735948713, Int.ofNat 3721824951326, Int.negSucc 4237514432025, Int.ofNat 4228733533309, Int.negSucc 3578960729766,
    Int.ofNat 2388382724707, Int.negSucc 817540540844, Int.negSucc 792198936391, Int.ofNat 2080373374662, Int.negSucc 2721279218395, Int.ofNat 2548934457404, Int.negSucc 1665489275899, Int.ofNat 373474085881,
    Int.ofNat 831612258219, Int.negSucc 1557896041564, Int.ofNat 1547947594829, Int.negSucc 943174170435, Int.ofNat 38582749432, Int.ofNat 665751733528, Int.negSucc 929284056829, Int.ofNat 657642270857,
    Int.negSucc 131216528065, Int.negSucc 336385574282, Int.ofNat 506455428776, Int.negSucc 317589107006, Int.ofNat 15414666463, Int.ofNat 245773972002, Int.negSucc 256197136172, Int.ofNat 107008432338,
    Int.ofNat 81282282472, Int.negSucc 170345391078, Int.ofNat 112844276472, Int.negSucc 2772579838, Int.negSucc 96950879134, Int.ofNat 80994492940, Int.negSucc 41618579549, Int.negSucc 37813763348,
    Int.ofNat 68840972977, Int.negSucc 31275515883, Int.negSucc 850669054, Int.ofNat 54756180420, Int.negSucc 37715165092, Int.negSucc 3160789528, Int.ofNat 41211504217, Int.negSucc 37530071299,
    Int.negSucc 45917688422, Int.ofNat 15167795793, Int.ofNat 21869791235, Int.negSucc 3741624657, Int.negSucc 8578777959, Int.negSucc 14036104033, Int.negSucc 1429959690, Int.ofNat 18473463798,
    Int.ofNat 14104262296, Int.ofNat 7996335574, Int.ofNat 4078672298, Int.ofNat 677302234, Int.ofNat 269111993, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 429657901884, Int.ofNat 930131314533, Int.negSucc 1090620759170, Int.ofNat 1383767887932, Int.negSucc 1747020033191, Int.ofNat 2207304946039, Int.negSucc 2682753210445, Int.ofNat 3173339045737,
    Int.negSucc 3571098482146, Int.ofNat 3848148115876, Int.negSucc 3883867015345, Int.ofNat 3652476920028, Int.negSucc 3072450138034, Int.ofNat 2188210835628, Int.negSucc 1032968217326, Int.negSucc 218662615552,
    Int.ofNat 1399255150264, Int.negSucc 2257528301927, Int.ofNat 2625981019874, Int.negSucc 2391195677305, Int.ofNat 1614025753099, Int.negSucc 504893532835, Int.negSucc 625625101665, Int.ofNat 1406884469557,
    Int.negSucc 1650039387041, Int.ofNat 1260077645928, Int.negSucc 509033609471, Int.negSucc 343283107054, Int.ofNat 864133148715, Int.negSucc 937411288290, Int.ofNat 556068476114, Int.ofNat 4709969270,
    Int.negSucc 430079964289, Int.ofNat 553251531550, Int.negSucc 324287124072, Int.negSucc 12386608967, Int.ofNat 283781767584, Int.negSucc 304411451905, Int.ofNat 141914003598, Int.ofNat 87617339444,
    Int.negSucc 203606127933, Int.ofNat 160611468381, Int.negSucc 29820648270, Int.negSucc 118806990637, Int.ofNat 121534797453, Int.negSucc 66336916940, Int.negSucc 42695674934, Int.ofNat 97895262472,
    Int.negSucc 54141802091, Int.negSucc 14240799454, Int.ofNat 72862647290, Int.negSucc 31248210808, Int.negSucc 9180430512, Int.ofNat 34007856116, Int.negSucc 25796939463, Int.negSucc 33116565250,
    Int.negSucc 4166514230, Int.ofNat 5196180817, Int.ofNat 13394976407, Int.ofNat 5450145488, Int.negSucc 23790451884, Int.negSucc 10656678444, Int.ofNat 16652656651, Int.ofNat 14973431187,
    Int.ofNat 11495202661, Int.ofNat 6272117586, Int.ofNat 1209397150, Int.ofNat 508322653, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1746923261242, Int.negSucc 3478838104343, Int.ofNat 3492806498644, Int.negSucc 3462051560660, Int.ofNat 3432086804964, Int.negSucc 3315818335811, Int.ofNat 3150001393930, Int.negSucc 2842039058035,
    Int.ofNat 2433036139518, Int.negSucc 1845389475368, Int.ofNat 1148902987467, Int.negSucc 312926128258, Int.negSucc 539897279849, Int.ofNat 1371591079653, Int.negSucc 2018048791783, Int.ofNat 2402917733375,
    Int.negSucc 2405525140918, Int.ofNat 2009582418176, Int.negSucc 1266825534542, Int.ofNat 304512082057, Int.ofNat 624860577055, Int.negSucc 1338791125726, Int.ofNat 1583757599162, Int.negSucc 1380006717195,
    Int.ofNat 738249020877, Int.ofNat 21111583605, Int.negSucc 684054867445, Int.ofNat 959276918486, Int.negSucc 815664413295, Int.ofNat 351411524740, Int.ofNat 182910734117, Int.negSucc 516885909099,
    Int.ofNat 538256678444, Int.negSucc 264270526169, Int.negSucc 80403546078, Int.ofNat 326826128022, Int.negSucc 308486536637, Int.ofNat 130535077248, Int.ofNat 114450276876, Int.negSucc 229308976165,
    Int.ofNat 166691046319, Int.negSucc 27322038676, Int.negSucc 132649872095, Int.ofNat 137811761995, Int.negSucc 63718578201, Int.negSucc 49841405065, Int.ofNat 94450302521, Int.negSucc 54670794516,
    Int.negSucc 13315765159, Int.ofNat 66516607035, Int.negSucc 17947104889, Int.negSucc 1689344668, Int.ofNat 8546622433, Int.negSucc 17246153700, Int.negSucc 2339351636, Int.negSucc 22739340616,
    Int.negSucc 22257340065, Int.ofNat 27381675687, Int.ofNat 22558621825, Int.negSucc 28204095460, Int.negSucc 17984295191, Int.ofNat 11015817330, Int.ofNat 13272311633, Int.ofNat 15547449341,
    Int.ofNat 9090629423, Int.ofNat 2070885633, Int.ofNat 920476157, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 573933535800, Int.ofNat 1130233950423, Int.negSucc 1013106285870, Int.ofNat 858002094941, Int.negSucc 602229636315, Int.ofNat 305849227563, Int.ofNat 82220230924, Int.negSucc 497773856408,
    Int.ofNat 965912996065, Int.negSucc 1412660523125, Int.ofNat 1825653275550, Int.negSucc 2126351340627, Int.ofNat 2271154765650, Int.negSucc 2207553123738, Int.ofNat 1897692340100, Int.negSucc 1370643504224,
    Int.ofNat 646960390746, Int.ofNat 125432030499, Int.negSucc 861046194318, Int.ofNat 1350211338900, Int.negSucc 1541211437484, Int.ofNat 1324239340325, Int.negSucc 819571975868, Int.ofNat 123245758431,
    Int.ofNat 499930853657, Int.negSucc 894675725324, Int.ofNat 910178889454, Int.negSucc 604947862398, Int.ofNat 107831565707, Int.ofNat 337415214825, Int.negSucc 554367469748, Int.ofNat 481081632265,
    Int.negSucc 174568915288, Int.negSucc 134597047127, Int.ofNat 341683511219, Int.negSucc 285509173486, Int.ofNat 103009489408, Int.ofNat 118592205647, Int.negSucc 226651346149, Int.ofNat 157233857515,
    Int.negSucc 26382911684, Int.negSucc 114558677929, Int.ofNat 129510493190, Int.negSucc 70156064846, Int.negSucc 35096386714, Int.ofNat 70194299782, Int.negSucc 54329507650, Int.ofNat 16562140082,
    Int.ofNat 42377653361, Int.negSucc 22409699347, Int.ofNat 24513104619, Int.negSucc 12455537392, Int.negSucc 21932547710, Int.ofNat 28796101213, Int.negSucc 30962999516, Int.negSucc 47872863940,
    Int.ofNat 31708467666, Int.ofNat 34737321567, Int.negSucc 24512860158, Int.negSucc 19576352897, Int.ofNat 1443914301, Int.ofNat 8143196478, Int.ofNat 19682927184, Int.ofNat 12363668663,
    Int.ofNat 3402065624, Int.ofNat 1598721746, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 827392710652, Int.ofNat 1673009806886, Int.negSucc 1718794026149, Int.ofNat 1793193337677, Int.negSucc 1881574935830, Int.ofNat 1973804278926, Int.negSucc 2050820394305, Int.ofNat 2089073300173,
    Int.negSucc 2068904352439, Int.ofNat 1957273002915, Int.negSucc 1745266189127, Int.ofNat 1405397560871, Int.negSucc 960246736179, Int.ofNat 411193272593, Int.ofNat 168110005665, Int.negSucc 736161570763,
    Int.ofNat 1177370539012, Int.negSucc 1443282500526, Int.ofNat 1437066674074, Int.negSucc 1185011965595, Int.ofNat 688042836088, Int.negSucc 103887414001, Int.negSucc 475237352092, Int.ofNat 838253549777,
    Int.negSucc 948199645682, Int.ofNat 727252057416, Int.negSucc 322450754540, Int.negSucc 148074850107, Int.ofNat 483619438296, Int.negSucc 562748804720, Int.ofNat 414001734833, Int.negSucc 79072342465,
    Int.negSucc 194766183284, Int.ofNat 355689226840, Int.negSucc 280665618113, Int.ofNat 86062077596, Int.ofNat 119543693947, Int.negSucc 225921859285, Int.ofNat 173316576583, Int.negSucc 43960216084,
    Int.negSucc 95486788196, Int.ofNat 129802307967, Int.negSucc 104217795742, Int.negSucc 4648868962, Int.ofNat 62704592417, Int.negSucc 73418760692, Int.ofNat 55562965723, Int.ofNat 24129177581,
    Int.negSucc 48896464774, Int.ofNat 56605067752, Int.negSucc 12106636916, Int.negSucc 37689041266, Int.ofNat 41961501363, Int.negSucc 26449476397, Int.negSucc 57728967917, Int.ofNat 24196832900,
    Int.ofNat 33990624886, Int.negSucc 12521965466, Int.negSucc 12451136626, Int.negSucc 11005003026, Int.negSucc 553348905, Int.ofNat 23134876306, Int.ofNat 15669287419, Int.ofNat 5364248307,
    Int.ofNat 2664536244, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 770773546983, Int.negSucc 1525056901757, Int.ofNat 1489851365985, Int.negSucc 1417477674658, Int.ofNat 1317242012187, Int.negSucc 1169767155656, Int.ofNat 981100799192, Int.negSucc 737617244341,
    Int.ofNat 446665297674, Int.negSucc 110956855162, Int.negSucc 254891966737, Int.ofNat 620311715210, Int.negSucc 962499409494, Int.ofNat 1219848855995, Int.negSucc 1376965245638, Int.ofNat 1358560319363,
    Int.negSucc 1194753276735, Int.ofNat 833784673031, Int.negSucc 391010311191, Int.negSucc 136909697536, Int.ofNat 562564836958, Int.negSucc 876006665399, Int.ofNat 920787675523, Int.negSucc 758073052680,
    Int.ofNat 385042954816, Int.ofNat 48988996748, Int.negSucc 408300008731, Int.ofNat 597206854488, Int.negSucc 519732114620, Int.ofNat 285441434308, Int.ofNat 57543490041, Int.negSucc 296317081896,
    Int.ofNat 384373775334, Int.negSucc 266807849249, Int.ofNat 48140467940, Int.ofNat 164939704530, Int.negSucc 253784324649, Int.ofNat 196064721555, Int.negSucc 50548957901, Int.negSucc 115569708881,
    Int.ofNat 155698601311, Int.negSucc 135927461746, Int.ofNat 10002251195, Int.ofNat 85996577230, Int.negSucc 104388914267, Int.ofNat 71023537853, Int.ofNat 27197903075, Int.negSucc 75173247588,
    Int.ofNat 74845469615, Int.ofNat 4431025446, Int.negSucc 51083369662, Int.ofNat 32404137263, Int.negSucc 16340033820, Int.negSucc 45594281922, Int.ofNat 8928061308, Int.ofNat 16864036323,
    Int.ofNat 4634008361, Int.ofNat 3754599925, Int.negSucc 24015587389, Int.negSucc 11789568618, Int.ofNat 24897600165, Int.ofNat 18289884696, Int.ofNat 8121148092, Int.ofNat 4263257991,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 159066139696, Int.negSucc 339255505209, Int.ofNat 380990941483, Int.negSucc 464009671724, Int.ofNat 560870542363, Int.negSucc 694280103129, Int.ofNat 824597054736, Int.negSucc 978449802024,
    Int.ofNat 1097783940015, Int.negSucc 1215932524621, Int.ofNat 1254292824758, Int.negSucc 1259788579585, Int.ofNat 1140623494803, Int.negSucc 970181952225, Int.ofNat 662699203591, Int.negSucc 331094494718,
    Int.negSucc 82059131429, Int.ofNat 429856258132, Int.negSucc 738336581361, Int.ofNat 872542046674, Int.negSucc 859644195256, Int.ofNat 652426776518, Int.negSucc 320292034319, Int.negSucc 60723626922,
    Int.ofNat 398669414571, Int.negSucc 573060573236, Int.ofNat 568620475632, Int.negSucc 359244786503, Int.ofNat 65953408715, Int.ofNat 231655491683, Int.negSucc 383591746711, Int.ofNat 375259377363,
    Int.negSucc 185112343466, Int.negSucc 41550785245, Int.ofNat 236934438053, Int.negSucc 280749032375, Int.ofNat 174667429579, Int.negSucc 16015244756, Int.negSucc 160473758862, Int.ofNat 182152741609,
    Int.negSucc 129525480751, Int.negSucc 6383932584, Int.ofNat 112366963795, Int.negSucc 121137692695, Int.ofNat 56749541985, Int.ofNat 42376954287, Int.negSucc 76744779695, Int.ofNat 71764139832,
    Int.ofNat 14676118641, Int.negSucc 48892962413, Int.ofNat 13437846258, Int.negSucc 12590333602, Int.negSucc 18200062063, Int.negSucc 5392457536, Int.negSucc 12463446725, Int.ofNat 21218367101,
    Int.ofNat 25660986600, Int.negSucc 34425414361, Int.negSucc 23184504975, Int.ofNat 23892409277, Int.ofNat 19239504118, Int.ofNat 11809037754, Int.ofNat 6550859840, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 570755200696, Int.ofNat 1122301760825, Int.negSucc 1140563639759, Int.ofNat 1116541563399, Int.negSucc 1123505413580, Int.ofNat 1077235528837, Int.negSucc 1049866749832, Int.ofNat 954136715903,
    Int.negSucc 863190682838, Int.ofNat 691981057643, Int.negSucc 517957735475, Int.ofNat 268036137636, Int.negSucc 27155423159, Int.negSucc 254881916714, Int.ofNat 487675499834, Int.negSucc 695582066661,
    Int.ofNat 797792426160, Int.negSucc 808190069474, Int.ofNat 684821504499, Int.negSucc 461475366203, Int.ofNat 158810101742, Int.ofNat 154396118504, Int.negSucc 413617771301, Int.ofNat 553319492455,
    Int.negSucc 534659718535, Int.ofNat 372268710748, Int.negSucc 102340733552, Int.negSucc 157251657745, Int.ofNat 360008741919, Int.negSucc 379287603367, Int.ofNat 285291186121, Int.negSucc 53622164588,
    Int.negSucc 148482179681, Int.ofNat 272816384342, Int.negSucc 264036719856, Int.ofNat 110194441131, Int.ofNat 41885093847, Int.negSucc 183616391165, Int.ofNat 179447856392, Int.negSucc 96024247926,
    Int.negSucc 33297383758, Int.ofNat 111808074192, Int.negSucc 112712273238, Int.ofNat 40457592676, Int.ofNat 47752687191, Int.negSucc 55367357983, Int.ofNat 59848638945, Int.ofNat 1383306969,
    Int.negSucc 30478873700, Int.ofNat 6043355945, Int.negSucc 23029102606, Int.ofNat 7880005597, Int.negSucc 10225164558, Int.negSucc 42926805223, Int.ofNat 31118062139, Int.ofNat 46525929670,
    Int.negSucc 39126711545, Int.negSucc 31295283950, Int.ofNat 19233292593, Int.ofNat 17393695233, Int.ofNat 16497966427, Int.ofNat 9670316907, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 183024508225, Int.negSucc 367751510288, Int.ofNat 327221190290, Int.negSucc 289487047124, Int.ofNat 208979666053, Int.negSucc 130705145193, Int.ofNat 11013699800, Int.ofNat 103283272618,
    Int.negSucc 251315153212, Int.ofNat 381920002391, Int.negSucc 527808879886, Int.ofNat 632019653788, Int.negSucc 722597380673, Int.ofNat 739753795256, Int.negSucc 715385887587, Int.ofNat 597051426142,
    Int.negSucc 434340537878, Int.ofNat 196648882968, Int.ofNat 41696284844, Int.negSucc 282793015765, Int.ofNat 447791502496, Int.negSucc 524327808125, Int.ofNat 482907135814, Int.negSucc 322047749177,
    Int.ofNat 111203371506, Int.ofNat 143260866473, Int.negSucc 296279144073, Int.ofNat 385362880440, Int.negSucc 297454240742, Int.ofNat 147456121511, Int.ofNat 62561844513, Int.negSucc 220608848405,
    Int.ofNat 262558595484, Int.negSucc 210886586271, Int.ofNat 50214754275, Int.ofNat 85642301180, Int.negSucc 178601748046, Int.ofNat 155881349744, Int.negSucc 75235264115, Int.negSucc 44877620988,
    Int.ofNat 94835967598, Int.negSucc 97452759030, Int.ofNat 48311837010, Int.ofNat 35567430573, Int.negSucc 38851089081, Int.ofNat 58966843197, Int.negSucc 28919344579, Int.negSucc 9604196100,
    Int.ofNat 21210898683, Int.negSucc 44851808006, Int.ofNat 16767986519, Int.negSucc 2454064035, Int.negSucc 61630061274, Int.ofNat 30700503568, Int.ofNat 58438481063, Int.negSucc 36219313077,
    Int.negSucc 32462729906, Int.ofNat 10539820872, Int.ofNat 11727750442, Int.ofNat 22150332231, Int.ofNat 13718356543, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 267207964649, Int.negSucc 556690422685, Int.ofNat 553192386664, Int.negSucc 592788758234, Int.ofNat 601968496550, Int.negSucc 649468349900, Int.ofNat 656938048168, Int.negSucc 693939726142,
    Int.ofNat 676922809494, Int.negSucc 677253015048, Int.ofNat 609023736421, Int.negSucc 546661679203, Int.ofNat 409855292596, Int.negSucc 276554898455, Int.ofNat 84973954734, Int.ofNat 87735455318,
    Int.negSucc 271654327448, Int.ofNat 406010147614, Int.negSucc 484815134242, Int.ofNat 492902110897, Int.negSucc 398748760935, Int.ofNat 261542742741, Int.negSucc 41481288772, Int.negSucc 133636001708,
    Int.ofNat 308421110888, Int.negSucc 351225362233, Int.ofNat 326202545835, Int.negSucc 184607523958, Int.ofNat 8012324666, Int.ofNat 155345783805, Int.negSucc 257028245687, Int.ofNat 244870978275,
    Int.negSucc 154030592035, Int.ofNat 5522987132, Int.ofNat 114261738055, Int.negSucc 183283361822, Int.ofNat 140173777832, Int.negSucc 73644666645, Int.negSucc 46719155904, Int.ofNat 98131892643,
    Int.negSucc 98581924181, Int.ofNat 70461992474, Int.ofNat 22514003748, Int.negSucc 50731329104, Int.ofNat 75815264630, Int.negSucc 50735947421, Int.negSucc 3241336177, Int.ofNat 50030481535,
    Int.negSucc 65980747049, Int.ofNat 4307494163, Int.ofNat 13341512413, Int.negSucc 60886592454, Int.ofNat 20860017109, Int.ofNat 55687779455, Int.negSucc 25976030158, Int.negSucc 24051571759,
    Int.negSucc 1794601185, Int.ofNat 1628810456, Int.ofNat 28586729189, Int.ofNat 18706849831, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 265034139816, Int.ofNat 505361187126, Int.negSucc 514110595739, Int.ofNat 472948445377, Int.negSucc 461404102487, Int.ofNat 399211298649, Int.negSucc 359821321724, Int.ofNat 271239477726,
    Int.negSucc 197807634224, Int.ofNat 83088785272, Int.ofNat 21358294108, Int.negSucc 147614706630, Int.ofNat 261848570028, Int.negSucc 364299941381, Int.ofNat 445969543350, Int.negSucc 474262825364,
    Int.ofNat 474064121304, Int.negSucc 390246259735, Int.ofNat 288056738334, Int.negSucc 109741675435, Int.negSucc 46075985161, Int.ofNat 223014898692, Int.negSucc 320146606257, Int.ofNat 369788115385,
    Int.negSucc 315245795880, Int.ofNat 198602852960, Int.negSucc 29637532646, Int.negSucc 131254561885, Int.ofNat 247680088053, Int.negSucc 273769492221, Int.ofNat 214593450964, Int.negSucc 88851915148,
    Int.negSucc 62891439687, Int.ofNat 153699599186, Int.negSucc 208505759269, Int.ofNat 132058510704, Int.negSucc 52899902408, Int.negSucc 66315135393, Int.ofNat 131697168859, Int.negSucc 112690796863,
    Int.ofNat 71781849433, Int.ofNat 30963446333, Int.negSucc 83462645683, Int.ofNat 96613379764, Int.negSucc 44050886968, Int.negSucc 16987647888, Int.ofNat 70838044504, Int.negSucc 73792060874,
    Int.negSucc 18681076530, Int.ofNat 27450966271, Int.negSucc 43119128373, Int.ofNat 6993615601, Int.ofNat 37824516959, Int.negSucc 11150134956, Int.negSucc 5681542779, Int.negSucc 16485563266,
    Int.negSucc 12795905591, Int.ofNat 35470671242, Int.ofNat 24526758668, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70873737813, Int.ofNat 146372146907, Int.negSucc 161338640495, Int.ofNat 185893755220, Int.negSucc 217534717293, Int.ofNat 259225399666, Int.negSucc 300796286640, Int.ofNat 351528756002,
    Int.negSucc 390193116639, Int.ofNat 434160359460, Int.negSucc 449847971798, Int.ofNat 463848266663, Int.negSucc 432882964810, Int.ofNat 393568598197, Int.negSucc 300630046285, Int.ofNat 200969756680,
    Int.negSucc 58004921277, Int.negSucc 73060739007, Int.ofNat 213655625964, Int.negSucc 307376470421, Int.ofNat 368106065977, Int.negSucc 350635698189, Int.ofNat 284775927333, Int.negSucc 146078663104,
    Int.ofNat 718645067, Int.ofNat 161671511666, Int.negSucc 254751127658, Int.ofNat 296215786569, Int.negSucc 242131153566, Int.ofNat 120817706546, Int.ofNat 11947970499, Int.negSucc 161398635624,
    Int.ofNat 198563491994, Int.negSucc 208730183061, Int.ofNat 98729001225, Int.ofNat 11832000728, Int.negSucc 110513033882, Int.ofNat 160788933767, Int.negSucc 112111785732, Int.ofNat 35227586026,
    Int.ofNat 62829039555, Int.negSucc 105960809025, Int.ofNat 100789456008, Int.negSucc 14158484379, Int.negSucc 40336108065, Int.ofNat 67913862413, Int.negSucc 64652736919, Int.negSucc 34035542350,
    Int.ofNat 31132287154, Int.negSucc 20207709099, Int.negSucc 3372078546, Int.ofNat 10747405109, Int.ofNat 3646132872, Int.ofNat 20074816329, Int.negSucc 31472609723, Int.negSucc 30519724795,
    Int.ofNat 42322143060, Int.ofNat 30925043538, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 210972520836, Int.negSucc 419981520977, Int.ofNat 419652341555, Int.negSucc 414273898060, Int.ofNat 408535944026, Int.negSucc 394548489779, Int.ofNat 376551206844, Int.negSucc 345719276203,
    Int.ofNat 306750267611, Int.negSucc 250654175082, Int.ofNat 184566243334, Int.negSucc 100271675057, Int.ofNat 10898523251, Int.ofNat 91236861095, Int.negSucc 182217467918, Int.ofNat 273187007163,
    Int.negSucc 325380181094, Int.ofNat 363493687706, Int.negSucc 333994511561, Int.ofNat 289360514478, Int.negSucc 168050666931, Int.ofNat 57430263232, Int.ofNat 100120379237, Int.negSucc 200995878949,
    Int.ofNat 286984652438, Int.negSucc 290701110751, Int.ofNat 228798507280, Int.negSucc 127446328414, Int.negSucc 31900708937, Int.ofNat 129962008696, Int.negSucc 228552547087, Int.ofNat 203570116570,
    Int.negSucc 145394777839, Int.ofNat 24173983379, Int.ofNat 89766266978, Int.negSucc 149952684032, Int.ofNat 148429095736, Int.negSucc 78312840718, Int.negSucc 16432555463, Int.ofNat 96392233846,
    Int.negSucc 97444164770, Int.ofNat 81437411479, Int.ofNat 13518058899, Int.negSucc 56250114574, Int.ofNat 45451085764, Int.negSucc 46686263694, Int.negSucc 29702076777, Int.ofNat 22387169584,
    Int.negSucc 7050939533, Int.negSucc 4277134274, Int.negSucc 15100243376, Int.ofNat 13385857020, Int.ofNat 47946996647, Int.negSucc 44281932827, Int.negSucc 49604078917, Int.ofNat 48564440807,
    Int.ofNat 37504840035, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30409461924, Int.ofNat 58178965322, Int.negSucc 46267825136, Int.ofNat 29875094775, Int.negSucc 2524601230, Int.negSucc 26471674273, Int.ofNat 69262160895, Int.negSucc 107583947549,
    Int.ofNat 162654445781, Int.negSucc 202223405397, Int.ofNat 260382702224, Int.negSucc 286160943327, Int.ofNat 330654875470, Int.negSucc 321895074679, Int.ofNat 331557711236, Int.negSucc 270094555529,
    Int.ofNat 230165915186, Int.negSucc 116548746435, Int.ofNat 35093035123, Int.ofNat 95414425320, Int.negSucc 177644591673, Int.ofNat 258148693684, Int.negSucc 283366392387, Int.ofNat 254692913948,
    Int.negSucc 194805483202, Int.ofNat 66866249053, Int.ofNat 32525177800, Int.negSucc 159212550100, Int.ofNat 199760244760, Int.negSucc 212165531003, Int.ofNat 142588820083, Int.negSucc 45464387283,
    Int.negSucc 61672598243, Int.ofNat 130810724283, Int.negSucc 152082620576, Int.ofNat 100967338155, Int.negSucc 23998386411, Int.negSucc 47531293175, Int.ofNat 109300219053, Int.negSucc 69298800908,
    Int.ofNat 51368742048, Int.ofNat 18768350624, Int.negSucc 56281292452, Int.ofNat 24122274354, Int.negSucc 33384520671, Int.negSucc 9077963821, Int.ofNat 7516202004, Int.negSucc 12852712547,
    Int.ofNat 5534013500, Int.negSucc 28920765912, Int.ofNat 14397472995, Int.ofNat 71260114405, Int.negSucc 52565977323, Int.negSucc 67462534140, Int.ofNat 53600360050, Int.ofNat 43755646708,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 132310499571, Int.ofNat 288009690724, Int.negSucc 268886098925, Int.ofNat 296641599534, Int.negSucc 279035237844, Int.ofNat 308359675918, Int.negSucc 286947344982, Int.ofNat 311817727398,
    Int.negSucc 279086437271, Int.ofNat 290592221008, Int.negSucc 238554370222, Int.ofNat 227121700243, Int.negSucc 151456431063, Int.ofNat 111984395764, Int.negSucc 18570738109, Int.negSucc 42297835411,
    Int.ofNat 131555509959, Int.negSucc 190578159871, Int.ofNat 239784715172, Int.negSucc 262773572959, Int.ofNat 239499571200, Int.negSucc 202880360344, Int.ofNat 108316441262, Int.negSucc 27390660366,
    Int.negSucc 84469516767, Int.ofNat 149375520970, Int.negSucc 198130305406, Int.ofNat 183866829952, Int.negSucc 136272721582, Int.ofNat 45662224628, Int.ofNat 33961211865, Int.negSucc 115740124084,
    Int.ofNat 126783103597, Int.negSucc 117425469728, Int.ofNat 55986045405, Int.ofNat 22665254536, Int.negSucc 50803855366, Int.ofNat 100721782625, Int.negSucc 50403425566, Int.ofNat 29018121097,
    Int.ofNat 6528155870, Int.negSucc 47371680185, Int.ofNat 22883627884, Int.negSucc 33003179082, Int.ofNat 10987886610, Int.negSucc 2742493141, Int.negSucc 35398973791, Int.ofNat 21746765852,
    Int.negSucc 24299018995, Int.ofNat 5759508132, Int.ofNat 83914297213, Int.negSucc 54674935311, Int.negSucc 81350865275, Int.ofNat 56904782117, Int.ofNat 49113480999, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 95454867703, Int.negSucc 168879597150, Int.ofNat 183091396878, Int.negSucc 153684181932, Int.ofNat 158290825950, Int.negSucc 120930416360, Int.ofNat 113255964089, Int.negSucc 67444384323,
    Int.ofNat 45341800348, Int.ofNat 7429279483, Int.negSucc 43096522184, Int.ofNat 96905609817, Int.negSucc 139260239659, Int.ofNat 182011733532, Int.negSucc 216515366487, Int.ofNat 231365783118,
    Int.negSucc 238775882801, Int.ofNat 211416702485, Int.negSucc 178004737341, Int.ofNat 109340700717, Int.negSucc 41904893564, Int.negSucc 41778114221, Int.ofNat 107714694295, Int.negSucc 161571444576,
    Int.ofNat 176623491555, Int.negSucc 168603522366, Int.ofNat 109733775049, Int.negSucc 56376819978, Int.negSucc 38374098125, Int.ofNat 76882605522, Int.negSucc 127587101728, Int.ofNat 110277092037,
    Int.negSucc 72123831950, Int.ofNat 31491054972, Int.ofNat 49701848154, Int.negSucc 51600363255, Int.ofNat 87816471044, Int.negSucc 53086052138, Int.ofNat 19541428392, Int.ofNat 1224023561,
    Int.negSucc 44319993390, Int.ofNat 41892745134, Int.negSucc 42080625834, Int.ofNat 12325623525, Int.negSucc 64877187, Int.negSucc 61966071976, Int.ofNat 36425365753, Int.negSucc 2192039741,
    Int.negSucc 10272421726, Int.ofNat 82355350506, Int.negSucc 50086554804, Int.negSucc 88968679582, Int.ofNat 58114162650, Int.ofNat 53042559479, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50457844739, Int.negSucc 100475239760, Int.ofNat 108317240564, Int.negSucc 115444955498, Int.ofNat 129494723126, Int.negSucc 143082795293, Int.ofNat 160845216557, Int.negSucc 177800698221,
    Int.ofNat 194898796273, Int.negSucc 209362851239, Int.ofNat 219196220174, Int.negSucc 222555242894, Int.ofNat 217107893539, Int.negSucc 200066077082, Int.ofNat 172829571819, Int.negSucc 130515553589,
    Int.ofNat 81554302227, Int.negSucc 20700631183, Int.negSucc 38535697541, Int.ofNat 95048563315, Int.negSucc 142410674843, Int.ofNat 161439076215, Int.negSucc 175049094488, Int.ofNat 133949590076,
    Int.negSucc 110237039841, Int.ofNat 22939536325, Int.ofNat 14117353659, Int.negSucc 91953633416, Int.ofNat 107485352203, Int.negSucc 115717410121, Int.ofNat 98397074072, Int.negSucc 31727967167,
    Int.ofNat 6626341558, Int.ofNat 68739033339, Int.negSucc 70983960353, Int.ofNat 82354534588, Int.negSucc 58521100198, Int.ofNat 10852726515, Int.ofNat 21214431449, Int.negSucc 55123842916,
    Int.ofNat 61508722782, Int.negSucc 48109117584, Int.negSucc 11160699913, Int.ofNat 16047602146, Int.negSucc 76431633123, Int.ofNat 41801981084, Int.ofNat 29348892173, Int.negSucc 29007250868,
    Int.ofNat 66780096746, Int.negSucc 39555025137, Int.negSucc 89004420854, Int.ofNat 57091983100, Int.ofNat 55122659850, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 105852264528, Int.ofNat 220970614339, Int.negSucc 210924029238, Int.ofNat 219195049574, Int.negSucc 207018442631, Int.ofNat 212478666618, Int.negSucc 195494473011, Int.ofNat 194907118130,
    Int.negSucc 169782298152, Int.ofNat 159145167303, Int.negSucc 123385136679, Int.ofNat 99412808823, Int.negSucc 53888566451, Int.ofNat 16407791571, Int.ofNat 31647196758, Int.negSucc 77124172306,
    Int.ofNat 112646378420, Int.negSucc 154120397659, Int.ofNat 157588298707, Int.negSucc 180080467569, Int.ofNat 138143174317, Int.negSucc 132233591172, Int.ofNat 52597989903, Int.negSucc 23760444610,
    Int.negSucc 57406349465, Int.ofNat 87684343488, Int.negSucc 120898610053, Int.ofNat 128447727244, Int.negSucc 89150346565, Int.ofNat 67837105061, Int.ofNat 12015862807, Int.negSucc 41176527277,
    Int.ofNat 91328216766, Int.negSucc 94735932824, Int.ofNat 75702755522, Int.negSucc 37967850944, Int.negSucc 11796291679, Int.ofNat 58735194371, Int.negSucc 72635754806, Int.ofNat 58251278638,
    Int.negSucc 39170147270, Int.negSucc 48577403445, Int.ofNat 37724417804, Int.negSucc 68319856024, Int.ofNat 33954581378, Int.ofNat 58620120193, Int.negSucc 44935275902, Int.ofNat 41093135879,
    Int.negSucc 24927840048, Int.negSucc 81458403706, Int.ofNat 53953961907, Int.ofNat 55122659850, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39765309538, Int.negSucc 70699355729, Int.ofNat 72664666691, Int.negSucc 58006424522, Int.ofNat 51750364426, Int.negSucc 32257973373, Int.ofNat 16349542377, Int.ofNat 6303514734,
    Int.negSucc 32578998805, Int.ofNat 54989631887, Int.negSucc 90351098558, Int.ofNat 106420297543, Int.negSucc 146207402605, Int.ofNat 147133003775, Int.negSucc 182736516518, Int.ofNat 159235539204,
    Int.negSucc 179695154388, Int.ofNat 127323157626, Int.negSucc 124052892239, Int.ofNat 50382333731, Int.negSucc 23976368558, Int.negSucc 47343511608, Int.ofNat 82594251776, Int.negSucc 118418781145,
    Int.ofNat 138647210182, Int.negSucc 116808649656, Int.ofNat 104044779762, Int.negSucc 36919878636, Int.negSucc 1914335423, Int.ofNat 65723715218, Int.negSucc 94648375652, Int.ofNat 106904999100,
    Int.negSucc 87087921959, Int.ofNat 49453890692, Int.ofNat 13599455371, Int.negSucc 48116340036, Int.ofNat 84852002396, Int.negSucc 79855517150, Int.ofNat 24156443843, Int.negSucc 13121568125,
    Int.negSucc 78916069352, Int.ofNat 53243127497, Int.negSucc 38444308624, Int.ofNat 14544505865, Int.ofNat 75190545618, Int.negSucc 53567444485, Int.ofNat 11628490731, Int.negSucc 8688320759,
    Int.negSucc 67641977126, Int.ofNat 49046625157, Int.ofNat 53042559479, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 120590445443, Int.negSucc 253617665537, Int.ofNat 243461239628, Int.negSucc 259291583925, Int.ofNat 248476836062, Int.negSucc 266870697501, Int.ofNat 250739470534, Int.negSucc 268776668402,
    Int.ofNat 241365762198, Int.negSucc 254154227365, Int.ofNat 209480145659, Int.negSucc 211092210217, Int.ofNat 145872132458, Int.negSucc 131668507791, Int.ofNat 49459433342, Int.negSucc 19800884950,
    Int.negSucc 64975404136, Int.ofNat 101055394701, Int.negSucc 162905171935, Int.ofNat 187375517587, Int.negSucc 198098640506, Int.ofNat 190852787462, Int.negSucc 137810317238, Int.ofNat 91309400963,
    Int.ofNat 3141621632, Int.negSucc 69383772223, Int.ofNat 147530564799, Int.negSucc 188497719520, Int.ofNat 193080474314, Int.negSucc 167510794277, Int.ofNat 98219259312, Int.negSucc 12913630669,
    Int.negSucc 56008665713, Int.ofNat 130433315391, Int.negSucc 121984014696, Int.ofNat 106149920508, Int.negSucc 45800815656, Int.negSucc 48396927577, Int.ofNat 50564600848, Int.negSucc 100550306986,
    Int.ofNat 23827285728, Int.ofNat 43560433412, Int.negSucc 68292018598, Int.ofNat 122996891261, Int.negSucc 53531842445, Int.negSucc 29933351463, Int.ofNat 39319371694, Int.negSucc 87358061239,
    Int.ofNat 42884691468, Int.ofNat 49113480999, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r0_e0_M : List (List Int) := c2_HH_7_r0_e0_p0 ++ c2_HH_7_r0_e0_p1 ++ c2_HH_7_r0_e0_p2 ++ c2_HH_7_r0_e0_p3 ++ c2_HH_7_r0_e0_p4 ++ c2_HH_7_r0_e0_p5 ++ c2_HH_7_r0_e0_p6
private def c2_HH_7_r0_e0 : List (List Int) × Nat := (c2_HH_7_r0_e0_M, 577778518273460690)
private def c2_HH_7_r0 : List (List (List Int) × Nat) := [c2_HH_7_r0_e0]

private def c2_HH_7_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 334076868439745076, Int.ofNat 625865906651299362, Int.negSucc 511195995159427533, Int.ofNat 355905051996450802, Int.negSucc 199158488407186669, Int.ofNat 73662676862035312, Int.ofNat 3901848254038941, Int.negSucc 34780998770267556,
    Int.ofNat 32965366016006098, Int.negSucc 16578721639727689, Int.ofNat 242713851919513, Int.ofNat 8694670425509502, Int.negSucc 9710469319780201, Int.ofNat 6097842107483278, Int.negSucc 1668549901683488, Int.negSucc 1253084264233595,
    Int.ofNat 2190041032659485, Int.negSucc 1810880091465056, Int.ofNat 1017438394117926, Int.negSucc 386527599310155, Int.ofNat 74007160232484, Int.ofNat 11867050783472, Int.negSucc 8707345812469, Int.negSucc 2799155366631,
    Int.ofNat 3279822513945, Int.ofNat 278059576501, Int.negSucc 1425176503316, Int.ofNat 356128173092, Int.ofNat 496107320757, Int.negSucc 345571051465, Int.negSucc 104856991068, Int.ofNat 205371724421,
    Int.negSucc 23862538977, Int.negSucc 95403478479, Int.ofNat 55349537853, Int.ofNat 33970092245, Int.negSucc 41075435689, Int.ofNat 5093514428, Int.ofNat 24239162240, Int.negSucc 10872490355,
    Int.negSucc 6106288909, Int.ofNat 6305806228, Int.negSucc 798231694, Int.negSucc 5941550177, Int.negSucc 4084942713, Int.ofNat 1619869706, Int.negSucc 1655285299, Int.negSucc 4967578889,
    Int.ofNat 3877213415, Int.ofNat 4804437447, Int.negSucc 1134404451, Int.ofNat 4084065863, Int.ofNat 6338752825, Int.negSucc 1965242709, Int.negSucc 3807838523, Int.ofNat 187396813,
    Int.negSucc 3549456978, Int.negSucc 7002677331, Int.negSucc 33503488, Int.ofNat 6167145271, Int.ofNat 3287294674, Int.ofNat 316649818, Int.ofNat 3085819856, Int.ofNat 3565765737,
    Int.negSucc 2413938004, Int.negSucc 7976242301, Int.negSucc 5821447347, Int.ofNat 1910921978, Int.ofNat 7533858657, Int.ofNat 7229007184, Int.ofNat 2763930415, Int.negSucc 1519262985,
    Int.negSucc 3601736905, Int.negSucc 3583898790, Int.negSucc 2521767412, Int.negSucc 1463486399, Int.negSucc 697921918, Int.negSucc 296844286, Int.negSucc 107391469, Int.negSucc 35719876
],
  [
    Int.ofNat 541145214681431369, Int.negSucc 1009908348099181701, Int.ofNat 814259307373234449, Int.negSucc 551178321429382229, Int.ofNat 289046880093046629, Int.negSucc 84110467250003324, Int.negSucc 36269277872677479, Int.ofNat 76461480677540308,
    Int.negSucc 62764894737732224, Int.ofNat 27735613375594052, Int.ofNat 3349747005089939, Int.negSucc 18794190087166279, Int.ofNat 19122661146843244, Int.negSucc 11274001806050264, Int.ofNat 2545363653954064, Int.ofNat 2898142201517529,
    Int.negSucc 4436406277477312, Int.ofNat 3519729524531331, Int.negSucc 1916057497883199, Int.ofNat 697987408270870, Int.negSucc 117685670435209, Int.negSucc 29859088894397, Int.ofNat 16458013501868, Int.ofNat 6372659525005,
    Int.negSucc 6388079853082, Int.negSucc 840552952514, Int.ofNat 2833562136582, Int.negSucc 602210506292, Int.negSucc 1046405162376, Int.ofNat 657808992970, Int.ofNat 241463065311, Int.negSucc 417060683580,
    Int.ofNat 51493012009, Int.ofNat 192709362024, Int.negSucc 94652382245, Int.negSucc 53437928075, Int.ofNat 78282965837, Int.ofNat 12903688535, Int.negSucc 44791925181, Int.ofNat 16253302367,
    Int.ofNat 26131574165, Int.negSucc 26200228249, Int.negSucc 7659609409, Int.ofNat 13651480643, Int.negSucc 14766199054, Int.negSucc 10411222235, Int.ofNat 6685155241, Int.negSucc 5005330890,
    Int.negSucc 1170060812, Int.ofNat 10690110135, Int.ofNat 3152891726, Int.ofNat 4568028939, Int.ofNat 11151416333, Int.negSucc 1230746283, Int.negSucc 7617205480, Int.negSucc 1421711108,
    Int.negSucc 6693400012, Int.negSucc 12864521580, Int.negSucc 570474478, Int.ofNat 11837921457, Int.ofNat 6961466862, Int.ofNat 1015951265, Int.ofNat 5597510661, Int.ofNat 7233699364,
    Int.negSucc 4721518224, Int.negSucc 16102184608, Int.negSucc 11609408643, Int.ofNat 3940248299, Int.ofNat 15232779087, Int.ofNat 14217658960, Int.ofNat 5622697277, Int.negSucc 3132806011,
    Int.negSucc 7252769258, Int.negSucc 7093669403, Int.negSucc 5089012427, Int.negSucc 2875458015, Int.negSucc 1409241866, Int.negSucc 580300615, Int.negSucc 216887959, Int.negSucc 69514242
],
  [
    Int.negSucc 221187558777160902, Int.ofNat 401754085883216904, Int.negSucc 293701108994207035, Int.ofNat 153643481304615816, Int.negSucc 23661862157476141, Int.negSucc 64025244126709264, Int.ofNat 97475571028026718, Int.negSucc 85436036005398514,
    Int.ofNat 49198695923890666, Int.negSucc 11193600189031211, Int.negSucc 13875211401760477, Int.ofNat 22066813089828644, Int.negSucc 17734769206370030, Int.ofNat 8408112382507189, Int.negSucc 262375463469168, Int.negSucc 3951549977237103,
    Int.ofNat 4527504959099628, Int.negSucc 3187295310208268, Int.ofNat 1563088498411923, Int.negSucc 484444350058895, Int.ofNat 35390205739080, Int.ofNat 44387262517616, Int.negSucc 12787604845892, Int.negSucc 8627290009902,
    Int.ofNat 5702109409504, Int.ofNat 1670250433557, Int.negSucc 2838024248968, Int.ofNat 282534040774, Int.ofNat 1132337407503, Int.negSucc 560877789860, Int.negSucc 318101478966, Int.ofNat 393261867850,
    Int.ofNat 9184000077, Int.negSucc 204464985509, Int.ofNat 88609613305, Int.ofNat 83332202870, Int.negSucc 76860971689, Int.ofNat 3813237, Int.ofNat 49494935987, Int.negSucc 16551701197,
    Int.negSucc 15194169179, Int.ofNat 10704332418, Int.ofNat 884444482, Int.negSucc 12060769128, Int.negSucc 9607345552, Int.ofNat 4085148162, Int.negSucc 2789121035, Int.negSucc 10504847769,
    Int.ofNat 8001236193, Int.ofNat 9989877768, Int.negSucc 2484877287, Int.ofNat 8188734367, Int.ofNat 12687141550, Int.negSucc 4255845058, Int.negSucc 7702477207, Int.ofNat 398990860,
    Int.negSucc 7250797396, Int.negSucc 13913881958, Int.ofNat 330669589, Int.ofNat 12477041159, Int.ofNat 6408873524, Int.ofNat 595185493, Int.ofNat 6267402040, Int.ofNat 6978538743,
    Int.negSucc 5196434632, Int.negSucc 16059573250, Int.negSucc 11335159281, Int.ofNat 4224437440, Int.ofNat 15213579829, Int.ofNat 14317720063, Int.ofNat 5282083836, Int.negSucc 3221900596,
    Int.negSucc 7256146798, Int.negSucc 7138104777, Int.negSucc 4986837555, Int.negSucc 2877481463, Int.negSucc 1366146065, Int.negSucc 578056796, Int.negSucc 208381350, Int.negSucc 68931801
],
  [
    Int.negSucc 142317892287128513, Int.ofNat 286091405000544430, Int.negSucc 286597480819315213, Int.ofNat 277027548095634452, Int.negSucc 248859778637344379, Int.ofNat 199922590512078279, Int.negSucc 136646548331970938, Int.ofNat 71645429812059685,
    Int.negSucc 18191945198472955, Int.negSucc 15252865490047162, Int.ofNat 27688510094347401, Int.negSucc 24524268999960342, Int.ofNat 14021816536822507, Int.negSucc 3454339109844544, Int.negSucc 3177859763031807, Int.ofNat 5301499734801202,
    Int.negSucc 4440531421190064, Int.ofNat 2562132335217539, Int.negSucc 993794048034375, Int.ofNat 168161039813744, Int.ofNat 74263186177157, Int.negSucc 57394794214348, Int.ofNat 4601669559979, Int.ofNat 11813340661045,
    Int.negSucc 4243351679261, Int.negSucc 2979500272085, Int.ofNat 2661112256674, Int.ofNat 268663094280, Int.negSucc 1276893481645, Int.ofNat 377499277851, Int.ofNat 445264527911, Int.negSucc 367906314292,
    Int.negSucc 61452958524, Int.ofNat 213587900869, Int.negSucc 47169050280, Int.negSucc 83013139452, Int.ofNat 66049033677, Int.ofNat 33331977749, Int.negSucc 47115550985, Int.ofNat 6083937841,
    Int.ofNat 31157368046, Int.negSucc 23116464284, Int.negSucc 11766595962, Int.ofNat 13097164065, Int.negSucc 12227880931, Int.negSucc 10802082684, Int.ofNat 5212184205, Int.negSucc 3746894693,
    Int.negSucc 135949828, Int.ofNat 9667100314, Int.ofNat 3260891507, Int.ofNat 5439897995, Int.ofNat 10423823930, Int.negSucc 2059516006, Int.negSucc 7271803324, Int.negSucc 1421271261,
    Int.negSucc 7308277616, Int.negSucc 12556969705, Int.ofNat 396896701, Int.ofNat 12004232058, Int.ofNat 6533089904, Int.ofNat 1047107795, Int.ofNat 5810620264, Int.ofNat 6840795110,
    Int.negSucc 5432871101, Int.negSucc 16278421712, Int.negSucc 10995143570, Int.ofNat 4726404327, Int.ofNat 15532208454, Int.ofNat 13926149093, Int.ofNat 5116776244, Int.negSucc 3479215778,
    Int.negSucc 7363271443, Int.negSucc 7030102923, Int.negSucc 4972981725, Int.negSucc 2780121691, Int.negSucc 1348172873, Int.negSucc 550824677, Int.negSucc 203707818, Int.negSucc 64856374
],
  [
    Int.ofNat 392334597840369987, Int.negSucc 753418443636627199, Int.ofNat 664972663099222129, Int.negSucc 534232369698862789, Int.ofNat 382722657631527423, Int.negSucc 234060231007391543, Int.ofNat 108766269040859572, Int.negSucc 19828336935652767,
    Int.negSucc 29543096789376114, Int.ofNat 45177980215013367, Int.negSucc 38596494567097225, Int.ofNat 22476316363103696, Int.negSucc 6748839691920814, Int.negSucc 3359728118045946, Int.ofNat 7079683169148039, Int.negSucc 6372294591191725,
    Int.ofNat 3894554169605766, Int.negSucc 1593078530780650, Int.ofNat 258989814037220, Int.ofNat 189830999670508, Int.negSucc 175228237050078, Int.ofNat 56359926073106, Int.ofNat 9242283958454, Int.negSucc 14802335089488,
    Int.ofNat 1520971931973, Int.ofNat 4572306636539, Int.negSucc 2219230635495, Int.negSucc 1024697385606, Int.ofNat 1348251901903, Int.negSucc 93044172957, Int.negSucc 589485698595, Int.ofNat 289282193185,
    Int.ofNat 176137783339, Int.negSucc 221205304771, Int.ofNat 14696664490, Int.ofNat 121118892844, Int.negSucc 54014481773, Int.negSucc 29243460598, Int.ofNat 48514675631, Int.negSucc 13039981,
    Int.negSucc 22458602432, Int.ofNat 3825025956, Int.ofNat 7898321794, Int.negSucc 11793357897, Int.negSucc 13951369804, Int.ofNat 6177752724, Int.negSucc 1019829215, Int.negSucc 11988862240,
    Int.ofNat 8511931575, Int.ofNat 11076178444, Int.negSucc 2967076121, Int.ofNat 8176154498, Int.ofNat 12598537118, Int.negSucc 5147304161, Int.negSucc 7914401310, Int.ofNat 404110697,
    Int.negSucc 7686913839, Int.negSucc 13547711653, Int.ofNat 1512190307, Int.ofNat 12829764062, Int.ofNat 5908744604, Int.ofNat 514334700, Int.ofNat 6531036026, Int.ofNat 6475604867,
    Int.negSucc 6290003306, Int.negSucc 16320071754, Int.negSucc 10369071099, Int.ofNat 5418253759, Int.ofNat 15603742545, Int.ofNat 13861502035, Int.ofNat 4542846582, Int.negSucc 3755186905,
    Int.negSucc 7397307845, Int.negSucc 7039610050, Int.negSucc 4815563551, Int.negSucc 2731218762, Int.negSucc 1279628048, Int.negSucc 533044098, Int.negSucc 190112797, Int.negSucc 61851582
],
  [
    Int.negSucc 443394582775880018, Int.ofNat 838857879122682933, Int.negSucc 706369924973243328, Int.ofNat 519645191440935771, Int.negSucc 318581603853786973, Int.ofNat 140886480924242084, Int.negSucc 12169721518361010, Int.negSucc 58910501098283557,
    Int.ofNat 79454221908433447, Int.negSucc 66458454594421168, Int.ofNat 39204680631746678, Int.negSucc 12942418885887007, Int.negSucc 4217476529753092, Int.ofNat 10986059983449795, Int.negSucc 10345000872537401, Int.ofNat 6492178461153965,
    Int.negSucc 2656496537765698, Int.ofNat 304130436288077, Int.ofNat 539560473087449, Int.negSucc 507955140811103, Int.ofNat 228958277164157, Int.negSucc 32080335302775, Int.negSucc 27309811792648, Int.ofNat 15540707366245,
    Int.ofNat 2741432746764, Int.negSucc 6077239873685, Int.ofNat 1215830436355, Int.ofNat 1944835306229, Int.negSucc 1318667317817, Int.negSucc 305657510892, Int.ofNat 730676102421, Int.negSucc 173130431988,
    Int.negSucc 271827024895, Int.ofNat 206733135957, Int.ofNat 59638572281, Int.negSucc 124146102666, Int.ofNat 28782501185, Int.ofNat 70317538549, Int.negSucc 43723290017, Int.negSucc 15539865740,
    Int.ofNat 37441539436, Int.negSucc 14628945795, Int.negSucc 18915346193, Int.ofNat 10267635905, Int.negSucc 6928014415, Int.negSucc 10682735397, Int.ofNat 1775007628, Int.negSucc 1476443288,
    Int.ofNat 2314879652, Int.ofNat 7548118907, Int.ofNat 3283999853, Int.ofNat 7259417688, Int.ofNat 8942887567, Int.negSucc 3770999293, Int.negSucc 6522220632, Int.negSucc 1407036757,
    Int.negSucc 8515563113, Int.negSucc 11845844056, Int.ofNat 2336234295, Int.ofNat 12232105051, Int.ofNat 5641695568, Int.ofNat 1155278552, Int.ofNat 6214627012, Int.ofNat 5969249948,
    Int.negSucc 6842690187, Int.negSucc 16502844499, Int.negSucc 9677879030, Int.ofNat 6262718938, Int.ofNat 16033453546, Int.ofNat 13278956336, Int.ofNat 4100382434, Int.negSucc 4138336054,
    Int.negSucc 7548831090, Int.negSucc 6886278458, Int.negSucc 4738283852, Int.negSucc 2593993789, Int.negSucc 1231408425, Int.negSucc 495363266, Int.negSucc 179310997, Int.negSucc 56336583
],
  [
    Int.ofNat 314722223316032315, Int.negSucc 582759072032218991, Int.ofNat 455886155114555377, Int.negSucc 283523376272946104, Int.ofNat 109435521091532921, Int.ofNat 28296304228555097, Int.negSucc 108391592759406609, Int.ofNat 129986960127556145,
    Int.negSucc 108472860086885925, Int.ofNat 66532742542355823, Int.negSucc 24813542834948906, Int.negSucc 4104622691285039, Int.ofNat 16995681689035775, Int.negSucc 17437017786224846, Int.ofNat 11675325096281325, Int.negSucc 5124597383544262,
    Int.ofNat 686104288183769, Int.ofNat 1151373309231944, Int.negSucc 1247908311042471, Int.ofNat 699301531411059, Int.negSucc 207181547424190, Int.negSucc 15821055253477, Int.ofNat 44437377698643, Int.negSucc 11697374353078,
    Int.negSucc 8446469088282, Int.ofNat 6855077375545, Int.ofNat 431491146864, Int.negSucc 2867704372105, Int.ofNat 1007597264333, Int.ofNat 813659088888, Int.negSucc 810159220710, Int.negSucc 25433957443,
    Int.ofNat 409878065765, Int.negSucc 168760532995, Int.negSucc 120296335686, Int.ofNat 151072717047, Int.ofNat 3132461467, Int.negSucc 69673542344, Int.ofNat 33873647192, Int.ofNat 28638177512,
    Int.negSucc 28318280884, Int.negSucc 10688603290, Int.ofNat 17488127706, Int.negSucc 8815575880, Int.negSucc 20882802137, Int.ofNat 8080911081, Int.ofNat 2433388833, Int.negSucc 13581983548,
    Int.ofNat 8630737411, Int.ofNat 12611031241, Int.negSucc 3198830051, Int.ofNat 7938010608, Int.ofNat 12038071983, Int.negSucc 6347697563, Int.negSucc 8092909560, Int.ofNat 184829058,
    Int.negSucc 8345491035, Int.negSucc 12632379462, Int.ofNat 3428027227, Int.ofNat 13161593281, Int.ofNat 5076684822, Int.ofNat 493122352, Int.ofNat 6881346035, Int.ofNat 5493070328,
    Int.negSucc 8055490415, Int.negSucc 16545623373, Int.negSucc 8628633257, Int.ofNat 7347408347, Int.ofNat 16094073473, Int.ofNat 12990127914, Int.ofNat 3311328661, Int.negSucc 4585020775,
    Int.negSucc 7577594363, Int.negSucc 6846331550, Int.negSucc 4527573831, Int.negSucc 2495359211, Int.negSucc 1143941086, Int.negSucc 464075245, Int.negSucc 162615546, Int.negSucc 51425255
],
  [
    Int.negSucc 103831106240133425, Int.ofNat 174967429209776777, Int.negSucc 88383857194615792, Int.negSucc 22397519879424836, Int.ofNat 121631263047140943, Int.negSucc 181298507834679127, Int.ofNat 190429250815722632, Int.negSucc 156450526387946381,
    Int.ofNat 99087568070824171, Int.negSucc 40633544071006729, Int.negSucc 2618012480536579, Int.ofNat 24454514988673882, Int.negSucc 27763068759645636, Int.ofNat 20313150150058049, Int.negSucc 10068398747557774, Int.ofNat 2166446032333429,
    Int.ofNat 1750678515529416, Int.negSucc 2484666118499287, Int.ofNat 1690189445214757, Int.negSucc 699389958781401, Int.ofNat 105793643307345, Int.ofNat 75160651739645, Int.negSucc 52534453851979, Int.ofNat 1566966223277,
    Int.ofNat 14517014314546, Int.negSucc 6118278116516, Int.negSucc 2818397942691, Int.ofNat 3561721989232, Int.negSucc 379170788873, Int.negSucc 1368461521507, Int.ofNat 773231524246, Int.ofNat 287722766901,
    Int.negSucc 489437049730, Int.ofNat 82004775652, Int.ofNat 221552625277, Int.negSucc 132940575563, Int.negSucc 49680254581, Int.ofNat 108725056383, Int.negSucc 20009829424, Int.negSucc 47029139098,
    Int.ofNat 36510123242, Int.ofNat 2207057052, Int.negSucc 25821877850, Int.ofNat 2158524079, Int.ofNat 786916180, Int.negSucc 8185328755, Int.negSucc 4174190726, Int.ofNat 1085633937,
    Int.ofNat 6767935323, Int.ofNat 4402439755, Int.ofNat 2838434796, Int.ofNat 10032735403, Int.ofNat 6731782988, Int.negSucc 6396592752, Int.negSucc 5321795039, Int.negSucc 1364872213,
    Int.negSucc 10204766075, Int.negSucc 10553775941, Int.ofNat 5194011265, Int.ofNat 12319978344, Int.ofNat 4257311975, Int.ofNat 1421152446, Int.ofNat 6739406059, Int.ofNat 4463099980,
    Int.negSucc 8892191105, Int.negSucc 16513489115, Int.negSucc 7504476330, Int.ofNat 8451538639, Int.ofNat 16536710656, Int.ofNat 12161758020, Int.ofNat 2579111635, Int.negSucc 5038351694,
    Int.negSucc 7741057699, Int.negSucc 6633086647, Int.negSucc 4382679720, Int.negSucc 2327014262, Int.negSucc 1069549204, Int.negSucc 420466294, Int.negSucc 147261368, Int.negSucc 45361985
]
]

private def c2_HH_7_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 76497875478166202, Int.ofNat 167566762578349354, Int.negSucc 203470469622696395, Int.ofNat 241141932320395042, Int.negSucc 258804721093027076, Int.ofNat 242730959566267481, Int.negSucc 193117709915345717, Int.ofNat 123078442760564073,
    Int.negSucc 51948109923087197, Int.negSucc 3219729997858716, Int.ofNat 33760914908258409, Int.negSucc 40784677257932205, Int.ofNat 32225199403626178, Int.negSucc 17921371250299974, Int.ofNat 5426470762130695, Int.ofNat 1841569316223589,
    Int.negSucc 4085385999035140, Int.ofNat 3342877184098810, Int.negSucc 1730656706023187, Int.ofNat 497497791635679, Int.ofNat 47022683974904, Int.negSucc 123468239994015, Int.ofNat 43837879774840, Int.ofNat 14102128155001,
    Int.negSucc 18918704659199, Int.ofNat 3124375743088, Int.ofNat 5574415376209, Int.negSucc 3655170765556, Int.negSucc 683136792502, Int.ofNat 1880960895357, Int.negSucc 550914340014, Int.negSucc 615356903411,
    Int.ofNat 553663815358, Int.ofNat 47999505879, Int.negSucc 285751463961, Int.ofNat 115503788427, Int.ofNat 104639488306, Int.negSucc 97511618830, Int.negSucc 9694417731, Int.ofNat 63747963202,
    Int.negSucc 22455473061, Int.negSucc 34100800426, Int.ofNat 24608394442, Int.negSucc 217726774, Int.negSucc 28558377911, Int.ofNat 7292217765, Int.ofNat 7640266065, Int.negSucc 13622278832,
    Int.ofNat 7458921750, Int.ofNat 13908060566, Int.negSucc 2319719754, Int.ofNat 7269228104, Int.ofNat 10347961829, Int.negSucc 7440661310, Int.negSucc 7943031498, Int.negSucc 590547770,
    Int.negSucc 9113382225, Int.negSucc 10730450910, Int.ofNat 5948869189, Int.ofNat 13086426660, Int.ofNat 3952185717, Int.ofNat 700692043, Int.ofNat 7152297958, Int.ofNat 3828792366,
    Int.negSucc 10349836080, Int.negSucc 16408271004, Int.negSucc 5965893827, Int.ofNat 9874156251, Int.ofNat 16442218609, Int.ofNat 11562768024, Int.ofNat 1611504871, Int.negSucc 5614666682,
    Int.negSucc 7719595997, Int.negSucc 6522576423, Int.negSucc 4123672007, Int.negSucc 2183362632, Int.negSucc 971473944, Int.negSucc 379427667, Int.negSucc 129741015, Int.negSucc 39371555
],
  [
    Int.ofNat 157005689136315690, Int.negSucc 313960741684161147, Int.ofNat 309966184114236732, Int.negSucc 293035342400244552, Int.ofNat 255095334602032493, Int.negSucc 194938957730267039, Int.ofNat 120524574209839374, Int.negSucc 46331108526534893,
    Int.negSucc 12659889708495455, Int.ofNat 47024232932979584, Int.negSucc 55948087322001669, Int.ofNat 46162589808380645, Int.negSucc 27915789387819782, Int.ofNat 10411308406369164, Int.ofNat 1108044186047452, Int.negSucc 5779203818899047,
    Int.ofNat 5622487421865867, Int.negSucc 3450897686588528, Int.ofNat 1345340197203202, Int.negSucc 155863076977686, Int.negSucc 195480119168797, Int.ofNat 136206321206063, Int.negSucc 15727174098952, Int.negSucc 31297773280768,
    Int.ofNat 18951281646048, Int.ofNat 2269447786949, Int.negSucc 8074242092933, Int.ofNat 2805388138406, Int.ofNat 2034566263811, Int.negSucc 2156300708973, Int.ofNat 96328161602, Int.ofNat 953942227531,
    Int.negSucc 485225932569, Int.negSucc 234415853036, Int.ofNat 366945001659, Int.negSucc 43482467194, Int.negSucc 164163527910, Int.ofNat 113563603048, Int.ofNat 37158526694, Int.negSucc 76388406377,
    Int.ofNat 16016773025, Int.ofNat 26828590797, Int.negSucc 25688419228, Int.negSucc 13854399143, Int.ofNat 8588091587, Int.negSucc 818387562, Int.negSucc 12263778680, Int.ofNat 2488070869,
    Int.ofNat 13516290348, Int.ofNat 828170088, Int.ofNat 1439970134, Int.ofNat 13395032093, Int.ofNat 3980259033, Int.negSucc 9774202743, Int.negSucc 3770907452, Int.negSucc 1313695070,
    Int.negSucc 12051027575, Int.negSucc 8456530339, Int.ofNat 8735142128, Int.ofNat 11995308576, Int.ofNat 2434068297, Int.ofNat 1929870863, Int.ofNat 7216915233, Int.ofNat 2138349539,
    Int.negSucc 11410237705, Int.negSucc 15915737347, Int.negSucc 4313700429, Int.ofNat 11087777807, Int.ofNat 16739430551, Int.ofNat 10440972725, Int.ofNat 596112987, Int.negSucc 6063648377,
    Int.negSucc 7845439361, Int.negSucc 6237477613, Int.negSucc 3909698322, Int.negSucc 1995696631, Int.negSucc 877875524, Int.negSucc 334862920, Int.negSucc 112044476, Int.negSucc 33625128
],
  [
    Int.negSucc 135059292367086004, Int.ofNat 262719961223792848, Int.negSucc 239680420414806037, Int.ofNat 199763669703095705, Int.negSucc 144247033292698074, Int.ofNat 79191704326223057, Int.negSucc 15127887576562859, Int.negSucc 36134894991924366,
    Int.ofNat 65982623517005585, Int.negSucc 72312929481360906, Int.ofNat 59933883543073118, Int.negSucc 37986118367694128, Int.ofNat 15922114034576224, Int.negSucc 123588333672321, Int.negSucc 7433153477690043, Int.ofNat 8357981502790954,
    Int.negSucc 5845181380482108, Int.ofNat 2762734211273759, Int.negSucc 661769105296826, Int.negSucc 202052639311896, Int.ofNat 276993034472531, Int.negSucc 99978870351004, Int.negSucc 25335234879332, Int.ofNat 42944627068252,
    Int.negSucc 12568474332626, Int.negSucc 9215486046056, Int.ofNat 9211127909299, Int.negSucc 777162159676, Int.negSucc 3484872661166, Int.ofNat 2032357880936, Int.ofNat 580262515085, Int.negSucc 1219753585141,
    Int.ofNat 323200012553, Int.ofNat 444595964478, Int.negSucc 361089021630, Int.negSucc 47621423651, Int.ofNat 221327007514, Int.negSucc 69569538365, Int.negSucc 87144432271, Int.ofNat 85395822173,
    Int.ofNat 6718592814, Int.negSucc 60859037830, Int.ofNat 20435688585, Int.ofNat 15111422069, Int.negSucc 32202059510, Int.ofNat 922427799, Int.ofNat 13266008545, Int.negSucc 9566603422,
    Int.ofNat 4379595225, Int.ofNat 13620826301, Int.ofNat 662680764, Int.ofNat 6143728671, Int.ofNat 6663686278, Int.negSucc 7941327134, Int.negSucc 7039180724, Int.negSucc 2296155028,
    Int.negSucc 9810114914, Int.negSucc 7331249898, Int.ofNat 8808368190, Int.ofNat 12106223163, Int.ofNat 2652854071, Int.ofNat 1343272889, Int.ofNat 7061586993, Int.ofNat 1252170304,
    Int.negSucc 12866169363, Int.negSucc 15442130949, Int.negSucc 2277697874, Int.ofNat 12721321514, Int.ofNat 16318208002, Int.ofNat 9439376916, Int.negSucc 481042964, Int.negSucc 6698288725,
    Int.negSucc 7727626287, Int.negSucc 6034228220, Int.negSucc 3612973589, Int.negSucc 1816232071, Int.negSucc 778464968, Int.negSucc 289051288, Int.negSucc 95819820, Int.negSucc 27497335
],
  [
    Int.ofNat 57288635733447236, Int.negSucc 106655686083736156, Int.ofNat 83618128678178464, Int.negSucc 48056925701093989, Int.ofNat 5157511355258737, Int.ofNat 37349201457765866, Int.negSucc 70753547940570900, Int.ofNat 88130787894892725,
    Int.negSucc 86980079112049002, Int.ofNat 70246130125225458, Int.negSucc 45050878231462073, Int.ofNat 19739387179959774, Int.negSucc 739572422257493, Int.negSucc 9287803282873185, Int.ofNat 11380037740078930, Int.negSucc 8723400075077437,
    Int.ofNat 4699703356550024, Int.negSucc 1529557229661313, Int.negSucc 70901763498461, Int.ofNat 438414775363938, Int.negSucc 252482137464432, Int.ofNat 22831837167255, Int.ofNat 63997109451456, Int.negSucc 41972358629942,
    Int.negSucc 116593502011, Int.ofNat 15544166966067, Int.negSucc 7975989796722, Int.negSucc 2249862668258, Int.ofNat 4522416763464, Int.negSucc 1300436242102, Int.negSucc 1397891447991, Int.ofNat 1317044706640,
    Int.ofNat 20268507776, Int.negSucc 652521763217, Int.ofNat 327961259836, Int.ofNat 181291547285, Int.negSucc 252658288781, Int.ofNat 37442890129, Int.ofNat 119477038353, Int.negSucc 75898848769,
    Int.negSucc 32733979916, Int.ofNat 49129426138, Int.negSucc 9367829102, Int.negSucc 36271993161, Int.ofNat 11054708541, Int.ofNat 12958819880, Int.negSucc 19822731506, Int.ofNat 740693454,
    Int.ofNat 21632752721, Int.negSucc 1690649131, Int.negSucc 1176693942, Int.ofNat 16213342739, Int.ofNat 1120505880, Int.negSucc 13287515579, Int.negSucc 2271407215, Int.negSucc 1366655760,
    Int.negSucc 13363736417, Int.negSucc 5345333600, Int.ofNat 12383003732, Int.ofNat 10973490955, Int.ofNat 418134032, Int.ofNat 2709566044, Int.ofNat 7318363311, Int.negSucc 1129830675,
    Int.negSucc 14019998311, Int.negSucc 14216562254, Int.negSucc 34834286, Int.ofNat 13807478403, Int.ofNat 16256443641, Int.ofNat 8014533382, Int.negSucc 1733500473, Int.negSucc 7053897254,
    Int.negSucc 7755269743, Int.negSucc 5674495570, Int.negSucc 3334826396, Int.negSucc 1623704830, Int.negSucc 675020575, Int.negSucc 248151701, Int.negSucc 78183674, Int.negSucc 22719390
],
  [
    Int.ofNat 18761451430181447, Int.negSucc 42151328966930516, Int.ofNat 54956885473968082, Int.negSucc 72757054921409874, Int.ofNat 90622249332691794, Int.negSucc 102868534882757593, Int.ofNat 104723508470879995, Int.negSucc 94128759158440731,
    Int.ofNat 72775537465442124, Int.negSucc 45677965473423340, Int.ofNat 19322712920514801, Int.ofNat 767061000179734, Int.negSucc 11884395868302669, Int.ofNat 14593824458465463, Int.negSucc 11768935101598773, Int.ofNat 6910693510470981,
    Int.negSucc 2674341782582594, Int.ofNat 218067227057467, Int.ofNat 584060766795511, Int.negSucc 466336030057070, Int.ofNat 130578485882557, Int.ofNat 64671639346084, Int.negSucc 81938558102152, Int.ofNat 25164273699111,
    Int.ofNat 15697621195571, Int.negSucc 18422058639541, Int.ofNat 3821204819453, Int.ofNat 5600935816916, Int.negSucc 4662766107983, Int.negSucc 11695618734, Int.ofNat 2145841064352, Int.negSucc 1108521969204,
    Int.negSucc 452783543158, Int.ofNat 787965866084, Int.negSucc 158111067076, Int.negSucc 321700875877, Int.ofNat 256385187322, Int.ofNat 52210119621, Int.negSucc 168552749771, Int.ofNat 59732803194,
    Int.ofNat 60070484728, Int.negSucc 73309929958, Int.negSucc 4005922792, Int.ofNat 32211125827, Int.negSucc 24144385372, Int.negSucc 11995150045, Int.ofNat 15585422283, Int.ofNat 1063499330,
    Int.ofNat 2940278, Int.ofNat 9870960008, Int.ofNat 6230425316, Int.ofNat 4924936604, Int.ofNat 277750930, Int.negSucc 7522896566, Int.negSucc 4948738982, Int.negSucc 5116764486,
    Int.negSucc 10159191572, Int.negSucc 2082319801, Int.ofNat 11552974729, Int.ofNat 9755531235, Int.ofNat 1401560813, Int.ofNat 2571468653, Int.ofNat 6203805305, Int.negSucc 2390921650,
    Int.negSucc 15057807042, Int.negSucc 13093333553, Int.ofNat 2379186892, Int.ofNat 15417419247, Int.ofNat 15344535477, Int.ofNat 6545923678, Int.negSucc 2809431766, Int.negSucc 7644384653,
    Int.negSucc 7504888061, Int.negSucc 5363276093, Int.negSucc 3017960999, Int.negSucc 1422513906, Int.negSucc 583276962, Int.negSucc 202959271, Int.negSucc 64819427, Int.negSucc 17286051
],
  [
    Int.negSucc 57224642601595848, Int.ofNat 115265950196694563, Int.negSucc 116962594001500651, Int.ofNat 117478317901481919, Int.negSucc 114058763247361575, Int.ofNat 104250595834376563, Int.negSucc 87032785856782455, Int.ofNat 63611947092055755,
    Int.negSucc 37396275534416366, Int.ofNat 12989531641933903, Int.ofNat 5432083861514558, Int.negSucc 15611915475421482, Int.ofNat 17856605841403473, Int.negSucc 14566978260355980, Int.ofNat 8984628632132603, Int.negSucc 3847687461962712,
    Int.ofNat 587256681762107, Int.ofNat 700591045227360, Int.negSucc 717705096270604, Int.ofNat 296852198133948, Int.ofNat 31295927139250, Int.negSucc 122672439322326, Int.ofNat 67798718520520, Int.ofNat 3118138275535,
    Int.negSucc 28026733381975, Int.ofNat 15431244526088, Int.ofNat 2581572969688, Int.negSucc 8083796069103, Int.ofNat 3433526481642, Int.ofNat 1754265917080, Int.negSucc 2566267766215, Int.ofNat 573538241027,
    Int.ofNat 951210724744, Int.negSucc 786568340288, Int.negSucc 54061828260, Int.ofNat 443435451540, Int.negSucc 192651013869, Int.negSucc 133062170855, Int.ofNat 173632132102, Int.negSucc 13056551180,
    Int.negSucc 98067691378, Int.ofNat 46962469740, Int.ofNat 27401390185, Int.negSucc 54710641969, Int.ofNat 1124910404, Int.ofNat 30492244370, Int.negSucc 21107771817, Int.negSucc 5379141719,
    Int.ofNat 27888231896, Int.negSucc 943582045, Int.negSucc 4449606204, Int.ofNat 16365217771, Int.negSucc 1278759047, Int.negSucc 15627898974, Int.negSucc 1575028305, Int.negSucc 1794394950,
    Int.negSucc 13020713286, Int.negSucc 1125394165, Int.ofNat 15105299072, Int.ofNat 9059486648, Int.negSucc 1264440420, Int.ofNat 3635984562, Int.ofNat 6516386271, Int.negSucc 5261097080,
    Int.negSucc 16047089860, Int.negSucc 10926397167, Int.ofNat 5170102052, Int.ofNat 16058579340, Int.ofNat 14682191275, Int.ofNat 4880435672, Int.negSucc 4193087596, Int.negSucc 7815669277,
    Int.negSucc 7374557578, Int.negSucc 4940865706, Int.negSucc 2690138771, Int.negSucc 1240770318, Int.negSucc 480606718, Int.negSucc 169200640, Int.negSucc 49336952, Int.negSucc 13800518
],
  [
    Int.ofNat 54496568856956116, Int.negSucc 107485479674029527, Int.ofNat 102692689337522216, Int.negSucc 93968087522683155, Int.ofNat 80734926806737138, Int.negSucc 63074422461732713, Int.ofNat 42202154816257246, Int.negSucc 20540852147988237,
    Int.ofNat 1222348166995159, Int.ofNat 12869295404182924, Int.negSucc 20112746015795986, Int.ofNat 20724282841147594, Int.negSucc 16586947544291965, Int.ofNat 10416260013175233, Int.negSucc 4690980940111987, Int.ofNat 866802177622325,
    Int.ofNat 816668016149846, Int.negSucc 978377333084077, Int.ofNat 498598561369448, Int.negSucc 35420335053635, Int.negSucc 154812606768782, Int.ofNat 123192658478807, Int.negSucc 25445300614245, Int.negSucc 31559195135060,
    Int.ofNat 30813337399808, Int.negSucc 6394107848122, Int.negSucc 9234728305097, Int.ofNat 8420190290558, Int.negSucc 859807182790, Int.negSucc 3380275039101, Int.ofNat 2361041471912, Int.ofNat 301430567080,
    Int.negSucc 1326854696070, Int.ofNat 593757336939, Int.ofNat 371374342315, Int.negSucc 509010202993, Int.ofNat 86434974547, Int.ofNat 234975903189, Int.negSucc 176317627868, Int.negSucc 36159287964,
    Int.ofNat 109824101895, Int.negSucc 45491103824, Int.negSucc 47029712324, Int.ofNat 36942941953, Int.ofNat 1843853085, Int.negSucc 26733678244, Int.ofNat 9075804721, Int.ofNat 18130924929,
    Int.negSucc 2940457585, Int.ofNat 1282517453, Int.ofNat 13261676379, Int.ofNat 4359580041, Int.negSucc 8569711050, Int.negSucc 6345516164, Int.negSucc 1568515871, Int.negSucc 8644562900,
    Int.negSucc 9738912871, Int.ofNat 4795951330, Int.ofNat 13534208574, Int.ofNat 5892554084, Int.ofNat 501573307, Int.ofNat 4296792154, Int.ofNat 4116339822, Int.negSucc 6986106063,
    Int.negSucc 16109476933, Int.negSucc 8862766025, Int.ofNat 7650128613, Int.ofNat 17282558364, Int.ofNat 13182310452, Int.ofNat 2956143940, Int.negSucc 5118971229, Int.negSucc 8237409799,
    Int.negSucc 6978107947, Int.negSucc 4522411971, Int.negSucc 2376841603, Int.negSucc 1035915443, Int.negSucc 403781917, Int.negSucc 129432285, Int.negSucc 39589134, Int.negSucc 9599346
],
  [
    Int.negSucc 28959173537863531, Int.ofNat 55933669678235869, Int.negSucc 50043750501232863, Int.ofNat 40515860865386111, Int.negSucc 28003362944158825, Int.ofNat 13720513179301894, Int.ofNat 545196097559866, Int.negSucc 12698670757045056,
    Int.ofNat 20867317249168748, Int.negSucc 24011740345749705, Int.ofNat 22328287412445888, Int.negSucc 17207206331732315, Int.ofNat 10719066197492821, Int.negSucc 4852815926492732, Int.ofNat 863076045461930, Int.ofNat 985955266851380,
    Int.negSucc 1222400027865029, Int.ofNat 695236596068994, Int.negSucc 115604623881447, Int.negSucc 176861141140813, Int.ofNat 183931982466156, Int.negSucc 67929501841082, Int.negSucc 25594124105281, Int.ofNat 46536135256702,
    Int.negSucc 21257716906599, Int.negSucc 5933558639476, Int.ofNat 13331120899544, Int.negSucc 5871670580595, Int.negSucc 2474798018933, Int.ofNat 4306128056282, Int.negSucc 1412906441106, Int.negSucc 1259275605844,
    Int.ofNat 1452270083035, Int.negSucc 185991176604, Int.negSucc 635943343448, Int.ofNat 461111614546, Int.ofNat 95127535683, Int.negSucc 303554745897, Int.ofNat 112266472536, Int.ofNat 109290105739,
    Int.negSucc 133315033216, Int.negSucc 1519240163, Int.ofNat 70816449864, Int.negSucc 49726511031, Int.negSucc 23334115937, Int.ofNat 41712707855, Int.negSucc 9326145244, Int.negSucc 13771926680,
    Int.ofNat 26675392343, Int.ofNat 4685226881, Int.negSucc 6403626535, Int.ofNat 11255659715, Int.negSucc 2902332528, Int.negSucc 14890888873, Int.negSucc 2519763504, Int.negSucc 2992126987,
    Int.negSucc 9697496934, Int.ofNat 4042106106, Int.ofNat 15514886108, Int.ofNat 6279643410, Int.negSucc 1848093813, Int.ofNat 4330192506, Int.ofNat 4152102511, Int.negSucc 9779388300,
    Int.negSucc 16497505913, Int.negSucc 5756958755, Int.ofNat 10747638875, Int.ofNat 17135646168, Int.ofNat 11711564235, Int.ofNat 1209018719, Int.negSucc 6458641926, Int.negSucc 8153132730,
    Int.negSucc 6648245883, Int.negSucc 4066222695, Int.negSucc 2024520430, Int.negSucc 879231717, Int.negSucc 311995402, Int.negSucc 104570107, Int.negSucc 27614738, Int.negSucc 7393480
]
]

private def c2_HH_7_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 2690800283177093, Int.negSucc 4065482856733868, Int.ofNat 294424318207784, Int.ofNat 5392798851072184, Int.negSucc 12097452792713539, Int.ofNat 18625841951594051, Int.negSucc 23670915288563916, Int.ofNat 26114973127589003,
    Int.negSucc 25375894021721115, Int.ofNat 21650489418105348, Int.negSucc 15910211476245421, Int.ofNat 9600286487485989, Int.negSucc 4143912090365260, Int.ofNat 467614865607790, Int.ofNat 1236099305938542, Int.negSucc 1418052600646936,
    Int.ofNat 836397702545645, Int.negSucc 174562675008525, Int.negSucc 197675401073107, Int.ofNat 243463557682425, Int.negSucc 117204904859816, Int.negSucc 11104694485009, Int.ofNat 59751000947204, Int.negSucc 40162200404853,
    Int.ofNat 2695613940739, Int.ofNat 16282557346823, Int.negSucc 12539042206300, Int.ofNat 873963761101, Int.ofNat 5385614778659, Int.negSucc 3902437255669, Int.negSucc 165129376986, Int.ofNat 2066508097903,
    Int.negSucc 1172514089485, Int.negSucc 350287624462, Int.ofNat 836128405717, Int.negSucc 298317157854, Int.negSucc 272533641303, Int.ofNat 320561428454, Int.negSucc 33879333008, Int.negSucc 163876755272,
    Int.ofNat 97714865217, Int.ofNat 32917536431, Int.negSucc 83294146735, Int.ofNat 11701771422, Int.ofNat 40739957600, Int.negSucc 30884299455, Int.negSucc 9325698185, Int.ofNat 35455905452,
    Int.negSucc 138343869, Int.negSucc 10849078423, Int.ofNat 18118271488, Int.ofNat 5002719813, Int.negSucc 17667503495, Int.negSucc 5249759440, Int.ofNat 2348304190, Int.negSucc 11466083516,
    Int.negSucc 7932228964, Int.ofNat 12013516103, Int.ofNat 13987663482, Int.ofNat 1092194997, Int.ofNat 219624707, Int.ofNat 5946766275, Int.ofNat 473672457, Int.negSucc 11885741076,
    Int.negSucc 15034650048, Int.negSucc 2573786149, Int.ofNat 12772150817, Int.ofNat 17509091083, Int.ofNat 9666622394, Int.negSucc 1033887809, Int.negSucc 7072140067, Int.negSucc 8283079312,
    Int.negSucc 6125453915, Int.negSucc 3564232110, Int.negSucc 1740888181, Int.negSucc 690118360, Int.negSucc 254250251, Int.negSucc 73483638, Int.negSucc 21405524, Int.negSucc 4584534
],
  [
    Int.ofNat 11654845279238583, Int.negSucc 23723971314629866, Int.ofNat 24825247344484717, Int.negSucc 26210520537244551, Int.ofNat 27285732931215025, Int.negSucc 27393558403103813, Int.ofNat 25992708682890507, Int.negSucc 22850916367072015,
    Int.ofNat 18180659774999121, Int.negSucc 12640691519786934, Int.ofNat 7166755510466759, Int.negSucc 2674301564378002, Int.negSucc 248465247981819, Int.ofNat 1517085498669493, Int.negSucc 1514972073410941, Int.ofNat 871370559503529,
    Int.negSucc 175300505204605, Int.negSucc 231172597638830, Int.ofNat 297173651606044, Int.negSucc 163033932587801, Int.ofNat 6193413724683, Int.ofNat 69933799061744, Int.negSucc 60402183906202, Int.ofNat 15607319729608,
    Int.ofNat 16234388520470, Int.negSucc 19600040842968, Int.ofNat 6593909487943, Int.ofNat 4764789426107, Int.negSucc 6531278422125, Int.ofNat 2087043081250, Int.ofNat 1898478399157, Int.negSucc 2282839226169,
    Int.ofNat 483568686735, Int.ofNat 906900283212, Int.negSucc 808258083071, Int.ofNat 4353926792, Int.ofNat 448974121562, Int.negSucc 273003288541, Int.negSucc 94793432861, Int.ofNat 206211683029,
    Int.negSucc 76351493630, Int.negSucc 85276964322, Int.ofNat 82424460530, Int.negSucc 6102274162, Int.negSucc 49589632736, Int.ofNat 31307672207, Int.ofNat 16705762007, Int.negSucc 17049959340,
    Int.ofNat 12856933294, Int.ofNat 13699602285, Int.negSucc 4030889050, Int.negSucc 354932187, Int.negSucc 4195767537, Int.negSucc 9465424900, Int.negSucc 5308710286, Int.negSucc 5175285129,
    Int.negSucc 2617886970, Int.ofNat 9554568250, Int.ofNat 12400449536, Int.ofNat 2992911344, Int.negSucc 645555230, Int.ofNat 4128112815, Int.negSucc 280822966, Int.negSucc 13653340598,
    Int.negSucc 14218938307, Int.ofNat 1094794318, Int.ofNat 15654486094, Int.ofNat 16322560789, Int.ofNat 7312496038, Int.negSucc 2611700952, Int.negSucc 8138421314, Int.negSucc 7918178580,
    Int.negSucc 5592050707, Int.negSucc 3116597435, Int.negSucc 1397260238, Int.negSucc 568386197, Int.negSucc 180894795, Int.negSucc 57405902, Int.negSucc 13339918, Int.negSucc 3400173
],
  [
    Int.negSucc 13363533732305538, Int.ofNat 26564536562071719, Int.negSucc 26016403722496559, Int.ofNat 24922708219478082, Int.negSucc 23086307437497072, Int.ofNat 20364638752480363, Int.negSucc 16767673825811780, Int.ofNat 12525567117701258,
    Int.negSucc 8087137596441909, Int.ofNat 4027769638870676, Int.negSucc 884482050459253, Int.negSucc 1021662176583960, Int.ofNat 1694860422332875, Int.negSucc 1448205937490370, Int.ofNat 763584503467966, Int.negSucc 95563614844378,
    Int.negSucc 285291066613923, Int.ofNat 339695828599911, Int.negSucc 193959817600443, Int.ofNat 17500199725984, Int.ofNat 79278433240671, Int.negSucc 79652860637866, Int.ofNat 30298187258302, Int.ofNat 13533028104115,
    Int.negSucc 25924038320966, Int.ofNat 13867100958672, Int.ofNat 2176555399821, Int.negSucc 8554478749558, Int.ofNat 5161900558317, Int.ofNat 677836010686, Int.negSucc 3113970924915, Int.ofNat 1781067024321,
    Int.ofNat 457542785980, Int.negSucc 1234792551808, Int.ofNat 553552633093, Int.ofNat 329876214988, Int.negSucc 507192757221, Int.ofNat 122226150688, Int.ofNat 208951539031, Int.negSucc 201673515137,
    Int.negSucc 16620706288, Int.ofNat 120158967801, Int.negSucc 68547206264, Int.negSucc 43916468091, Int.ofNat 67781564660, Int.negSucc 10649657837, Int.negSucc 32647481399, Int.ofNat 40192052960,
    Int.ofNat 10740893328, Int.negSucc 20478383864, Int.ofNat 15441441065, Int.ofNat 6029891372, Int.negSucc 22485146517, Int.negSucc 5388352738, Int.ofNat 4840540875, Int.negSucc 11206074058,
    Int.negSucc 3988064730, Int.ofNat 17012079289, Int.ofNat 12241244176, Int.negSucc 3101558825, Int.ofNat 571289384, Int.ofNat 6318942637, Int.negSucc 4570075802, Int.negSucc 15686565187,
    Int.negSucc 10982815272, Int.ofNat 5264055426, Int.ofNat 16582621098, Int.ofNat 15385777248, Int.ofNat 4963317139, Int.negSucc 4882703633, Int.negSucc 8310281678, Int.negSucc 7672470600,
    Int.negSucc 4998160636, Int.negSucc 2578587309, Int.negSucc 1165722582, Int.negSucc 411708587, Int.negSucc 142624987, Int.negSucc 36119809, Int.negSucc 9967656, Int.negSucc 1809534
],
  [
    Int.ofNat 8460430706434452, Int.negSucc 16602471057138803, Int.ofNat 15646312349632034, Int.negSucc 14060563638092052, Int.ofNat 11891606144322342, Int.negSucc 9259225074224471, Int.ofNat 6379452472756001, Int.negSucc 3556166666932074,
    Int.ofNat 1130084032067446, Int.ofNat 607360164020256, Int.negSucc 1506670436028927, Int.ofNat 1617099358589509, Int.negSucc 1174082631385109, Int.ofNat 513033096744637, Int.ofNat 55311665032377, Int.negSucc 350711142315997,
    Int.ofNat 360715695902698, Int.negSucc 198673440057472, Int.ofNat 13930384367372, Int.ofNat 91131686414925, Int.negSucc 96211146401826, Int.ofNat 43427001607021, Int.ofNat 10019185091039, Int.negSucc 31219957787157,
    Int.ofNat 21646941410314, Int.negSucc 1998039807835, Int.negSucc 9512946970148, Int.ofNat 8516141249742, Int.negSucc 1572919954392, Int.negSucc 3264452565825, Int.ofNat 3215429025098, Int.negSucc 538681858771,
    Int.negSucc 1342285057367, Int.ofNat 1220343355353, Int.negSucc 76036284963, Int.negSucc 624937935817, Int.ofNat 450770274505, Int.ofNat 57939036739, Int.negSucc 297799412943, Int.ofNat 141680195885,
    Int.ofNat 74259048329, Int.negSucc 134620547715, Int.ofNat 23614704836, Int.ofNat 60632736405, Int.negSucc 48662409416, Int.negSucc 7758648504, Int.ofNat 44207336535, Int.negSucc 5556365138,
    Int.negSucc 11787831271, Int.ofNat 19637178123, Int.ofNat 4221634931, Int.negSucc 15563343351, Int.negSucc 6353403774, Int.ofNat 133186822, Int.negSucc 8576770467, Int.negSucc 7702391558,
    Int.ofNat 7220494646, Int.ofNat 14181448104, Int.ofNat 5747806174, Int.negSucc 109355465, Int.ofNat 2288659281, Int.ofNat 2250195104, Int.negSucc 6569460243, Int.negSucc 15326356097,
    Int.negSucc 8364023859, Int.ofNat 8668000150, Int.ofNat 18449424573, Int.ofNat 13158731101, Int.ofNat 1897428872, Int.negSucc 6000755492, Int.negSucc 8870411339, Int.negSucc 7068615046,
    Int.negSucc 4308106752, Int.negSucc 2185352228, Int.negSucc 865100493, Int.negSucc 328119951, Int.negSucc 91048065, Int.negSucc 27219506, Int.negSucc 5342056, Int.negSucc 1289638
],
  [
    Int.negSucc 3129992441925879, Int.ofNat 6033338655790045, Int.negSucc 5373935449222277, Int.ofNat 4345255566591391, Int.negSucc 3057283066006792, Int.ofNat 1665045017065652, Int.negSucc 354925889910077, Int.negSucc 686075855936295,
    Int.ofNat 1314435581355605, Int.negSucc 1474720387183441, Int.ofNat 1224388198902058, Int.negSucc 722101451338513, Int.ofNat 176097041377297, Int.ofNat 229399949638047, Int.negSucc 398125327563269, Int.ofNat 344997815376100,
    Int.negSucc 168796981238513, Int.negSucc 9454799421291, Int.ofNat 106993274004405, Int.negSucc 108127543018059, Int.ofNat 51398207250005, Int.ofNat 8375005776716, Int.negSucc 35976776251206, Int.ofNat 28915840035574,
    Int.negSucc 6748357956064, Int.negSucc 9554407050694, Int.ofNat 11710979785283, Int.negSucc 4544667313581, Int.negSucc 2605833816101, Int.ofNat 4480268360344, Int.negSucc 1988576838427, Int.negSucc 944979006434,
    Int.ofNat 1780611889093, Int.negSucc 731352507314, Int.negSucc 481794364656, Int.ofNat 744981207714, Int.negSucc 227669789109, Int.negSucc 284309166826, Int.ofNat 311129331320, Int.negSucc 44669180429,
    Int.negSucc 168602814800, Int.ofNat 123267493402, Int.ofNat 16828817816, Int.negSucc 90371320039, Int.ofNat 48620433979, Int.ofNat 31752243674, Int.negSucc 40402213515, Int.ofNat 20564395230,
    Int.ofNat 24395521211, Int.negSucc 18250681426, Int.ofNat 2121522073, Int.ofNat 4449032673, Int.negSucc 18023270788, Int.negSucc 7061127633, Int.ofNat 3375030129, Int.negSucc 5663349320,
    Int.ofNat 2555435797, Int.ofNat 16708786838, Int.ofNat 8070647548, Int.negSucc 4534413529, Int.ofNat 1092733810, Int.ofNat 3859719387, Int.negSucc 9985062026, Int.negSucc 16313674185,
    Int.negSucc 3774484792, Int.ofNat 13150563240, Int.ofNat 17755620346, Int.ofNat 10660531095, Int.negSucc 323879030, Int.negSucc 7885069152, Int.negSucc 8560909218, Int.negSucc 6443834847,
    Int.negSucc 3722920255, Int.negSucc 1674057554, Int.negSucc 698131195, Int.negSucc 213658731, Int.negSucc 69274110, Int.negSucc 14756922, Int.negSucc 3838954, Int.negSucc 553776
],
  [
    Int.ofNat 247576038944350, Int.negSucc 406118161901739, Int.ofNat 156138411192643, Int.ofNat 205218465444873, Int.negSucc 602500074773949, Int.ofNat 946515583157615, Int.negSucc 1153043296775324, Int.ofNat 1165184730160532,
    Int.negSucc 973745670611082, Int.ofNat 626230694823346, Int.negSucc 217510369891235, Int.negSucc 139509896149686, Int.ofNat 353708808512141, Int.negSucc 389924514402022, Int.ofNat 279889987307020, Int.negSucc 103728050637431,
    Int.negSucc 49955031353447, Int.ofNat 123974820461696, Int.negSucc 112335781627974, Int.ofNat 50967642017494, Int.ofNat 11062539496240, Int.negSucc 40921278457745, Int.ofNat 34826523616039, Int.negSucc 10815969807966,
    Int.negSucc 9273766670580, Int.ofNat 14494192270329, Int.negSucc 7721994681925, Int.negSucc 1335618310142, Int.ofNat 5390277294033, Int.negSucc 3647827047828, Int.negSucc 72175793902, Int.ofNat 2094270939517,
    Int.negSucc 1535710087487, Int.negSucc 32128611126, Int.ofNat 894250264978, Int.negSucc 616639095486, Int.negSucc 87733592476, Int.ofNat 406110223306, Int.negSucc 227877716310, Int.negSucc 101922158454,
    Int.ofNat 190072575983, Int.negSucc 64985997657, Int.negSucc 84900747056, Int.ofNat 92358190280, Int.ofNat 806673755, Int.negSucc 54556553800, Int.ofNat 47716335679, Int.ofNat 21578514054,
    Int.negSucc 32976476468, Int.ofNat 13744504456, Int.ofNat 14403246113, Int.negSucc 26009765962, Int.negSucc 10030199183, Int.ofNat 9529428110, Int.negSucc 9179538725, Int.negSucc 8388038276,
    Int.ofNat 16100636498, Int.ofNat 16051601157, Int.negSucc 2208177748, Int.negSucc 2215497924, Int.ofNat 5413026547, Int.negSucc 1718120399, Int.negSucc 13090267352, Int.negSucc 13141787149,
    Int.ofNat 844011260, Int.ofNat 15162635102, Int.ofNat 17708887174, Int.ofNat 7770463677, Int.negSucc 3614321486, Int.negSucc 8314313998, Int.negSucc 8462005964, Int.negSucc 5709655718,
    Int.negSucc 2971346385, Int.negSucc 1370776737, Int.negSucc 466495172, Int.negSucc 164317241, Int.negSucc 38173337, Int.negSucc 10701271, Int.negSucc 1663020, Int.negSucc 378407
],
  [
    Int.ofNat 389014426296049, Int.negSucc 786375648800196, Int.ofNat 804152042642638, Int.negSucc 811743673669151, Int.ofNat 782957190262320, Int.negSucc 694128547954962, Int.ofNat 534140654125776, Int.negSucc 312796434505858,
    Int.ofNat 63110925144905, Int.ofNat 164884231926715, Int.negSucc 319425189270946, Int.ofNat 366261433573759, Int.negSucc 304243980436347, Int.ofNat 168185324139826, Int.negSucc 16083531849055, Int.negSucc 95275398326459,
    Int.ofNat 134052713707031, Int.negSucc 104594922083056, Int.ofNat 39873881438029, Int.ofNat 19323701189851, Int.negSucc 46275869815789, Int.ofNat 38565331751604, Int.negSucc 12938994721051, Int.negSucc 9525819191353,
    Int.ofNat 16917719753306, Int.negSucc 10651983095419, Int.ofNat 186536044551, Int.ofNat 5916370951665, Int.negSucc 5261703008260, Int.ofNat 1124122657561, Int.ofNat 2073909839000, Int.negSucc 2306421115561,
    Int.ofNat 638977961998, Int.ofNat 838495487438, Int.negSucc 1005283563728, Int.ofNat 257388712280, Int.ofNat 392610963905, Int.negSucc 439128662480, Int.ofNat 66903617393, Int.ofNat 200984344529,
    Int.negSucc 184331533944, Int.negSucc 7981985612, Int.ofNat 111116523977, Int.negSucc 64199007286, Int.negSucc 21570845992, Int.ofNat 63896421412, Int.negSucc 12119856738, Int.negSucc 18146758588,
    Int.ofNat 26629277499, Int.ofNat 277663939, Int.negSucc 16926076734, Int.negSucc 3149385125, Int.negSucc 3516297999, Int.negSucc 8433175572, Int.negSucc 2830099252, Int.ofNat 4851234900,
    Int.ofNat 10867127064, Int.ofNat 9610477817, Int.ofNat 2138752390, Int.negSucc 1833590841, Int.ofNat 808880393, Int.negSucc 2295745218, Int.negSucc 13699983084, Int.negSucc 11759273340,
    Int.ofNat 5494320722, Int.ofNat 18657455485, Int.ofNat 15315273168, Int.ofNat 3920125701, Int.negSucc 5197886225, Int.negSucc 9385316908, Int.negSucc 7759515536, Int.negSucc 4806789934,
    Int.negSucc 2475220813, Int.negSucc 946472514, Int.negSucc 363092101, Int.negSucc 92509908, Int.negSucc 27955605, Int.negSucc 4697301, Int.negSucc 1146672, Int.negSucc 116854
],
  [
    Int.negSucc 122591006980748, Int.ofNat 234156179929711, Int.negSucc 200315093199128, Int.ofNat 142133931012352, Int.negSucc 59967769622767, Int.negSucc 41039806055367, Int.ofNat 148560417420109, Int.negSucc 243484868880647,
    Int.ofNat 303525813250308, Int.negSucc 310443326194325, Int.ofNat 257989400123901, Int.negSucc 157549929128931, Int.ofNat 37046256823522, Int.ofNat 67545025973528, Int.negSucc 126128047080963, Int.ofNat 126960714703838,
    Int.negSucc 81572952825190, Int.ofNat 18307405024780, Int.ofNat 32004986849115, Int.negSucc 50877173577443, Int.ofNat 38975571232811, Int.negSucc 11967423024301, Int.negSucc 11119907854682, Int.ofNat 19134325383214,
    Int.negSucc 12927283056101, Int.ofNat 1440496893924, Int.ofNat 6282292577018, Int.negSucc 6724955045592, Int.ofNat 2458079146260, Int.ofNat 1759009473170, Int.negSucc 2936680705827, Int.ofNat 1446870498878,
    Int.ofNat 537332928860, Int.negSucc 1275273819283, Int.ofNat 680808125348, Int.ofNat 228436170989, Int.negSucc 584817491149, Int.ofNat 282709409596, Int.ofNat 136399353563, Int.negSucc 281406520207,
    Int.ofNat 104113735694, Int.ofNat 97869307489, Int.negSucc 135048161307, Int.ofNat 35077480014, Int.ofNat 71177498693, Int.negSucc 61021487287, Int.ofNat 11514592316, Int.ofNat 44914643287,
    Int.negSucc 29646034294, Int.negSucc 5889528577, Int.ofNat 15972694184, Int.negSucc 21945544144, Int.negSucc 13205312334, Int.ofNat 11520264357, Int.negSucc 3952333175, Int.negSucc 3981900502,
    Int.ofNat 18472076942, Int.ofNat 13203789081, Int.negSucc 7113447431, Int.negSucc 2851286204, Int.ofNat 5685513294, Int.negSucc 7099864613, Int.negSucc 16571063742, Int.negSucc 6265163236,
    Int.ofNat 11351349621, Int.ofNat 18320041696, Int.ofNat 12773446269, Int.ofNat 1103901321, Int.negSucc 7971501550, Int.negSucc 9073068615, Int.negSucc 7014838417, Int.negSucc 4088222177,
    Int.negSucc 1780644711, Int.negSucc 746635961, Int.negSucc 210043322, Int.negSucc 68471716, Int.negSucc 12491719, Int.negSucc 3269830, Int.negSucc 357768, Int.negSucc 76380
]
]

private def c2_HH_7_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 97352274744363, Int.ofNat 198743098726488, Int.negSucc 210025701097924, Int.ofNat 225755482712024, Int.negSucc 241138127295687, Int.ofNat 249332687290346, Int.negSucc 242580914298917, Int.ofNat 214093906153390,
    Int.negSucc 161124181272007, Int.ofNat 87543550970316, Int.negSucc 5088682870346, Int.negSucc 68773992872679, Int.ofNat 115975289947809, Int.negSucc 125039129572225, Int.ofNat 96598885234316, Int.negSucc 44485269079971,
    Int.negSucc 9541204270346, Int.ofNat 45079262444113, Int.negSucc 52141264690300, Int.ofNat 34755319357342, Int.negSucc 7293488798748, Int.negSucc 14303624687093, Int.ofNat 21031427294137, Int.negSucc 14101592681340,
    Int.ofNat 1892014233479, Int.ofNat 6788710573426, Int.negSucc 7972959351300, Int.ofNat 3668887596477, Int.ofNat 1348278506446, Int.negSucc 3435347196459, Int.ofNat 2287322930305, Int.ofNat 58487641706,
    Int.negSucc 1411821772253, Int.ofNat 1139638049397, Int.negSucc 89317968561, Int.negSucc 616807403213, Int.ofNat 519575219704, Int.negSucc 32772443463, Int.negSucc 299910535850, Int.ofNat 225320167641,
    Int.ofNat 19485479636, Int.negSucc 159507444700, Int.ofNat 97274383119, Int.ofNat 43383588342, Int.negSucc 83222834851, Int.ofNat 42951599817, Int.ofNat 41898416053, Int.negSucc 45187637176,
    Int.ofNat 5957434247, Int.ofNat 23588983597, Int.negSucc 27641772885, Int.negSucc 15422759944, Int.ofNat 12970734471, Int.negSucc 5962093451, Int.negSucc 9780996222, Int.ofNat 15460144315,
    Int.ofNat 17645698249, Int.negSucc 1530279460, Int.negSucc 3742999457, Int.ofNat 3535210073, Int.negSucc 1324791749, Int.negSucc 10665541692, Int.negSucc 13101465040, Int.negSucc 1600686132,
    Int.ofNat 14186923356, Int.ofNat 19198053828, Int.ofNat 9301149005, Int.negSucc 3273835746, Int.negSucc 8541611651, Int.negSucc 9073436209, Int.negSucc 6124034783, Int.negSucc 3095958150,
    Int.negSucc 1426134501, Int.negSucc 446652519, Int.negSucc 157258052, Int.negSucc 31300701, Int.negSucc 8783144, Int.negSucc 1035204, Int.negSucc 236127, Int.negSucc 12754
],
  [
    Int.ofNat 74664933109240, Int.negSucc 146919101054848, Int.ofNat 139272712269685, Int.negSucc 125421737456871, Int.ofNat 104029522677298, Int.negSucc 74190953328169, Int.ofNat 36155167414788, Int.ofNat 7575795308265,
    Int.negSucc 51844697892497, Int.ofNat 89018062679915, Int.negSucc 110775492340320, Int.ofNat 110744603485284, Int.negSucc 87717963996847, Int.ofNat 47366033244351, Int.negSucc 1596773851964, Int.negSucc 35382092141954,
    Int.ofNat 52567244849864, Int.negSucc 47030711129689, Int.ofNat 25122393731989, Int.ofNat 772642661911, Int.negSucc 18529764231317, Int.ofNat 22140693528553, Int.negSucc 13758999637635, Int.ofNat 1177595353737,
    Int.ofNat 7639812238926, Int.negSucc 8960743802556, Int.ofNat 4532729623135, Int.ofNat 1037278345410, Int.negSucc 3828997025968, Int.ofNat 3035423942727, Int.negSucc 467466679809, Int.negSucc 1435790439061,
    Int.ofNat 1561307200385, Int.negSucc 478869429272, Int.negSucc 553672661854, Int.ofNat 742019890589, Int.negSucc 273034934640, Int.negSucc 248521763615, Int.ofNat 346417844228, Int.negSucc 119213707574,
    Int.negSucc 131618830368, Int.ofNat 168496250798, Int.negSucc 33328505647, Int.negSucc 71934555830, Int.ofNat 84534555876, Int.ofNat 266608361, Int.negSucc 39740333783, Int.ofNat 33571302076,
    Int.ofNat 3561720171, Int.negSucc 25861422762, Int.ofNat 117871714, Int.negSucc 2350668531, Int.negSucc 10985336163, Int.ofNat 2158093068, Int.ofNat 6600569671, Int.ofNat 6845633435,
    Int.ofNat 10860016050, Int.ofNat 5088423923, Int.negSucc 5138151066, Int.negSucc 2422929006, Int.ofNat 344393451, Int.negSucc 11583535797, Int.negSucc 13218213733, Int.ofNat 4155659142,
    Int.ofNat 19234418979, Int.ofNat 16381624391, Int.ofNat 4536777589, Int.negSucc 5171657655, Int.negSucc 10052531273, Int.negSucc 8203992638, Int.negSucc 4948839554, Int.negSucc 2523000882,
    Int.negSucc 888793003, Int.negSucc 338577300, Int.negSucc 73939414, Int.negSucc 22240816, Int.negSucc 2834194, Int.negSucc 690078, Int.negSucc 39889, Int.negSucc 7956
],
  [
    Int.ofNat 15918972356096, Int.negSucc 34054109969231, Int.ofNat 40494636040625, Int.negSucc 50658426135624, Int.ofNat 63433603566165, Int.negSucc 77099633016764, Int.ofNat 89064918772619, Int.negSucc 96179849231304,
    Int.ofNat 95101427677322, Int.negSucc 83404970393390, Int.ofNat 60634864848945, Int.negSucc 29435151691635, Int.negSucc 4422236761310, Int.ofNat 33100912030538, Int.negSucc 49268992903402, Int.ofNat 48993699608509,
    Int.negSucc 33861393734599, Int.ofNat 10807524556013, Int.ofNat 10598912181597, Int.negSucc 22339615910450, Int.ofNat 21572527140913, Int.negSucc 11482553165085, Int.negSucc 892836214404, Int.ofNat 8905685539243,
    Int.negSucc 9638407861714, Int.ofNat 4882809651488, Int.ofNat 1014782347863, Int.negSucc 4205065133360, Int.ofNat 3655154153414, Int.negSucc 953216467777, Int.negSucc 1378336850670, Int.ofNat 1898174151458,
    Int.negSucc 881220867796, Int.negSucc 401369035562, Int.ofNat 890600374711, Int.negSucc 521787573164, Int.negSucc 134465085000, Int.ofNat 424339807391, Int.negSucc 265241144607, Int.negSucc 67202008665,
    Int.ofNat 220953641544, Int.negSucc 124166260624, Int.negSucc 42176396643, Int.ofNat 125116637821, Int.negSucc 54141379923, Int.negSucc 26188903837, Int.ofNat 67908115758, Int.negSucc 27478108278,
    Int.negSucc 26487582051, Int.ofNat 25962473211, Int.negSucc 17506760244, Int.negSucc 22362649981, Int.ofNat 17189664665, Int.ofNat 2153733417, Int.negSucc 8952648732, Int.ofNat 18115511809,
    Int.ofNat 17463702102, Int.negSucc 9342851008, Int.negSucc 7076725423, Int.ofNat 6465580583, Int.negSucc 5396889692, Int.negSucc 16403038910, Int.negSucc 6491238496, Int.ofNat 11334069007,
    Int.ofNat 18745199554, Int.ofNat 13528602114, Int.ofNat 1216017785, Int.negSucc 8784926405, Int.negSucc 9581633696, Int.negSucc 7213523017, Int.negSucc 4115922489, Int.negSucc 1652546814,
    Int.negSucc 682860618, Int.negSucc 164706362, Int.negSucc 53120874, Int.negSucc 7349485, Int.negSucc 1908753, Int.negSucc 118419, Int.negSucc 25141, Int.ofNat 0
],
  [
    Int.negSucc 39226945786905, Int.ofNat 78237078737437, Int.negSucc 77437529939444, Int.ofNat 75497362381537, Int.negSucc 71635649860040, Int.ofNat 64853563833739, Int.negSucc 54284644076440, Int.ofNat 39419403986128,
    Int.negSucc 20628288648915, Int.negSucc 581889635703, Int.ofNat 21363168368012, Int.negSucc 37972516171540, Int.ofNat 46628565605293, Int.negSucc 44924304693743, Int.ofNat 33067551095318, Int.negSucc 14464952403663,
    Int.negSucc 5024664568572, Int.ofNat 19108781635370, Int.negSucc 23600688784135, Int.ofNat 18322094391923, Int.negSucc 7097084424767, Int.negSucc 4112114200369, Int.ofNat 10318358817329, Int.negSucc 9767028494668,
    Int.ofNat 4506159804100, Int.ofNat 1467803234567, Int.negSucc 4663476985247, Int.ofNat 4118956970484, Int.negSucc 1287465233425, Int.negSucc 1351104330866, Int.ofNat 2187473153047, Int.negSucc 1271841314547,
    Int.negSucc 191842510779, Int.ofNat 973642408838, Int.negSucc 767413265084, Int.ofNat 48672575995, Int.ofNat 430239802679, Int.negSucc 399257985187, Int.ofNat 44163303286, Int.ofNat 215728444009,
    Int.negSucc 198911887324, Int.ofNat 17410109702, Int.ofNat 128986533613, Int.negSucc 95396467448, Int.ofNat 1988971760, Int.ofNat 76356868273, Int.negSucc 49130378503, Int.negSucc 16253855459,
    Int.ofNat 36350701140, Int.negSucc 24973079196, Int.negSucc 24827545419, Int.ofNat 17732878044, Int.negSucc 393638854, Int.negSucc 11312087039, Int.ofNat 15836462650, Int.ofNat 19016960226,
    Int.negSucc 2949931095, Int.negSucc 5459487932, Int.ofNat 2446526326, Int.negSucc 2354373531, Int.negSucc 9538630093, Int.negSucc 11666530221, Int.negSucc 1656785562, Int.ofNat 14399428010,
    Int.ofNat 20186698404, Int.ofNat 9342902241, Int.negSucc 4343909965, Int.negSucc 9237880470, Int.negSucc 9458805525, Int.negSucc 6149952151, Int.negSucc 2864235282, Int.negSucc 1288471547,
    Int.negSucc 345985522, Int.negSucc 119708948, Int.negSucc 18066980, Int.negSucc 5001997, Int.negSucc 334157, Int.negSucc 75423, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7668826275796, Int.negSucc 14334880788451, Int.ofNat 11294897187232, Int.negSucc 6268582520092, Int.negSucc 665356738205, Int.ofNat 9178058241747, Int.negSucc 18688916585587, Int.ofNat 28160924174875,
    Int.negSucc 36198012874186, Int.ofNat 41094618118292, Int.negSucc 41273003405342, Int.ofNat 35736839091320, Int.negSucc 24706140160731, Int.ofNat 9939149212356, Int.ofNat 5365364547280, Int.negSucc 17349577421040,
    Int.ofNat 22818651732620, Int.negSucc 20544969981448, Int.ofNat 12060563893383, Int.negSucc 1128999427556, Int.negSucc 7696716263140, Int.ofNat 11246365368397, Int.negSucc 8998905243557, Int.ofNat 3268532711424,
    Int.ofNat 2412052540807, Int.negSucc 5162540380127, Int.ofNat 4327736455649, Int.negSucc 1340905825478, Int.negSucc 1453002631924, Int.ofNat 2449208347854, Int.negSucc 1583139018932, Int.negSucc 13934296130,
    Int.ofNat 1040208986470, Int.negSucc 999955117850, Int.ofNat 254058073247, Int.ofNat 397492581560, Int.negSucc 529097355632, Int.ofNat 194547826986, Int.ofNat 166778517810, Int.negSucc 264996357258,
    Int.ofNat 113821207011, Int.ofNat 90405364169, Int.negSucc 131313143026, Int.ofNat 58926077024, Int.ofNat 51732723708, Int.negSucc 66281484091, Int.ofNat 20225761010, Int.ofNat 23061470210,
    Int.negSucc 36529140673, Int.negSucc 5302816445, Int.ofNat 7191431347, Int.negSucc 12023451329, Int.ofNat 2745093560, Int.ofNat 11867026868, Int.ofNat 4927343161, Int.ofNat 8387634946,
    Int.ofNat 6777227482, Int.negSucc 6907393194, Int.negSucc 6348402936, Int.ofNat 1420949066, Int.negSucc 9388130724, Int.negSucc 13150652244, Int.ofNat 4903374114, Int.ofNat 20812974780,
    Int.ofNat 16437929600, Int.ofNat 3258299978, Int.negSucc 6238145097, Int.negSucc 10885246317, Int.negSucc 8326137714, Int.negSucc 4611175867, Int.negSucc 2269871590, Int.negSucc 685138966,
    Int.negSucc 254538041, Int.negSucc 42133444, Int.negSucc 12429570, Int.negSucc 897343, Int.negSucc 215095, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15998380871532, Int.negSucc 32296653516306, Int.ofNat 33107221178422, Int.negSucc 34225308491723, Int.ofNat 35266765406994, Int.negSucc 35735544464872, Int.ofNat 35005017285569, Int.negSucc 32449733884868,
    Int.ofNat 27551588176524, Int.negSucc 20125571809983, Int.ofNat 10517848450909, Int.ofNat 249980523958, Int.negSucc 10494156667557, Int.ofNat 18198016530055, Int.negSucc 21526085842966, Int.ofNat 19594839366797,
    Int.negSucc 12939041238103, Int.ofNat 3698853999744, Int.ofNat 5082619378148, Int.negSucc 10460491101266, Int.ofNat 10951966763439, Int.negSucc 7077316359451, Int.ofNat 1225113359938, Int.ofNat 3687541785438,
    Int.negSucc 5560779544041, Int.ofNat 4198924346478, Int.negSucc 1062684969238, Int.negSucc 1703170040812, Int.ofNat 2666824308753, Int.negSucc 1768203531842, Int.ofNat 79932046267, Int.ofNat 1098811807143,
    Int.negSucc 1182398209479, Int.ofNat 427888609446, Int.ofNat 353739848998, Int.negSucc 629822655176, Int.ofNat 337883393493, Int.ofNat 104653220775, Int.negSucc 317780942920, Int.ofNat 212094152369,
    Int.ofNat 36979877942, Int.negSucc 162613642083, Int.ofNat 126554938731, Int.ofNat 17454407932, Int.negSucc 84917689679, Int.ofNat 66609336857, Int.ofNat 2531690542, Int.negSucc 54525010076,
    Int.ofNat 24532590383, Int.negSucc 294275701, Int.negSucc 31216607479, Int.ofNat 17321871057, Int.ofNat 12851985627, Int.negSucc 11869382800, Int.ofNat 14690783036, Int.ofNat 20839389960,
    Int.negSucc 11548161264, Int.negSucc 12111356083, Int.ofNat 7274322803, Int.negSucc 4085439857, Int.negSucc 16625597593, Int.negSucc 4765120196, Int.ofNat 13765700177, Int.ofNat 19244850686,
    Int.ofNat 12485292745, Int.negSucc 316056912, Int.negSucc 10424037886, Int.negSucc 10026203400, Int.negSucc 6857916516, Int.negSucc 3722001564, Int.negSucc 1278092383, Int.negSucc 510539019,
    Int.negSucc 93266603, Int.negSucc 29308883, Int.negSucc 2295747, Int.negSucc 583830, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10354076498726, Int.ofNat 20358239688271, Int.negSucc 19284651939079, Int.ofNat 17407245309943, Int.negSucc 14629716661426, Int.ofNat 10869454635946, Int.negSucc 6126628348503, Int.ofNat 551708751083,
    Int.ofNat 5488935140222, Int.negSucc 11365803719612, Int.ofNat 16232970140765, Int.negSucc 19127007235951, Int.ofNat 19241869899692, Int.negSucc 16185268022667, Int.ofNat 10323934771318, Int.negSucc 2819363048166,
    Int.negSucc 4464169106762, Int.ofNat 9581513349952, Int.negSucc 11097696939746, Int.ofNat 8844841714716, Int.negSucc 3964262864087, Int.negSucc 1358180309486, Int.ofNat 4982715786945, Int.negSucc 5641730044401,
    Int.ofNat 3633262862252, Int.negSucc 427009374245, Int.negSucc 2114543969715, Int.ofNat 2844381296015, Int.negSucc 1822217961634, Int.ofNat 69050641111, Int.ofNat 1174589047246, Int.negSucc 1321345854161,
    Int.ofNat 569819119003, Int.ofNat 299073442065, Int.negSucc 690631807147, Int.ofNat 458248091449, Int.ofNat 23113717582, Int.negSucc 333181798150, Int.ofNat 287026315944, Int.negSucc 25131880122,
    Int.negSucc 163205242132, Int.ofNat 174541905531, Int.negSucc 20498197011, Int.negSucc 86528064648, Int.ofNat 95322196912, Int.negSucc 17138543479, Int.negSucc 57996539381, Int.ofNat 42771872695,
    Int.negSucc 6771732176, Int.negSucc 40022854458, Int.ofNat 20521038625, Int.ofNat 11956313950, Int.negSucc 14936967543, Int.ofNat 14576863413, Int.ofNat 22504867237, Int.negSucc 6838821195,
    Int.negSucc 9651116296, Int.ofNat 3433641635, Int.negSucc 3147876520, Int.negSucc 10391548374, Int.negSucc 9198223984, Int.ofNat 1220225662, Int.ofNat 15889227988, Int.ofNat 20301215202,
    Int.ofNat 7564281390, Int.negSucc 7075570648, Int.negSucc 10357716337, Int.negSucc 9341582485, Int.negSucc 5654586176, Int.negSucc 2243272696, Int.negSucc 965344878, Int.negSucc 196046434,
    Int.negSucc 65617333, Int.negSucc 5601257, Int.negSucc 1509907, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3974799543884, Int.ofNat 8231623006567, Int.negSucc 9054812215205, Int.ofNat 10355607680656, Int.negSucc 12008404205305, Int.ofNat 13826417201070, Int.negSucc 15531841983286, Int.ofNat 16786117695670,
    Int.negSucc 17181153399735, Int.ofNat 16348224772320, Int.negSucc 13996309460809, Int.ofNat 10108349506655, Int.negSucc 4963923079435, Int.negSucc 704489764998, Int.ofNat 5904922050018, Int.negSucc 9468306425035,
    Int.ofNat 10552503230291, Int.negSucc 8841327306212, Int.ofNat 4946520015688, Int.negSucc 146006815456, Int.negSucc 3858726134588, Int.ofNat 5765536122431, Int.negSucc 5091690112629, Int.ofNat 2517889672703,
    Int.ofNat 550303988012, Int.negSucc 2626021207263, Int.ofNat 2923998068968, Int.negSucc 1685184346223, Int.negSucc 101681363349, Int.ofNat 1317748448200, Int.negSucc 1438658081974, Int.ofNat 661284173675,
    Int.ofNat 270715053222, Int.negSucc 751810043598, Int.ofNat 572503221201, Int.negSucc 71088721851, Int.negSucc 324577736693, Int.ofNat 357320389957, Int.negSucc 107557858329, Int.negSucc 130946614925,
    Int.ofNat 206458054851, Int.negSucc 77676522449, Int.negSucc 56909142404, Int.ofNat 108703866259, Int.negSucc 48338681836, Int.negSucc 33740229951, Int.ofNat 47394451526, Int.negSucc 27341918542,
    Int.negSucc 27061817681, Int.ofNat 19835932814, Int.negSucc 2454088159, Int.negSucc 4016278227, Int.ofNat 16377929911, Int.ofNat 8292161894, Int.ofNat 1779174043, Int.ofNat 4583556465,
    Int.negSucc 5908648582, Int.negSucc 9669408685, Int.ofNat 559050939, Int.negSucc 6794273646, Int.negSucc 11133271907, Int.ofNat 7563466630, Int.ofNat 23163553729, Int.ofNat 15091137999,
    Int.negSucc 459586765, Int.negSucc 8398235319, Int.negSucc 11488261624, Int.negSucc 7903472705, Int.negSucc 3697626071, Int.negSucc 1718867692, Int.negSucc 391405303, Int.negSucc 139537527,
    Int.negSucc 13045029, Int.negSucc 3724437, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 7158784693864, Int.negSucc 14255326219741, Int.ofNat 14071717754218, Int.negSucc 13680944406197, Int.ofNat 13012946727705, Int.negSucc 11924596594120, Int.ofNat 10326195114713, Int.negSucc 8102231994213,
    Int.ofNat 5269122316807, Int.negSucc 1896042406214, Int.negSucc 1727962995021, Int.ofNat 5223210800701, Int.negSucc 8013398647405, Int.ofNat 9577463304671, Int.negSucc 9452136611710, Int.ofNat 7568288430625,
    Int.negSucc 4225166865920, Int.ofNat 253237595684, Int.ofNat 3309890105066, Int.negSucc 5411657761343, Int.ofNat 5510516799466, Int.negSucc 3724483573149, Int.ofNat 929172500248, Int.ofNat 1676168868526,
    Int.negSucc 3035247699984, Int.ofNat 2768808678039, Int.negSucc 1294415123657, Int.negSucc 445615050421, Int.ofNat 1503761297232, Int.negSucc 1495378985083, Int.ofNat 648900670565, Int.ofNat 314943469862,
    Int.negSucc 827883373767, Int.ofNat 663746171382, Int.negSucc 132949675583, Int.negSucc 329284997173, Int.ofNat 428842202753, Int.negSucc 191305684626, Int.negSucc 99278256367, Int.ofNat 240775400956,
    Int.negSucc 145303850461, Int.negSucc 15010970290, Int.ofNat 124707391350, Int.negSucc 93288077347, Int.ofNat 881485321, Int.ofNat 52482510331, Int.negSucc 60638690926, Int.negSucc 3498053002,
    Int.ofNat 26252762472, Int.negSucc 27929844648, Int.ofNat 6641021914, Int.ofNat 24948235771, Int.negSucc 9427026859, Int.ofNat 6088017225, Int.ofNat 21717768316, Int.negSucc 12010875819,
    Int.negSucc 18115512241, Int.ofNat 7931349295, Int.negSucc 1758918260, Int.negSucc 16998213019, Int.negSucc 1420730738, Int.ofNat 18810237647, Int.ofNat 19301603154, Int.ofNat 8623754123,
    Int.negSucc 3640631846, Int.negSucc 12418861927, Int.negSucc 10049279561, Int.negSucc 5707729414, Int.negSucc 2877253910, Int.negSucc 742246245, Int.negSucc 281915860, Int.negSucc 29025002,
    Int.negSucc 8770449, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 867505571835, Int.ofNat 1575691185587, Int.negSucc 1074111873689, Int.ofNat 261396204155, Int.ofNat 869873258312, Int.negSucc 2252718882493, Int.ofNat 3836842325975, Int.negSucc 5468905105370,
    Int.ofNat 6997093011615, Int.negSucc 8161369554704, Int.ofNat 8738533460809, Int.negSucc 8464394447035, Int.ofNat 7233441674440, Int.negSucc 5037451779910, Int.ofNat 2165474101288, Int.ofNat 938537897456,
    Int.negSucc 3598205509823, Int.ofNat 5220912189497, Int.negSucc 5354507699082, Int.ofNat 4029613524123, Int.negSucc 1682353980789, Int.negSucc 828793052734, Int.ofNat 2634223041497, Int.negSucc 3128967657113,
    Int.ofNat 2291305688370, Int.negSucc 675507361648, Int.negSucc 890395285087, Int.ofNat 1662939367614, Int.negSucc 1447454408328, Int.ofNat 526326273059, Int.ofNat 421920720623, Int.negSucc 892833518318,
    Int.ofNat 703344503241, Int.negSucc 147196194750, Int.negSucc 348366819477, Int.ofNat 477207316722, Int.negSucc 246817592188, Int.negSucc 79620015462, Int.ofNat 268501073923, Int.negSucc 194247927020,
    Int.ofNat 17485476259, Int.ofNat 136494769520, Int.negSucc 130489322948, Int.ofNat 26414086356, Int.ofNat 58308995823, Int.negSucc 84653990770, Int.ofNat 14049445512, Int.ofNat 32411621749,
    Int.negSucc 47397011987, Int.ofNat 9600972949, Int.ofNat 32014135002, Int.negSucc 16327515097, Int.ofNat 6000027527, Int.ofNat 27909603643, Int.negSucc 10554498023, Int.negSucc 18337715042,
    Int.ofNat 6671898687, Int.negSucc 1293456923, Int.negSucc 13526829823, Int.negSucc 5943702174, Int.ofNat 7962752852, Int.ofNat 18051188867, Int.ofNat 17971762189, Int.ofNat 3502123366,
    Int.negSucc 11115416173, Int.negSucc 11398722816, Int.negSucc 8216240045, Int.negSucc 4516491252, Int.negSucc 1336736352, Int.negSucc 541158219, Int.negSucc 61745665, Int.negSucc 19733510,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3600257226111, Int.ofNat 7249780141695, Int.negSucc 7349079161709, Int.ofNat 7504464625695, Int.negSucc 7623613428824, Int.ofNat 7672069149009, Int.negSucc 7518660691339, Int.ofNat 7106971746347,
    Int.negSucc 6303113350713, Int.ofNat 5091255321463, Int.negSucc 3423405609125, Int.ofNat 1430352394354, Int.ofNat 747393124158, Int.negSucc 2775095786617, Int.ofNat 4351541903807, Int.negSucc 5100492202422,
    Int.ofNat 4852676252082, Int.negSucc 3581208272624, Int.ofNat 1604478337027, Int.ofNat 574440527935, Int.negSucc 2310026543290, Int.ofNat 3095652529732, Int.negSucc 2741545692829, Int.ofNat 1472755928189,
    Int.ofNat 110812438852, Int.negSucc 1350186096834, Int.ofNat 1745364892424, Int.negSucc 1282499547317, Int.ofNat 307122656875, Int.ofNat 573907843770, Int.negSucc 949392692149, Int.ofNat 700935459749,
    Int.negSucc 130370550397, Int.negSucc 371632535912, Int.ofNat 506913105238, Int.negSucc 281346122711, Int.negSucc 55994903009, Int.ofNat 276691488767, Int.negSucc 225411802828, Int.ofNat 48658155680,
    Int.ofNat 126565582476, Int.negSucc 147738229989, Int.ofNat 51398677933, Int.ofNat 49014254913, Int.negSucc 88889519707, Int.ofNat 27575156165, Int.ofNat 21507040355, Int.negSucc 50390837968,
    Int.ofNat 14651548440, Int.ofNat 24999299714, Int.negSucc 12674163258, Int.ofNat 10149881147, Int.ofNat 18631553643, Int.negSucc 5932541850, Int.negSucc 5457347018, Int.negSucc 892044477,
    Int.negSucc 9308313894, Int.negSucc 3597275378, Int.negSucc 3723464571, Int.negSucc 5287265437, Int.ofNat 11581382269, Int.ofNat 24432329642, Int.ofNat 11421633141, Int.negSucc 6774109804,
    Int.negSucc 11093394123, Int.negSucc 10958314290, Int.negSucc 6623710518, Int.negSucc 2285219511, Int.negSucc 986800963, Int.negSucc 125677995, Int.negSucc 42456946, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2031308827587, Int.negSucc 3980403368520, Int.ofNat 3774943809306, Int.negSucc 3391071202735, Int.ofNat 2860052300656, Int.negSucc 2126113430171, Int.ofNat 1232303427820, Int.negSucc 153511865593,
    Int.negSucc 1019288477065, Int.ofNat 2241984420925, Int.negSucc 3348863825425, Int.ofNat 4220738368506, Int.negSucc 4654726845961, Int.ofNat 4543587691906, Int.negSucc 3792290476901, Int.ofNat 2480782172770,
    Int.negSucc 787866447312, Int.negSucc 938088829441, Int.ofNat 2313467998270, Int.negSucc 2982734861250, Int.ofNat 2776859842137, Int.negSucc 1790486561362, Int.ofNat 377351762116, Int.ofNat 937887861868,
    Int.negSucc 1700264509674, Int.ofNat 1659283602197, Int.negSucc 960970510035, Int.negSucc 24782438744, Int.ofNat 770707077111, Int.negSucc 996685834741, Int.ofNat 654642524510, Int.negSucc 63621120945,
    Int.negSucc 421652241816, Int.ofNat 544248137401, Int.negSucc 307613811207, Int.negSucc 40794558180, Int.ofNat 285598451681, Int.negSucc 262195409885, Int.ofNat 88075151229, Int.ofNat 107784942881,
    Int.negSucc 161636636905, Int.ofNat 89562633278, Int.ofNat 22908797857, Int.negSucc 89575239316, Int.ofNat 50249388939, Int.negSucc 5356103443, Int.negSucc 45981289987, Int.ofNat 32363367203,
    Int.ofNat 3969078237, Int.negSucc 10986196021, Int.ofNat 24340494829, Int.ofNat 3632577809, Int.negSucc 5660418461, Int.ofNat 14027212892, Int.negSucc 7518212131, Int.negSucc 21884530854,
    Int.ofNat 5913507095, Int.ofNat 2324824136, Int.negSucc 15147757652, Int.ofNat 3079863549, Int.ofNat 25094345529, Int.ofNat 17588065385, Int.ofNat 725998708, Int.negSucc 8382800989,
    Int.negSucc 13401313816, Int.negSucc 9025231033, Int.negSucc 3705601099, Int.negSucc 1708613802, Int.negSucc 244915622, Int.negSucc 87411360, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1204965951918, Int.negSucc 2453019168543, Int.ofNat 2612138125384, Int.negSucc 2841643009495, Int.ofNat 3153564799258, Int.negSucc 3481640120323, Int.ofNat 3813451879642, Int.negSucc 4057599541321,
    Int.ofNat 4178171174658, Int.negSucc 4071471661783, Int.ofNat 3706526228942, Int.negSucc 3016117743089, Int.ofNat 2039127117087, Int.negSucc 818856872697, Int.negSucc 476342118746, Int.ofNat 1670376759481,
    Int.negSucc 2516599460199, Int.ofNat 2839999148911, Int.negSucc 2534099956248, Int.ofNat 1665917614819, Int.negSucc 463193623457, Int.negSucc 734197905236, Int.ofNat 1545593376797, Int.negSucc 1753506870746,
    Int.ofNat 1302930962982, Int.negSucc 462784462486, Int.negSucc 429933780316, Int.ofNat 956274087343, Int.negSucc 972720198205, Int.ofNat 523012006347, Int.ofNat 77293538094, Int.negSucc 506305354073,
    Int.ofNat 572393364772, Int.negSucc 301387651762, Int.negSucc 65665944364, Int.ofNat 316075100528, Int.negSucc 298277321395, Int.ofNat 115980491020, Int.ofNat 107492875331, Int.negSucc 186050884934,
    Int.ofNat 127260598820, Int.ofNat 733608731, Int.negSucc 100954952673, Int.ofNat 80230342371, Int.negSucc 28002671169, Int.negSucc 47749796923, Int.ofNat 55125235353, Int.negSucc 16896157403,
    Int.negSucc 17395994547, Int.ofNat 42150193404, Int.negSucc 4275622181, Int.negSucc 10730686673, Int.ofNat 27282132403, Int.negSucc 8310798155, Int.negSucc 29354491458, Int.ofNat 9135861976,
    Int.ofNat 5419080553, Int.negSucc 17284074038, Int.negSucc 2595437656, Int.ofNat 18804010538, Int.ofNat 19500487988, Int.ofNat 10427712029, Int.negSucc 3022340332, Int.negSucc 14755521172,
    Int.negSucc 11326343817, Int.negSucc 5692648891, Int.negSucc 2806919948, Int.negSucc 457235879, Int.negSucc 172325252, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1714882311993, Int.ofNat 3423115379393, Int.negSucc 3357167717074, Int.ofNat 3263861645528, Int.negSucc 3084958135791, Int.ofNat 2842067898715, Int.negSucc 2473483373372, Int.ofNat 2002557872001,
    Int.negSucc 1383872341868, Int.ofNat 665108644649, Int.ofNat 153777257449, Int.negSucc 977619661037, Int.ofNat 1743166594454, Int.negSucc 2316460851077, Int.ofNat 2604611884223, Int.negSucc 2512693764312,
    Int.ofNat 2021060160826, Int.negSucc 1194716674742, Int.ofNat 176547300275, Int.ofNat 787833157379, Int.negSucc 1483364679992, Int.ofNat 1693737411164, Int.negSucc 1407501004509, Int.ofNat 702521854194,
    Int.ofNat 119457977728, Int.negSucc 787318012724, Int.ofNat 1031517430077, Int.negSucc 826743462255, Int.ofNat 297856630023, Int.ofNat 257807018359, Int.negSucc 584061774618, Int.ofNat 554092968103,
    Int.negSucc 241618976696, Int.negSucc 123902437577, Int.ofNat 351867302660, Int.negSucc 307855896046, Int.ofNat 113127272573, Int.ofNat 122777886876, Int.negSucc 207877656306, Int.ofNat 143550521251,
    Int.negSucc 5044959772, Int.negSucc 111822147473, Int.ofNat 100278892190, Int.negSucc 36400291602, Int.negSucc 53178699013, Int.ofNat 65610837597, Int.negSucc 26902818370, Int.negSucc 22088185418,
    Int.ofNat 50825576021, Int.negSucc 4094601106, Int.negSucc 13249131300, Int.ofNat 27407378331, Int.negSucc 5792661296, Int.negSucc 24325098117, Int.ofNat 5722027446, Int.negSucc 216062432,
    Int.negSucc 11571379547, Int.negSucc 1753643435, Int.ofNat 7188533871, Int.ofNat 16035719049, Int.ofNat 20231170104, Int.ofNat 4348938083, Int.negSucc 14100819515, Int.negSucc 12902607952,
    Int.negSucc 8270182045, Int.negSucc 4369774655, Int.negSucc 818220952, Int.negSucc 325503255, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31668524121, Int.negSucc 20637699689, Int.negSucc 82488508326, Int.ofNat 268056700355, Int.negSucc 508440078765, Int.ofNat 816596307857, Int.negSucc 1157421444176, Int.ofNat 1524958510047,
    Int.negSucc 1870819317482, Int.ofNat 2163527633826, Int.negSucc 2344743700111, Int.ofNat 2367497185661, Int.negSucc 2189752553145, Int.ofNat 1786845343903, Int.negSucc 1182792592492, Int.ofNat 424921200568,
    Int.ofNat 363218496270, Int.negSucc 1062432185943, Int.ofNat 1505267404380, Int.negSucc 1609646909203, Int.ofNat 1318046820764, Int.negSucc 733166416941, Int.negSucc 3281354651, Int.ofNat 635392043082,
    Int.negSucc 993401134996, Int.ofNat 944136879386, Int.negSucc 569772406510, Int.ofNat 22063443144, Int.ofNat 430442585615, Int.negSucc 619840109025, Int.ofNat 490423119739, Int.negSucc 145267176838,
    Int.negSucc 188630707690, Int.ofNat 373441795814, Int.negSucc 295118678575, Int.ofNat 91321600126, Int.ofNat 134215313776, Int.negSucc 214836870930, Int.ofNat 146031523600, Int.negSucc 6444340474,
    Int.negSucc 108498681645, Int.ofNat 104917464417, Int.negSucc 43838946992, Int.negSucc 49178526576, Int.ofNat 61723553924, Int.negSucc 31873178126, Int.negSucc 12924659988, Int.ofNat 46394457780,
    Int.negSucc 6952940620, Int.negSucc 5060296315, Int.ofNat 20238892266, Int.negSucc 7292403458, Int.negSucc 8761355663, Int.ofNat 895783365, Int.negSucc 14321092877, Int.negSucc 2352141816,
    Int.ofNat 5348148649, Int.negSucc 5620192913, Int.ofNat 8500662795, Int.ofNat 27356249520, Int.ofNat 12075861338, Int.negSucc 10643236025, Int.negSucc 12985391649, Int.negSucc 11332157037,
    Int.negSucc 6434847541, Int.negSucc 1404192086, Int.negSucc 589424813, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1039681019735, Int.negSucc 2082974146850, Int.ofNat 2100432507948, Int.negSucc 2116693504634, Int.ofNat 2129164194064, Int.negSucc 2115604890258, Int.ofNat 2064684104389, Int.negSucc 1950931597189,
    Int.ofNat 1759621105610, Int.negSucc 1472964578418, Int.ofNat 1086706538191, Int.negSucc 610082693072, Int.ofNat 68404208850, Int.ofNat 484257616718, Int.negSucc 987468103924, Int.ofNat 1351866489229,
    Int.negSucc 1518733223734, Int.ofNat 1421681979904, Int.negSucc 1083352296507, Int.ofNat 534006415578, Int.ofNat 75159492508, Int.negSucc 631137244934, Int.ofNat 945465540122, Int.negSucc 975253062801,
    Int.ofNat 682740634324, Int.negSucc 220012926777, Int.negSucc 266343182057, Int.ofNat 574007770498, Int.negSucc 604964054957, Int.ofNat 386527349723, Int.negSucc 24703404729, Int.negSucc 263563226698,
    Int.ofNat 388836824797, Int.negSucc 277141727811, Int.ofNat 62937326967, Int.ofNat 149737164886, Int.negSucc 220403256653, Int.ofNat 153721052704, Int.negSucc 12860422330, Int.negSucc 103356047037,
    Int.ofNat 109456678610, Int.negSucc 62020922133, Int.negSucc 35278942952, Int.ofNat 60275187869, Int.negSucc 44102441363, Int.ofNat 6059804588, Int.ofNat 38870402445, Int.negSucc 20886901591,
    Int.ofNat 12070722625, Int.ofNat 17683072675, Int.negSucc 16823264125, Int.ofNat 7055825526, Int.ofNat 577175499, Int.negSucc 29801509007, Int.ofNat 4415595579, Int.ofNat 13899900773,
    Int.negSucc 14764856729, Int.ofNat 587825172, Int.ofNat 29307921425, Int.ofNat 17804965619, Int.negSucc 4055937430, Int.negSucc 10864384234, Int.negSucc 14588148469, Int.negSucc 8939080513,
    Int.negSucc 2312105951, Int.negSucc 1023737834, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 474752117259, Int.ofNat 932724972572, Int.negSucc 873629488178, Int.ofNat 778298296646, Int.negSucc 637684895464, Int.ofNat 455966275392, Int.negSucc 229533387983, Int.negSucc 35586486973,
    Int.ofNat 328904526369, Int.negSucc 637486349112, Int.ofNat 928541902325, Int.negSucc 1181623485564, Int.ofNat 1342467686338, Int.negSucc 1396748044419, Int.ofNat 1288798938302, Int.negSucc 1042852020184,
    Int.ofNat 638045901209, Int.negSucc 168769270639, Int.negSucc 332275628484, Int.ofNat 718564567694, Int.negSucc 949275762076, Int.ofNat 921379639830, Int.negSucc 680246521730, Int.ofNat 263452694658,
    Int.ofNat 178031391083, Int.negSucc 514731794612, Int.ofNat 637477080627, Int.negSucc 509683352844, Int.ofNat 217204404123, Int.ofNat 128325965532, Int.negSucc 350416069016, Int.ofNat 395505713644,
    Int.negSucc 236302385945, Int.ofNat 12255787989, Int.ofNat 189008604984, Int.negSucc 236221907314, Int.ofNat 157509511993, Int.negSucc 9593195234, Int.negSucc 116684667291, Int.ofNat 124438290469,
    Int.negSucc 78655525598, Int.negSucc 27737777517, Int.ofNat 72440143704, Int.negSucc 63229061919, Int.ofNat 17912809034, Int.ofNat 40054073493, Int.negSucc 39175396427, Int.ofNat 27086076588,
    Int.ofNat 24280518382, Int.negSucc 29892289549, Int.ofNat 13659468085, Int.ofNat 5667157417, Int.negSucc 37656778399, Int.ofNat 5387789091, Int.ofNat 17131323425, Int.negSucc 17185489674,
    Int.negSucc 3126247643, Int.ofNat 25012972682, Int.ofNat 19291861239, Int.ofNat 5209511286, Int.negSucc 6182947116, Int.negSucc 17537369479, Int.negSucc 11667061543, Int.negSucc 3654226814,
    Int.negSucc 1706229723, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 434749245558, Int.ofNat 875205582969, Int.negSucc 914841166565, Int.ofNat 961575690303, Int.negSucc 1035152370526, Int.ofNat 1101818822023, Int.negSucc 1179216971868, Int.ofNat 1224407761953,
    Int.negSucc 1254496192541, Int.ofNat 1218535943657, Int.negSucc 1138590159382, Int.ofNat 964080580846, Int.negSucc 733413959051, Int.ofNat 412192039276, Int.negSucc 67711481214, Int.negSucc 304956894926,
    Int.ofNat 612088207387, Int.negSucc 838963728504, Int.ofNat 901358287875, Int.negSucc 808602824198, Int.ofNat 544480018254, Int.negSucc 185596222489, Int.negSucc 198087739663, Int.ofNat 492592720625,
    Int.negSucc 622293512221, Int.ofNat 549739277172, Int.negSucc 305139876542, Int.negSucc 9014800435, Int.ofNat 288064343107, Int.negSucc 403795093455, Int.ofNat 357833376311, Int.negSucc 146491287249,
    Int.negSucc 70654934265, Int.ofNat 237182756090, Int.negSucc 243724885561, Int.ofNat 132754815464, Int.ofNat 18612682141, Int.negSucc 142207316138, Int.ofNat 137391587605, Int.negSucc 75078558874,
    Int.negSucc 37098578464, Int.ofNat 87584778875, Int.negSucc 75555426040, Int.ofNat 14537033420, Int.ofNat 49127030510, Int.negSucc 47815188348, Int.ofNat 31302384362, Int.ofNat 32108813090,
    Int.negSucc 37297194492, Int.ofNat 11220483079, Int.ofNat 10838198735, Int.negSucc 34192939274, Int.ofNat 2318121050, Int.ofNat 10841808622, Int.negSucc 13422947717, Int.ofNat 380201330,
    Int.ofNat 15571648202, Int.ofNat 15461818069, Int.ofNat 15797919873, Int.ofNat 760283867, Int.negSucc 19498085739, Int.negSucc 14217344403, Int.negSucc 5545665822, Int.negSucc 2729967557,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 484749905765, Int.negSucc 970732018870, Int.ofNat 944096259783, Int.negSucc 917048048441, Int.ofNat 856447344955, Int.negSucc 788018329821, Int.ofNat 677397312411, Int.negSucc 551304218760,
    Int.ofNat 377932950539, Int.negSucc 189663420635, Int.negSucc 37008756072, Int.ofNat 258804694189, Int.negSucc 486478857532, Int.ofNat 665042371159, Int.negSucc 796551276644, Int.ofNat 825452595610,
    Int.negSucc 763966766042, Int.ofNat 580511950856, Int.negSucc 323587453095, Int.ofNat 5811042513, Int.ofNat 285206966430, Int.negSucc 509671166377, Int.ofNat 591706064833, Int.negSucc 523688908234,
    Int.ofNat 318522216523, Int.negSucc 34930614932, Int.negSucc 218756302985, Int.ofNat 389040804814, Int.negSucc 379338597161, Int.ofNat 256341544648, Int.negSucc 25393848823, Int.negSucc 158536400142,
    Int.ofNat 259675708108, Int.negSucc 219699281009, Int.ofNat 81653063891, Int.ofNat 60466534018, Int.negSucc 156781142251, Int.ofNat 132149796239, Int.negSucc 55183104924, Int.negSucc 53722542535,
    Int.ofNat 90324569826, Int.negSucc 73013149145, Int.ofNat 6712688678, Int.ofNat 54836932600, Int.negSucc 43288277228, Int.ofNat 27816285292, Int.ofNat 30372103852, Int.negSucc 34556481378,
    Int.ofNat 9076224252, Int.ofNat 9375719515, Int.negSucc 24412900918, Int.ofNat 657552106, Int.negSucc 3233030739, Int.negSucc 7413809993, Int.ofNat 10530137498, Int.ofNat 4111078076,
    Int.ofNat 7236674834, Int.ofNat 25644412357, Int.ofNat 8839803637, Int.negSucc 19711057158, Int.negSucc 16010611094, Int.negSucc 8084062197, Int.negSucc 4194828198, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55315447007, Int.negSucc 127397168778, Int.ofNat 149040596364, Int.negSucc 203528463277, Int.ofNat 260216181427, Int.negSucc 346543663383, Int.ofNat 427563056541, Int.negSucc 529608275892,
    Int.ofNat 610935581730, Int.negSucc 696648324586, Int.ofNat 737551941514, Int.negSucc 759999085230, Int.ofNat 711589122062, Int.negSucc 626907215405, Int.ofNat 461330325398, Int.negSucc 267053410724,
    Int.ofNat 20805807914, Int.ofNat 206291148604, Int.negSucc 412757825654, Int.ofNat 530625924917, Int.negSucc 552276255949, Int.ofNat 458633198700, Int.negSucc 264367834192, Int.ofNat 31250133095,
    Int.ofNat 208151865416, Int.negSucc 346735138975, Int.ofNat 392655351102, Int.negSucc 284660064152, Int.ofNat 116847347680, Int.ofNat 89237103522, Int.negSucc 218775489808, Int.ofNat 250081746698,
    Int.negSucc 169228095310, Int.ofNat 27387165901, Int.ofNat 95101609096, Int.negSucc 157052716039, Int.ofNat 113011531146, Int.negSucc 37467285353, Int.negSucc 63777350467, Int.ofNat 84549540067,
    Int.negSucc 64152738244, Int.ofNat 7650765321, Int.ofNat 51496878911, Int.negSucc 37546246493, Int.ofNat 27237737115, Int.ofNat 18965056311, Int.negSucc 27050961771, Int.ofNat 15885286439,
    Int.negSucc 143912072, Int.negSucc 18141743398, Int.ofNat 5082205884, Int.negSucc 18008210232, Int.negSucc 4137908425, Int.ofNat 22929699847, Int.negSucc 5393874839, Int.negSucc 2404276561,
    Int.ofNat 32515833646, Int.ofNat 16198543401, Int.negSucc 17514618340, Int.negSucc 16359962230, Int.negSucc 11322827553, Int.negSucc 6192365435, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 346421790222, Int.ofNat 680352014545, Int.negSucc 694152588348, Int.ofNat 680762850080, Int.negSucc 689533792295, Int.ofNat 664786389728, Int.negSucc 654310115483, Int.ofNat 601333572163,
    Int.negSucc 552810001160, Int.ofNat 454244165324, Int.negSucc 353174933020, Int.ofNat 203735431564, Int.negSucc 55499686306, Int.negSucc 120808853914, Int.ofNat 275148817346, Int.negSucc 415591810899,
    Int.ofNat 501352769400, Int.negSucc 524816340734, Int.ofNat 474306044639, Int.negSucc 342798745152, Int.ofNat 166840714732, Int.ofNat 47739107282, Int.negSucc 222903945306, Int.ofNat 354624505470,
    Int.negSucc 369934075521, Int.ofNat 305133164029, Int.negSucc 142931088253, Int.negSucc 28626013385, Int.ofNat 185121459370, Int.negSucc 245506865005, Int.ofNat 220120636071, Int.negSucc 107756621441,
    Int.negSucc 26321120554, Int.ofNat 121356266177, Int.negSucc 158013324566, Int.ofNat 93480754620, Int.negSucc 23380749554, Int.negSucc 70244052401, Int.ofNat 86722002325, Int.negSucc 60804549102,
    Int.ofNat 13017205611, Int.ofNat 47420767523, Int.negSucc 42882834566, Int.ofNat 34421565044, Int.ofNat 9933988525, Int.negSucc 24933451070, Int.ofNat 30186465034, Int.negSucc 11720632957,
    Int.negSucc 21743080588, Int.ofNat 15409273709, Int.negSucc 25688296155, Int.negSucc 6454830901, Int.ofNat 31498810225, Int.negSucc 9897411115, Int.negSucc 9391056697, Int.ofNat 34768196045,
    Int.ofNat 20674467673, Int.negSucc 12559183262, Int.negSucc 14608839147, Int.negSucc 15242136644, Int.negSucc 8784518408, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110839285313, Int.negSucc 224179059227, Int.ofNat 197776059544, Int.negSucc 175599230123, Int.ofNat 124802538608, Int.negSucc 76621540664, Int.ofNat 1922065139, Int.ofNat 70489819246,
    Int.negSucc 162659635687, Int.ofNat 248495775813, Int.negSucc 339644378159, Int.ofNat 413701785138, Int.negSucc 470609575321, Int.ofNat 494968102324, Int.negSucc 478325001998, Int.ofNat 419134202990,
    Int.negSucc 309178249453, Int.ofNat 168867956420, Int.ofNat 1173810298, Int.negSucc 157380809429, Int.ofNat 293615438671, Int.negSucc 358127360098, Int.ofNat 362049183360, Int.negSucc 271868866528,
    Int.ofNat 142337666132, Int.ofNat 31772315100, Int.negSucc 160554857518, Int.ofNat 250726328096, Int.negSucc 235325468870, Int.ofNat 159320126179, Int.negSucc 32482108911, Int.negSucc 91307337785,
    Int.ofNat 146672094269, Int.negSucc 156829035696, Int.ofNat 70036436919, Int.ofNat 4523994836, Int.negSucc 85528534525, Int.ofNat 98156044551, Int.negSucc 59643396767, Int.ofNat 6183286667,
    Int.ofNat 54164393692, Int.negSucc 55666514457, Int.ofNat 41967673398, Int.ofNat 14447564869, Int.negSucc 32745915170, Int.ofNat 41297816889, Int.negSucc 16751703811, Int.negSucc 32625742101,
    Int.ofNat 26336029162, Int.negSucc 23318925068, Int.negSucc 13207925168, Int.ofNat 31970348975, Int.negSucc 8783670279, Int.negSucc 10299804707, Int.ofNat 32044454781, Int.ofNat 20486902800,
    Int.negSucc 5000774021, Int.negSucc 10317646774, Int.negSucc 19724426221, Int.negSucc 11978888738, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 186005332462, Int.negSucc 378668944708, Int.ofNat 383280981848, Int.negSucc 399890960667, Int.ofNat 412376330519, Int.negSucc 432712468319, Int.ofNat 444439442689, Int.negSucc 456800711858,
    Int.ofNat 453713904758, Int.negSucc 441676626593, Int.ofNat 406781474376, Int.negSucc 353998480690, Int.ofNat 275269537326, Int.negSucc 176301400111, Int.ofNat 60230821911, Int.ofNat 65388612414,
    Int.negSucc 181719556054, Int.ofNat 283970709320, Int.negSucc 338552625704, Int.ofNat 357381974412, Int.negSucc 301111663692, Int.ofNat 216353564847, Int.negSucc 69140834389, Int.negSucc 56561946721,
    Int.ofNat 189187068466, Int.negSucc 240251395463, Int.ofNat 245672965330, Int.negSucc 168945315796, Int.ofNat 54059922070, Int.ofNat 58056979795, Int.negSucc 153026173795, Int.ofNat 157635618248,
    Int.negSucc 128538308142, Int.ofNat 27148073511, Int.ofNat 50098683124, Int.negSucc 107147040853, Int.ofNat 99240082368, Int.negSucc 45728607503, Int.negSucc 18065851923, Int.ofNat 70532271028,
    Int.negSucc 60084982244, Int.ofNat 38427050687, Int.ofNat 30129274336, Int.negSucc 44681587741, Int.ofNat 39982320355, Int.negSucc 11564206928, Int.negSucc 41685239332, Int.ofNat 31451358455,
    Int.negSucc 15000114110, Int.negSucc 19998568469, Int.ofNat 24664837052, Int.negSucc 4226305809, Int.negSucc 4095005201, Int.ofNat 25593026933, Int.ofNat 14963385037, Int.ofNat 4399508011,
    Int.negSucc 3453328063, Int.negSucc 24542470183, Int.negSucc 15705654123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 160274768705, Int.ofNat 312836307746, Int.negSucc 309618645434, Int.ofNat 290603402741, Int.negSucc 274005715058, Int.ofNat 240922405254, Int.negSucc 206702094746, Int.ofNat 156381943387,
    Int.negSucc 101296779555, Int.ofNat 34066245874, Int.ofNat 39392941215, Int.negSucc 114339731379, Int.ofNat 192577929666, Int.negSucc 253100766731, Int.ofNat 309645780436, Int.negSucc 323793597146,
    Int.ofNat 327746807595, Int.negSucc 270252249194, Int.ofNat 208220467415, Int.negSucc 87711167786, Int.negSucc 11491356853, Int.ofNat 135815979652, Int.negSucc 202243715130, Int.ofNat 246887354192,
    Int.negSucc 219833148657, Int.ofNat 150259519069, Int.negSucc 49721898941, Int.negSucc 64351404036, Int.ofNat 133137318733, Int.negSucc 172103672672, Int.ofNat 129084287384, Int.negSucc 65289428261,
    Int.negSucc 32856634101, Int.ofNat 89620662004, Int.negSucc 114909012882, Int.ofNat 75574276620, Int.negSucc 13525017699, Int.negSucc 44587315221, Int.ofNat 82446034956, Int.negSucc 47393439740,
    Int.ofNat 21508166412, Int.ofNat 43654382046, Int.negSucc 50594114453, Int.ofNat 27869212209, Int.negSucc 568610930, Int.negSucc 41729871820, Int.ofNat 28361195717, Int.negSucc 8775156147,
    Int.negSucc 22253741816, Int.ofNat 14626033723, Int.negSucc 80570317, Int.ofNat 7054659750, Int.ofNat 17995181241, Int.ofNat 5005641090, Int.ofNat 14329267509, Int.ofNat 5481489323,
    Int.negSucc 29367141792, Int.negSucc 19802781286, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 54285739618, Int.ofNat 116162764624, Int.negSucc 120409392393, Int.ofNat 140143522547, Int.negSucc 154229346738, Int.ofNat 184426350284, Int.negSucc 203921918905, Int.ofNat 239708010042,
    Int.negSucc 256470156839, Int.ofNat 288435928872, Int.negSucc 290052879250, Int.ofNat 304483242958, Int.negSucc 276598056898, Int.ofNat 259653210736, Int.negSucc 193254624545, Int.ofNat 140388565565,
    Int.negSucc 43258421697, Int.negSucc 29541582882, Int.ofNat 124705096996, Int.negSucc 178673155357, Int.ofNat 223146364162, Int.negSucc 216514816740, Int.ofNat 179253334892, Int.negSucc 106602392693,
    Int.ofNat 13684496617, Int.ofNat 69549614376, Int.negSucc 137950405712, Int.ofNat 151860397879, Int.negSucc 134295922422, Int.ofNat 61431819382, Int.ofNat 5678178646, Int.negSucc 83582622789,
    Int.ofNat 99857445840, Int.negSucc 95054641597, Int.ofNat 37470408078, Int.ofNat 24025384068, Int.negSucc 56205848558, Int.ofNat 78848359955, Int.negSucc 26022505832, Int.ofNat 624931935,
    Int.ofNat 45710258297, Int.negSucc 46290624728, Int.ofNat 15605898343, Int.ofNat 8050514683, Int.negSucc 34251208813, Int.ofNat 20654382517, Int.negSucc 10330165066, Int.negSucc 18541490618,
    Int.ofNat 8756540247, Int.ofNat 204126498, Int.ofNat 18463999579, Int.ofNat 12325524070, Int.negSucc 6960066764, Int.ofNat 23149160410, Int.ofNat 15440282747, Int.negSucc 33798346440,
    Int.negSucc 24016139006, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 135791899664, Int.negSucc 259232115471, Int.ofNat 270243482798, Int.negSucc 255758735681, Int.ofNat 263733130873, Int.negSucc 244010313721, Int.ofNat 244982613892, Int.negSucc 215300944219,
    Int.ofNat 204030524177, Int.negSucc 159804781005, Int.ofNat 132191638492, Int.negSucc 72294567388, Int.ofNat 29472256801, Int.ofNat 39325339398, Int.negSucc 86571473996, Int.ofNat 146703862295,
    Int.negSucc 177194031022, Int.ofNat 203965970519, Int.negSucc 194512661202, Int.ofNat 170284918549, Int.negSucc 114349015988, Int.ofNat 48428793860, Int.ofNat 26407206824, Int.negSucc 90984678865,
    Int.ofNat 130109753641, Int.negSucc 143741199858, Int.ofNat 109329392437, Int.negSucc 66986980889, Int.negSucc 13778433332, Int.ofNat 54600505337, Int.negSucc 102695145841, Int.ofNat 84493383878,
    Int.negSucc 56135662127, Int.ofNat 4812035467, Int.ofNat 50330660105, Int.negSucc 53497371067, Int.ofNat 63001263052, Int.negSucc 9876384956, Int.negSucc 13861250630, Int.ofNat 40764245234,
    Int.negSucc 37053635986, Int.ofNat 11498434107, Int.ofNat 10038738174, Int.negSucc 28161148090, Int.ofNat 14938365021, Int.negSucc 18328411278, Int.negSucc 11791288607, Int.ofNat 11578574497,
    Int.negSucc 4448105073, Int.ofNat 24946428474, Int.ofNat 11033572719, Int.negSucc 17620595211, Int.ofNat 29246845156, Int.ofNat 24977528262, Int.negSucc 37416867553, Int.negSucc 28018828840,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29106874208, Int.ofNat 64833442823, Int.negSucc 49889214702, Int.ofNat 48153844143, Int.negSucc 24789692259, Int.ofNat 14743721075, Int.ofNat 16677786411, Int.negSucc 33947912151,
    Int.ofNat 71330082643, Int.negSucc 92174403974, Int.ofNat 130121867755, Int.negSucc 146979415036, Int.ofNat 176006268041, Int.negSucc 177776373802, Int.ofNat 186068902878, Int.negSucc 162195981701,
    Int.ofNat 141456694051, Int.negSucc 90327222034, Int.ofNat 44480642012, Int.ofNat 17800327647, Int.negSucc 67564192673, Int.ofNat 107769453094, Int.negSucc 131433482794, Int.ofNat 118373637839,
    Int.negSucc 101203477237, Int.ofNat 36915994518, Int.negSucc 604859664, Int.negSucc 67119972448, Int.ofNat 77949512570, Int.negSucc 91722457772, Int.ofNat 60089783370, Int.negSucc 15481572226,
    Int.negSucc 18215160650, Int.ofNat 62212328479, Int.negSucc 48907768451, Int.ofNat 45404062768, Int.negSucc 572985639, Int.negSucc 21389829121, Int.ofNat 40167158507, Int.negSucc 30819403132,
    Int.ofNat 12564017708, Int.ofNat 8785171754, Int.negSucc 31430419940, Int.ofNat 15283137913, Int.negSucc 25121397748, Int.negSucc 7462491920, Int.ofNat 22281955159, Int.negSucc 11996618573,
    Int.ofNat 23230834825, Int.ofNat 14992598651, Int.negSucc 23823053426, Int.ofNat 31426906556, Int.ofNat 32530905507, Int.negSucc 39848560882, Int.negSucc 31449705842, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 69470376014, Int.ofNat 152313232131, Int.negSucc 142245346293, Int.ofNat 158757193454, Int.negSucc 150704529185, Int.ofNat 168635634911, Int.negSucc 159821017837, Int.ofNat 175721663913,
    Int.negSucc 161986621395, Int.ofNat 170818277161, Int.negSucc 147439639571, Int.ofNat 143674826367, Int.negSucc 107539515745, Int.ofNat 87762254578, Int.negSucc 40982923120, Int.ofNat 7614717073,
    Int.ofNat 38958849339, Int.negSucc 75076208132, Int.ofNat 102257045961, Int.negSucc 124421806496, Int.ofNat 113328111484, Int.negSucc 109238099839, Int.ofNat 57501603199, Int.negSucc 32506251545,
    Int.negSucc 33612806547, Int.ofNat 54215306337, Int.negSucc 90386607641, Int.ofNat 81515513401, Int.negSucc 62399847347, Int.ofNat 29173803541, Int.ofNat 20331360527, Int.negSucc 40339825614,
    Int.ofNat 66239575997, Int.negSucc 45028859781, Int.ofNat 29177275901, Int.ofNat 12931460658, Int.negSucc 29094965231, Int.ofNat 46803606678, Int.negSucc 28739284060, Int.ofNat 7567691128,
    Int.ofNat 11469464230, Int.negSucc 43169615066, Int.ofNat 19640207140, Int.negSucc 22441626658, Int.negSucc 9829076829, Int.ofNat 35000632583, Int.negSucc 18223085833, Int.ofNat 13562759315,
    Int.ofNat 23121497626, Int.negSucc 23650773612, Int.ofNat 29219277049, Int.ofNat 36773884706, Int.negSucc 40827567741, Int.negSucc 33965682309, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62722491697, Int.negSucc 110648654589, Int.ofNat 121492441107, Int.negSucc 103029055215, Int.ofNat 108793699173, Int.negSucc 86332418558, Int.ofNat 85245331474, Int.negSucc 58491787377,
    Int.ofNat 48837951909, Int.negSucc 18659625989, Int.ofNat 62647486, Int.ofNat 30064105112, Int.negSucc 55024018788, Int.ofNat 77941474363, Int.negSucc 102679129236, Int.ofNat 108291425883,
    Int.negSucc 123343616746, Int.ofNat 102813760992, Int.negSucc 100495797400, Int.ofNat 53849079408, Int.negSucc 35339325494, Int.negSucc 21829064955, Int.ofNat 42456719186, Int.negSucc 81699530113,
    Int.ofNat 84106436584, Int.negSucc 81956727508, Int.ofNat 57643770641, Int.negSucc 19160401008, Int.negSucc 13689455328, Int.ofNat 51873074324, Int.negSucc 58900233809, Int.ofNat 62586635568,
    Int.negSucc 29241293839, Int.ofNat 8078151388, Int.ofNat 36667134664, Int.negSucc 39931974131, Int.ofNat 49535767378, Int.negSucc 23616780647, Int.negSucc 10805248462, Int.ofNat 21307946153,
    Int.negSucc 53401976325, Int.ofNat 21237396209, Int.negSucc 7787704643, Int.negSucc 18884306286, Int.ofNat 42201989982, Int.negSucc 18874295243, Int.negSucc 350195785, Int.ofNat 32751397535,
    Int.negSucc 17101935963, Int.ofNat 23007025342, Int.ofNat 36938508642, Int.negSucc 40243885938, Int.negSucc 35297669850, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22759776918, Int.negSucc 46919124953, Int.ofNat 49391414355, Int.negSucc 55390729532, Int.ofNat 60423033302, Int.negSucc 71065809586, Int.ofNat 76587254219, Int.negSucc 90858931555,
    Int.ofNat 93747411334, Int.negSucc 109112283403, Int.ofNat 105138101566, Int.negSucc 117422068442, Int.ofNat 101980102825, Int.negSucc 106254918393, Int.ofNat 76420148660, Int.negSucc 69414638179,
    Int.ofNat 27205253918, Int.negSucc 10814587842, Int.negSucc 34011405857, Int.ofNat 50416088438, Int.negSucc 81484571616, Int.ofNat 83782558868, Int.negSucc 86231427809, Int.ofNat 65467548353,
    Int.negSucc 38820785693, Int.ofNat 3439574379, Int.ofNat 31873056579, Int.negSucc 54641204771, Int.ofNat 70228002681, Int.negSucc 54408310131, Int.ofNat 42392620645, Int.ofNat 6344695359,
    Int.negSucc 20340583622, Int.ofNat 58803247793, Int.negSucc 46001175172, Int.ofNat 34508225478, Int.negSucc 8139480591, Int.negSucc 36923219660, Int.ofNat 33265089827, Int.negSucc 50897841803,
    Int.ofNat 13920346844, Int.ofNat 13307271323, Int.negSucc 29956098914, Int.ofNat 39074413278, Int.negSucc 11865111210, Int.negSucc 13031259558, Int.ofNat 40588805414, Int.negSucc 6091917567,
    Int.ofNat 13930760652, Int.ofNat 33008933067, Int.negSucc 38163592658, Int.negSucc 35297669850, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 52739018345, Int.ofNat 96084513748, Int.negSucc 104577859160, Int.ofNat 93809395958, Int.negSucc 101065326674, Int.ofNat 87749261306, Int.negSucc 92655673255, Int.ofNat 75213397578,
    Int.negSucc 76176176946, Int.ofNat 53221684236, Int.negSucc 48896904246, Int.ofNat 20256280645, Int.negSucc 10812642816, Int.negSucc 21168134032, Int.ofNat 32576560345, Int.negSucc 62112097467,
    Int.ofNat 68725091719, Int.negSucc 87357320547, Int.ofNat 80731418771, Int.negSucc 81018862041, Int.ofNat 56583559641, Int.negSucc 38122673935, Int.ofNat 2444100612, Int.ofNat 23992333534,
    Int.negSucc 50795070176, Int.ofNat 67533865236, Int.negSucc 62067794449, Int.ofNat 58965671424, Int.negSucc 16485749911, Int.ofNat 4115176535, Int.ofNat 46606970072, Int.negSucc 44581339988,
    Int.ofNat 58989776349, Int.negSucc 35885534670, Int.ofNat 1244185546, Int.ofNat 15657883214, Int.negSucc 55453694200, Int.ofNat 37365586090, Int.negSucc 32374583637, Int.negSucc 2714963020,
    Int.ofNat 30734092603, Int.negSucc 36288275918, Int.ofNat 26218573751, Int.ofNat 1608671495, Int.negSucc 19698243135, Int.ofNat 43876486312, Int.ofNat 6221278167, Int.ofNat 3600262371,
    Int.ofNat 25723862521, Int.negSucc 34816607948, Int.negSucc 33965682309, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25772107705, Int.ofNat 48111170514, Int.negSucc 55138753316, Int.ofNat 55261840631, Int.negSucc 65499273794, Int.ofNat 68630527042, Int.negSucc 81098074439, Int.ofNat 85842370391,
    Int.negSucc 98638205811, Int.ofNat 102309914189, Int.negSucc 112379920162, Int.ofNat 110818435354, Int.negSucc 114261669283, Int.ofNat 102522635256, Int.negSucc 95947419434, Int.ofNat 70514561941,
    Int.negSucc 53585721926, Int.ofNat 16073019070, Int.ofNat 5780403240, Int.negSucc 45205432792, Int.ofNat 60648908760, Int.negSucc 84044053239, Int.ofNat 81483582439, Int.negSucc 72050741091,
    Int.ofNat 50701765564, Int.negSucc 8213497629, Int.negSucc 13982933764, Int.ofNat 63457740044, Int.negSucc 59062163220, Int.ofNat 76369199451, Int.negSucc 37306672725, Int.ofNat 7071370845,
    Int.ofNat 34110218007, Int.negSucc 77595790181, Int.ofNat 73851434248, Int.negSucc 77348514287, Int.ofNat 29558320485, Int.ofNat 7149105809, Int.negSucc 38566629522, Int.ofNat 50958776727,
    Int.negSucc 31135526804, Int.negSucc 5927379040, Int.ofNat 30327739829, Int.negSucc 35975806966, Int.ofNat 31421446141, Int.ofNat 33278250078, Int.negSucc 24959685914, Int.ofNat 40403522811,
    Int.negSucc 30555113551, Int.negSucc 31449705842, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r1_e0_M : List (List Int) := c2_HH_7_r1_e0_p0 ++ c2_HH_7_r1_e0_p1 ++ c2_HH_7_r1_e0_p2 ++ c2_HH_7_r1_e0_p3 ++ c2_HH_7_r1_e0_p4 ++ c2_HH_7_r1_e0_p5 ++ c2_HH_7_r1_e0_p6
private def c2_HH_7_r1_e0 : List (List Int) × Nat := (c2_HH_7_r1_e0_M, 695075214287840238)
private def c2_HH_7_r1 : List (List (List Int) × Nat) := [c2_HH_7_r1_e0]

private def c2_HH_7_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 335937113784137729, Int.ofNat 635390135196442186, Int.negSucc 535123527339891220, Int.ofNat 395419829362358913, Int.negSucc 247514352322310272, Int.ofNat 119635039388841327, Int.negSucc 29339418834609628, Int.negSucc 19362778734373005,
    Int.ofNat 33832651097299658, Int.negSucc 27380861855203957, Int.ofNat 13354899258529641, Int.negSucc 1053661548755614, Int.negSucc 5550180634612800, Int.ofNat 6723612720623198, Int.negSucc 4795941683023612, Int.ofNat 2177580309060881,
    Int.negSucc 297112011449146, Int.negSucc 509498305736358, Int.ofNat 562249337209742, Int.negSucc 326091087638566, Int.ofNat 108599892766247, Int.negSucc 5728459841159, Int.negSucc 12805673525251, Int.ofNat 3210706650069,
    Int.ofNat 3176823282992, Int.negSucc 2127239641910, Int.negSucc 494254451441, Int.ofNat 1072355070775, Int.negSucc 218637571573, Int.negSucc 393740587126, Int.ofNat 268439401342, Int.ofNat 77441906451,
    Int.negSucc 166843801130, Int.ofNat 38527086659, Int.ofNat 73689331505, Int.negSucc 51147983386, Int.negSucc 10974911301, Int.ofNat 34860164824, Int.negSucc 6976148550, Int.negSucc 15006735953,
    Int.ofNat 8339830900, Int.ofNat 3644043293, Int.negSucc 10686737565, Int.negSucc 3591390923, Int.ofNat 4370639290, Int.negSucc 3924029114, Int.negSucc 4146115275, Int.ofNat 6133394947,
    Int.ofNat 3348411687, Int.negSucc 1306599087, Int.ofNat 5353980297, Int.ofNat 4123226316, Int.negSucc 4061717419, Int.negSucc 1797010061, Int.ofNat 257808027, Int.negSucc 5507175496,
    Int.negSucc 4713394422, Int.ofNat 2604301535, Int.ofNat 3109250466, Int.negSucc 76148982, Int.ofNat 2341017935, Int.ofNat 5862368080, Int.ofNat 2271004170, Int.negSucc 5359405973,
    Int.negSucc 7950089851, Int.negSucc 3250680214, Int.ofNat 3005889908, Int.ofNat 4930057860, Int.ofNat 2734838552, Int.negSucc 84517155, Int.negSucc 1389120414, Int.negSucc 1230779876,
    Int.negSucc 523030177, Int.ofNat 13407298, Int.ofNat 197633546, Int.ofNat 198333047, Int.ofNat 119386784, Int.ofNat 61460516, Int.ofNat 24572776, Int.ofNat 9114983
],
  [
    Int.ofNat 562327376217480504, Int.negSucc 1060872236950243315, Int.ofNat 885970040994679531, Int.negSucc 643445465022293718, Int.ofNat 388840539352432123, Int.negSucc 171861618796250712, Int.ofNat 22682612645386324, Int.ofNat 52960386037012261,
    Int.negSucc 69492536249020818, Int.ofNat 51453345060811505, Int.negSucc 22761452573965572, Int.negSucc 502052786963265, Int.ofNat 12101148136861573, Int.negSucc 13375627733839669, Int.ofNat 9108976799021521, Int.negSucc 3903688880078191,
    Int.ofNat 339409806175032, Int.ofNat 1096878908410442, Int.negSucc 1110086987577631, Int.ofNat 616471164239022, Int.negSucc 193027792836056, Int.ofNat 2641852713404, Int.ofNat 26271821397305, Int.negSucc 5395660648608,
    Int.negSucc 6693047573994, Int.ofNat 4021663839714, Int.ofNat 1179686548155, Int.negSucc 2141976081139, Int.ofNat 360480047727, Int.ofNat 815877213396, Int.negSucc 519177406637, Int.negSucc 161523540027,
    Int.ofNat 329119801792, Int.negSucc 55282575079, Int.negSucc 139562345661, Int.ofNat 97702156891, Int.ofNat 42985134252, Int.negSucc 69643619433, Int.ofNat 11983807484, Int.ofNat 38977418537,
    Int.negSucc 30488760215, Int.negSucc 12301150769, Int.ofNat 16595555921, Int.negSucc 13637064842, Int.negSucc 11074597845, Int.ofNat 5324508367, Int.negSucc 1920685846, Int.ofNat 1320535226,
    Int.ofNat 7062575833, Int.ofNat 4745883842, Int.ofNat 7085765169, Int.ofNat 4699805053, Int.negSucc 3538029659, Int.negSucc 3776435067, Int.negSucc 2768346064, Int.negSucc 9020313918,
    Int.negSucc 8127733008, Int.ofNat 3132457022, Int.ofNat 6518558759, Int.ofNat 1054264478, Int.ofNat 3951834786, Int.ofNat 11355014339, Int.ofNat 5079356631, Int.negSucc 10859355578,
    Int.negSucc 16266275148, Int.negSucc 6116998483, Int.ofNat 6064821624, Int.ofNat 9729280640, Int.ofNat 5509564293, Int.negSucc 183414771, Int.negSucc 2834458721, Int.negSucc 2429768160,
    Int.negSucc 1029781149, Int.ofNat 6786521, Int.ofNat 421632768, Int.ofNat 378626665, Int.ofNat 247569153, Int.ofNat 117805511, Int.ofNat 50612574, Int.ofNat 17459599
],
  [
    Int.negSucc 279673268588267140, Int.ofNat 519909447055552939, Int.negSucc 412849976917749570, Int.ofNat 267680540951498922, Int.negSucc 121344386544840247, Int.ofNat 5536934699784078, Int.ofNat 62594436649606512, Int.negSucc 83110477133407848,
    Int.ofNat 69293062730756865, Int.negSucc 39826426929557855, Int.ofNat 11053278886214661, Int.ofNat 7668618830483242, Int.negSucc 14542169471934803, Int.ofNat 12870854627488051, Int.negSucc 7589316042429540, Int.ofNat 2586041062865637,
    Int.ofNat 366731777512442, Int.negSucc 1290626981168194, Int.ofNat 1050741456389571, Int.negSucc 507897055362913, Int.ofNat 123780591600192, Int.ofNat 20991192748619, Int.negSucc 27154681582617, Int.ofNat 2165120623657,
    Int.ofNat 7583252464344, Int.negSucc 3330974335294, Int.negSucc 1708757720846, Int.ofNat 2063612113382, Int.negSucc 121278789401, Int.negSucc 881738720961, Int.ofNat 440306586219, Int.ofNat 237695452315,
    Int.negSucc 324615365713, Int.ofNat 34071429070, Int.ofNat 161652769012, Int.negSucc 87026725473, Int.negSucc 36025040633, Int.ofNat 67828432918, Int.negSucc 5610826640, Int.negSucc 32976987145,
    Int.ofNat 13183194372, Int.ofNat 10513007787, Int.negSucc 21092545600, Int.negSucc 9170108851, Int.ofNat 9618288190, Int.negSucc 7062695269, Int.negSucc 8903595646, Int.ofNat 12330140307,
    Int.ofNat 7149545986, Int.negSucc 2694111613, Int.ofNat 10488924428, Int.ofNat 8199076275, Int.negSucc 8221742675, Int.negSucc 3727976418, Int.ofNat 458811853, Int.negSucc 11028466792,
    Int.negSucc 9282456919, Int.ofNat 5448029277, Int.ofNat 6239268449, Int.negSucc 213263776, Int.ofNat 4827443630, Int.ofNat 11763999624, Int.ofNat 4187408473, Int.negSucc 11071971875,
    Int.negSucc 15817878722, Int.negSucc 6151356826, Int.ofNat 6244068941, Int.ofNat 9851631961, Int.ofNat 5325614740, Int.negSucc 291355008, Int.negSucc 2809671990, Int.negSucc 2435120672,
    Int.negSucc 1012939036, Int.ofNat 46835150, Int.ofNat 400318833, Int.ofNat 394110979, Int.ofNat 235511762, Int.ofNat 120267979, Int.ofNat 47914774, Int.ofNat 17644324
],
  [
    Int.negSucc 60643244050462956, Int.ofNat 129488267163442247, Int.negSucc 149770395923434363, Int.ofNat 171219243123834508, Int.negSucc 181451483436134305, Int.ofNat 172234819198315920, Int.negSucc 142914367590035407, Int.ofNat 100216145450738536,
    Int.negSucc 54888777958734619, Int.ofNat 17104786998447378, Int.ofNat 7143580784891379, Int.negSucc 17258571539907590, Int.ofNat 16843515288821978, Int.negSucc 11194752282503187, Int.ofNat 4902520854413318, Int.negSucc 543359760833667,
    Int.negSucc 1348421252492044, Int.ofNat 1489216868496000, Int.negSucc 905874781913505, Int.ofNat 325823802515955, Int.negSucc 20275361687023, Int.negSucc 51368441600792, Int.ofNat 25247964276014, Int.ofNat 3391666903564,
    Int.negSucc 8609665342222, Int.ofNat 1983117668964, Int.ofNat 2522387648659, Int.negSucc 1884491505030, Int.negSucc 271089609697, Int.ofNat 968229798962, Int.negSucc 310661772842, Int.negSucc 318359884466,
    Int.ofNat 300957813067, Int.ofNat 31906363234, Int.negSucc 164521582945, Int.ofNat 65489103337, Int.ofNat 69964948815, Int.negSucc 65285705352, Int.negSucc 4315985612, Int.ofNat 43386627700,
    Int.negSucc 23730543167, Int.negSucc 18034052943, Int.ofNat 14908689488, Int.negSucc 9507121525, Int.negSucc 11807920165, Int.ofNat 3304353153, Int.negSucc 44570604, Int.ofNat 2281853428,
    Int.ofNat 5670837478, Int.ofNat 5031249023, Int.ofNat 7958392611, Int.ofNat 3646553934, Int.negSucc 4127821017, Int.negSucc 3151126628, Int.negSucc 3117124663, Int.negSucc 9537540051,
    Int.negSucc 7389395501, Int.ofNat 3709963730, Int.ofNat 6204965741, Int.ofNat 1043442587, Int.ofNat 4405290196, Int.ofNat 11284273738, Int.ofNat 4328990134, Int.negSucc 11458828373,
    Int.negSucc 16117922297, Int.negSucc 5448758345, Int.ofNat 6559941083, Int.ofNat 9696639585, Int.ofNat 5206141939, Int.negSucc 414802193, Int.negSucc 2894903230, Int.negSucc 2380288946,
    Int.negSucc 959487643, Int.ofNat 44845058, Int.ofNat 430659778, Int.ofNat 374589499, Int.ofNat 240021367, Int.ofNat 113149591, Int.ofNat 47896290, Int.ofNat 16428202
],
  [
    Int.ofNat 328958146097980708, Int.negSucc 637890128089381719, Int.ofNat 580237958869121838, Int.negSucc 492057087087259451, Int.ofNat 384427310755278882, Int.negSucc 270942045979014084, Int.ofNat 165404399081111333, Int.negSucc 79108953031940765,
    Int.ofNat 18544131489806337, Int.ofNat 15620981258357581, Int.negSucc 27847593311980168, Int.ofNat 25625527552297833, Int.negSucc 16829743888343340, Int.ofNat 7550661921680079, Int.negSucc 1074234631960219, Int.negSucc 1910802763557518,
    Int.ofNat 2320415240759822, Int.negSucc 1538600496477794, Int.ofNat 631482454163506, Int.negSucc 79595124370554, Int.negSucc 97965875966612, Int.ofNat 76485202808976, Int.negSucc 17030171648032, Int.negSucc 11000145381818,
    Int.ofNat 9036108070182, Int.ofNat 117019906589, Int.negSucc 3438991523170, Int.ofNat 1451074570534, Int.ofNat 812631381652, Int.negSucc 1020184522975, Int.ofNat 97560133744, Int.ofNat 448775551326,
    Int.negSucc 259033346751, Int.negSucc 94803856192, Int.ofNat 187001206469, Int.negSucc 33663148565, Int.negSucc 73233857317, Int.ofNat 56262153331, Int.ofNat 19475385197, Int.negSucc 38895535005,
    Int.ofNat 1370159133, Int.ofNat 19179597538, Int.negSucc 19062236094, Int.negSucc 15071112745, Int.ofNat 11564185788, Int.negSucc 4408506402, Int.negSucc 10447040525, Int.ofNat 12196796020,
    Int.ofNat 8457395393, Int.negSucc 2724587019, Int.ofNat 9723385137, Int.ofNat 7937513245, Int.negSucc 8384216220, Int.negSucc 4113221839, Int.ofNat 199328524, Int.negSucc 10999065243,
    Int.negSucc 8780321011, Int.ofNat 6096823804, Int.ofNat 6271354958, Int.negSucc 348383020, Int.ofNat 5256331353, Int.ofNat 11819244563, Int.ofNat 3102155938, Int.negSucc 12088259984,
    Int.negSucc 15513717587, Int.negSucc 5084621561, Int.ofNat 6909321914, Int.ofNat 9789740914, Int.ofNat 4885084829, Int.negSucc 647496099, Int.negSucc 2892166233, Int.negSucc 2350256290,
    Int.negSucc 914031266, Int.ofNat 104308772, Int.ofNat 413808764, Int.ofNat 385783336, Int.ofNat 225696356, Int.ofNat 112507051, Int.ofNat 44355300, Int.ofNat 15977634
],
  [
    Int.negSucc 439756026204199679, Int.ofNat 841928360029162113, Int.negSucc 736544753244607844, Int.ofNat 583485065964387996, Int.negSucc 410321591313706020, Int.ofNat 245105734541386092, Int.negSucc 109869643814838258, Int.ofNat 16464598678710966,
    Int.ofNat 34288522600579585, Int.negSucc 50330833025210339, Int.ofNat 44174054422385342, Int.negSucc 28443742432081695, Int.ofNat 12610532235373851, Int.negSucc 1651824391072268, Int.negSucc 3470027583402355, Int.ofNat 4251575075575453,
    Int.negSucc 2931719428610802, Int.ofNat 1292509737227689, Int.negSucc 210602405877655, Int.negSucc 201217223749963, Int.ofNat 202771963262989, Int.negSucc 83256491017388, Int.ofNat 218612343917, Int.ofNat 19279373750545,
    Int.negSucc 7863823949192, Int.negSucc 3069332252318, Int.ofNat 4211662026818, Int.negSucc 691540628574, Int.negSucc 1442530240022, Int.ofNat 980658340084, Int.ofNat 191138713121, Int.negSucc 547495732852,
    Int.ofNat 172333152162, Int.ofNat 200151768924, Int.negSucc 178903284568, Int.negSucc 11651680867, Int.ofNat 112398123613, Int.negSucc 45206335394, Int.negSucc 36203349439, Int.ofNat 45988374395,
    Int.negSucc 7729150393, Int.negSucc 27307557592, Int.ofNat 9206958825, Int.negSucc 1287538790, Int.negSucc 11959818194, Int.negSucc 1272711991, Int.ofNat 3259341941, Int.ofNat 4669516774,
    Int.ofNat 2923235488, Int.ofNat 5284276654, Int.ofNat 9734754124, Int.ofNat 1658892766, Int.negSucc 5385521252, Int.negSucc 1917973348, Int.negSucc 3731753257, Int.negSucc 10538628680,
    Int.negSucc 5891987608, Int.ofNat 4858486789, Int.ofNat 5525308950, Int.ofNat 1031536931, Int.ofNat 5331732477, Int.ofNat 11049955402, Int.ofNat 2752569654, Int.negSucc 12569098875,
    Int.negSucc 15687109493, Int.negSucc 4092864005, Int.ofNat 7480485205, Int.ofNat 9567056248, Int.ofNat 4581832605, Int.negSucc 857042922, Int.negSucc 2990191480, Int.negSucc 2271329299,
    Int.negSucc 820574672, Int.ofNat 116405615, Int.ofNat 445100410, Int.ofNat 365292623, Int.ofNat 224978073, Int.ofNat 104144864, Int.ofNat 42787945, Int.ofNat 14511480
],
  [
    Int.ofNat 383577424469060148, Int.negSucc 725561425952871233, Int.ofNat 610431995499156367, Int.negSucc 447687234179852247, Int.ofNat 271564702329531768, Int.negSucc 114684371327943471, Int.negSucc 364914083224282, Int.ofNat 65266621699885672,
    Int.negSucc 85206017488586967, Int.ofNat 74183047562623635, Int.negSucc 48744448705414868, Int.ofNat 22599099821639351, Int.negSucc 3719518222044938, Int.negSucc 5778176057712983, Int.ofNat 7800885430439279, Int.negSucc 5811484363506009,
    Int.ofNat 2863851840075618, Int.negSucc 679546084232428, Int.negSucc 318531346847020, Int.ofNat 462809124235023, Int.negSucc 262212932019923, Int.ofNat 62063109722777, Int.ofNat 24033686831119, Int.negSucc 25596364342017,
    Int.ofNat 4092735837486, Int.ofNat 6570574510912, Int.negSucc 4425615373087, Int.negSucc 525960931350, Int.ofNat 2077622602386, Int.negSucc 768585478747, Int.negSucc 562975159377, Int.ofNat 639762567220,
    Int.negSucc 41185348717, Int.negSucc 286361836450, Int.ofNat 169400597037, Int.ofNat 71109157289, Int.negSucc 113765699377, Int.ofNat 19602212811, Int.ofNat 58249464649, Int.negSucc 38509345391,
    Int.negSucc 21269988498, Int.ofNat 29436503885, Int.negSucc 12089839194, Int.negSucc 24107472141, Int.ofNat 12445101541, Int.ofNat 730365006, Int.negSucc 11892925249, Int.ofNat 10972891590,
    Int.ofNat 10349255928, Int.negSucc 2066041567, Int.ofNat 8151703574, Int.ofNat 7081165464, Int.negSucc 8234466023, Int.negSucc 4673295077, Int.negSucc 526440329, Int.negSucc 10723437609,
    Int.negSucc 7712186762, Int.ofNat 6942314907, Int.ofNat 6221747618, Int.negSucc 407774478, Int.ofNat 5940112300, Int.ofNat 11693931700, Int.ofNat 1236046752, Int.negSucc 13620619568,
    Int.negSucc 14821587821, Int.negSucc 3267059182, Int.ofNat 7906696111, Int.ofNat 9569105940, Int.ofNat 4129154366, Int.negSucc 1201833597, Int.negSucc 2991077968, Int.negSucc 2192284870,
    Int.negSucc 751692784, Int.ofNat 191345072, Int.ofNat 430959290, Int.ofNat 369945928, Int.ofNat 209335501, Int.ofNat 100249908, Int.ofNat 38856099, Int.ofNat 13484298
],
  [
    Int.negSucc 219320602840563074, Int.ofNat 404408880475070167, Int.negSucc 311065706798624156, Int.ofNat 183389078235725826, Int.negSucc 53083304320120452, Int.negSucc 51491845088448781, Int.ofNat 113415070640181275, Int.negSucc 130375984363953673,
    Int.ofNat 112442828356907955, Int.negSucc 76140331688428869, Int.ofNat 37716982634382501, Int.negSucc 8242730643646527, Int.negSucc 8122465013543604, Int.ofNat 12932443303111923, Int.negSucc 10675116236799018, Int.ofNat 5991856507965316,
    Int.negSucc 1969699365331347, Int.negSucc 236674923107434, Int.ofNat 851721318208512, Int.negSucc 635846399705422, Int.ofNat 250350060783529, Int.negSucc 12000448965427, Int.negSucc 50094012470772, Int.ofNat 26400966531271,
    Int.ofNat 2736787781797, Int.negSucc 9975947439441, Int.ofNat 3653494276703, Int.ofNat 2133861420012, Int.negSucc 2529292030653, Int.ofNat 317007277934, Int.ofNat 976534673910, Int.negSucc 623085767108,
    Int.negSucc 154648621452, Int.ofNat 393805381708, Int.negSucc 112623758754, Int.negSucc 139765656499, Int.ofNat 139186431522, Int.ofNat 7931990421, Int.negSucc 76082746476, Int.ofNat 34249893092,
    Int.ofNat 19471927663, Int.negSucc 34344818037, Int.negSucc 4211337049, Int.ofNat 9773878211, Int.negSucc 8887911963, Int.negSucc 8844684443, Int.ofNat 6780587559, Int.ofNat 9177481681,
    Int.negSucc 818906142, Int.ofNat 4867837488, Int.ofNat 12297013962, Int.negSucc 919745504, Int.negSucc 7392746223, Int.negSucc 215046303, Int.negSucc 4428829200, Int.negSucc 11885913812,
    Int.negSucc 3652108831, Int.ofNat 6525394402, Int.ofNat 4423908959, Int.ofNat 1044390200, Int.ofNat 6727711816, Int.ofNat 10466332035, Int.ofNat 236774388, Int.negSucc 13991694189,
    Int.negSucc 14717053911, Int.negSucc 2037066903, Int.ofNat 8672396415, Int.ofNat 9219968795, Int.ofNat 3615807575, Int.negSucc 1464005753, Int.negSucc 3071141237, Int.negSucc 2086284332,
    Int.negSucc 618519415, Int.ofNat 212126368, Int.ofNat 458297911, Int.ofNat 348705287, Int.ofNat 202753887, Int.ofNat 91439457, Int.ofNat 35903906, Int.ofNat 11977644
]
]

private def c2_HH_7_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 35986942069302679, Int.negSucc 51052222533583006, Int.negSucc 4440780471657218, Int.ofNat 75583004875445469, Int.negSucc 139181852747517046, Int.ofNat 176380991825618114, Int.negSucc 178869320049059385, Int.ofNat 150395282557836029,
    Int.negSucc 103551904405179306, Int.ofNat 53825999352026261, Int.negSucc 13761269952078295, Int.negSucc 10473814581937561, Int.ofNat 19306396708314677, Int.negSucc 17502381561406577, Int.ofNat 11028028663111799, Int.negSucc 4554554661234335,
    Int.ofNat 391296773532780, Int.ofNat 1241370901614795, Int.negSucc 1240943724846890, Int.ofNat 659049985176566, Int.negSucc 160439152872526, Int.negSucc 55493860509145, Int.ofNat 68387854993519, Int.negSucc 18677015946552,
    Int.negSucc 11932068289380, Int.ofNat 12066865534290, Int.negSucc 1506070943574, Int.negSucc 3978996334807, Int.ofNat 2601957397531, Int.ofNat 406914715391, Int.negSucc 1364337924517, Int.ofNat 507593978586,
    Int.ofNat 395312274027, Int.negSucc 437920642252, Int.ofNat 30144208371, Int.ofNat 216327419782, Int.negSucc 114886050259, Int.negSucc 56835507704, Int.ofNat 96023215116, Int.negSucc 17364706975,
    Int.negSucc 53696777621, Int.ofNat 32972169910, Int.ofNat 3357735009, Int.negSucc 33186049506, Int.ofNat 8810483595, Int.ofNat 8383623285, Int.negSucc 11166562998, Int.ofNat 7537585327,
    Int.ofNat 12014901323, Int.ofNat 267532272, Int.ofNat 5578151161, Int.ofNat 4964726688, Int.negSucc 7249062380, Int.negSucc 5201666185, Int.negSucc 2118580176, Int.negSucc 9916424645,
    Int.negSucc 5744579320, Int.ofNat 7631158421, Int.ofNat 5933518632, Int.negSucc 132115097, Int.ofNat 6808867386, Int.ofNat 11040705442, Int.negSucc 1445528403, Int.negSucc 15371338528,
    Int.negSucc 13488443087, Int.negSucc 695825173, Int.ofNat 9051710827, Int.ofNat 9030515491, Int.ofNat 3046260366, Int.negSucc 1886128045, Int.negSucc 3051992282, Int.negSucc 1943274900,
    Int.negSucc 532839217, Int.ofNat 294635265, Int.ofNat 444594703, Int.ofNat 344500317, Int.ofNat 186735914, Int.ofNat 84550161, Int.ofNat 32028311, Int.ofNat 10535274
],
  [
    Int.ofNat 92402568893495349, Int.negSucc 192379311141569313, Int.ofNat 210606185794784547, Int.negSucc 228139572690143966, Int.ofNat 232137336408554901, Int.negSucc 214196599432424505, Int.ofNat 174056773428838357, Int.negSucc 119501318494006774,
    Int.ofNat 62825011173607908, Int.negSucc 15809879506414121, Int.negSucc 14397468032652106, Int.ofNat 26882212310474033, Int.negSucc 25832218205125757, Int.ofNat 17747324210931796, Int.negSucc 8553193660137929, Int.ofNat 1835054420533299,
    Int.ofNat 1427364543661843, Int.negSucc 2025923696259238, Int.ofNat 1349916079123273, Int.negSucc 510176018372262, Int.ofNat 14185336299560, Int.ofNat 117784075136429, Int.negSucc 68913630903920, Int.ofNat 1834030830125,
    Int.ofNat 21196318971301, Int.negSucc 11498869859551, Int.negSucc 2025815678392, Int.ofNat 5582287091091, Int.negSucc 2033195590108, Int.negSucc 1364068697965, Int.ofNat 1620082608999, Int.negSucc 198989694128,
    Int.negSucc 666405140905, Int.ofNat 453413781004, Int.ofNat 105656345472, Int.negSucc 279109952878, Int.ofNat 96632325020, Int.ofNat 100763449326, Int.negSucc 100352691086, Int.negSucc 6744793778,
    Int.ofNat 52935307416, Int.negSucc 28822166370, Int.negSucc 27533001666, Int.ofNat 19341183199, Int.ofNat 710698691, Int.negSucc 18404218772, Int.ofNat 8239413464, Int.ofNat 16081643619,
    Int.negSucc 4386392008, Int.ofNat 2958034448, Int.ofNat 15021551411, Int.negSucc 3383375022, Int.negSucc 10056406417, Int.ofNat 1520076540, Int.negSucc 4919245485, Int.negSucc 13201538961,
    Int.negSucc 826928828, Int.ofNat 8530568228, Int.ofNat 2940491619, Int.ofNat 1136543632, Int.ofNat 8477073994, Int.ofNat 9263243757, Int.negSucc 3282562602, Int.negSucc 15385565736,
    Int.negSucc 12865708273, Int.ofNat 671669659, Int.ofNat 9877067763, Int.ofNat 8499028092, Int.ofNat 2311148059, Int.negSucc 2156609375, Int.negSucc 3070912540, Int.negSucc 1808701223,
    Int.negSucc 366099985, Int.ofNat 317847261, Int.ofNat 461801133, Int.ofNat 322764321, Int.ofNat 174259443, Int.ofNat 76055200, Int.ofNat 28079067, Int.ofNat 9170513
],
  [
    Int.negSucc 135284260888028593, Int.ofNat 268843796889156899, Int.negSucc 261690684876339516, Int.ofNat 244486322536876842, Int.negSucc 213148583169091621, Int.ofNat 167362165988001476, Int.negSucc 112002215419432682, Int.ofNat 55935514824297138,
    Int.negSucc 8817911292471989, Int.negSucc 22470047373421051, Int.ofNat 36035402778069790, Int.negSucc 34950924363511367, Int.ofNat 25303745745588040, Int.negSucc 13483287920498900, Int.ofNat 4014112543395047, Int.ofNat 1292144680260654,
    Int.negSucc 2883161024709252, Int.ofNat 2312962725705222, Int.negSucc 1123514576661530, Int.ofNat 228444055189902, Int.ofNat 139615272375788, Int.negSucc 148573652085882, Int.ofNat 46217358375536, Int.ofNat 20622964788155,
    Int.negSucc 26980009334337, Int.ofNat 7220213351348, Int.ofNat 6422875027780, Int.negSucc 6365110921790, Int.ofNat 721497366301, Int.ofNat 2390360164972, Int.negSucc 1596034363582, Int.negSucc 256738420497,
    Int.ofNat 904113556151, Int.negSucc 341030908089, Int.negSucc 268885922460, Int.ofNat 324087372876, Int.negSucc 19926567933, Int.negSucc 163004407241, Int.ofNat 99272453780, Int.ofNat 36061775688,
    Int.negSucc 83870547067, Int.ofNat 17564115745, Int.ofNat 27120493906, Int.negSucc 35297395340, Int.negSucc 2753270472, Int.ofNat 16508664760, Int.negSucc 5257207203, Int.ofNat 1399640315,
    Int.ofNat 11788085875, Int.ofNat 5218604355, Int.ofNat 2242939036, Int.ofNat 750511635, Int.negSucc 5010983619, Int.negSucc 5289902525, Int.negSucc 4965561377, Int.negSucc 8318232722,
    Int.negSucc 2495578012, Int.ofNat 7721087930, Int.ofNat 5205157342, Int.ofNat 817990198, Int.ofNat 7717450958, Int.ofNat 9368758695, Int.negSucc 4883810812, Int.negSucc 16836702846,
    Int.negSucc 11225711421, Int.ofNat 2521728075, Int.ofNat 10064584465, Int.ofNat 7994779325, Int.ofNat 1660142243, Int.negSucc 2592196518, Int.negSucc 3008234500, Int.negSucc 1591531290,
    Int.negSucc 272330091, Int.ofNat 396052024, Int.ofNat 446472912, Int.ofNat 308035569, Int.ofNat 158825854, Int.ofNat 66885626, Int.ofNat 24635828, Int.ofNat 7544650
],
  [
    Int.ofNat 106954068065734843, Int.negSucc 208210740605064073, Int.ofNat 190848935067627930, Int.negSucc 161638782454945445, Int.ofNat 121898582836161138, Int.negSucc 75584665313104672, Int.ofNat 29167849583644010, Int.ofNat 9983198861635548,
    Int.negSucc 36025190973369265, Int.ofNat 46664680677464242, Int.negSucc 43769431998389017, Int.ofNat 32311483115948888, Int.negSucc 18240825902665850, Int.ofNat 6347171426622559, Int.ofNat 977265337090760, Int.negSucc 3746681162211632,
    Int.ofNat 3473145689750748, Int.negSucc 1995367096101645, Int.ofNat 632280044683874, Int.ofNat 89302669341812, Int.negSucc 242044790546959, Int.ofNat 130284400445041, Int.negSucc 4308478323938, Int.negSucc 41130795374444,
    Int.ofNat 25657032044496, Int.ofNat 613968354820, Int.negSucc 10446658242031, Int.ofNat 5643431545852, Int.ofNat 1302240714048, Int.negSucc 3218777024644, Int.ofNat 1191863967748, Int.ofNat 862430611982,
    Int.negSucc 1041081096855, Int.ofNat 152690641576, Int.ofNat 447513276880, Int.negSucc 310688170653, Int.negSucc 62744445184, Int.ofNat 199778541026, Int.negSucc 68610822713, Int.negSucc 80383302628,
    Int.ofNat 73606745859, Int.ofNat 662838479, Int.negSucc 55966470691, Int.ofNat 19065045188, Int.ofNat 18363167426, Int.negSucc 25802895488, Int.ofNat 4714571369, Int.ofNat 24059839270,
    Int.negSucc 5471665497, Int.negSucc 967181876, Int.ofNat 16359157622, Int.negSucc 4667528829, Int.negSucc 12817887933, Int.ofNat 2393160655, Int.negSucc 4870126436, Int.negSucc 13710488150,
    Int.ofNat 2179237447, Int.ofNat 10455506305, Int.ofNat 1339779258, Int.ofNat 1405555094, Int.ofNat 10219691330, Int.ofNat 7120584401, Int.negSucc 7674127821, Int.negSucc 16244424785,
    Int.negSucc 9794055199, Int.ofNat 3856200457, Int.ofNat 10725140052, Int.ofNat 7251537064, Int.ofNat 731062740, Int.negSucc 2818781900, Int.negSucc 2917661997, Int.negSucc 1431804708,
    Int.negSucc 86667385, Int.ofNat 415472172, Int.ofNat 447370970, Int.ofNat 286369719, Int.ofNat 141296839, Int.ofNat 59362159, Int.ofNat 20242982, Int.ofNat 6445464
],
  [
    Int.negSucc 46647877890683813, Int.ofNat 87865345684009610, Int.negSucc 72110319833731381, Int.ofNat 47810428497554838, Int.negSucc 18276830406145116, Int.negSucc 11740065987973373, Int.ofNat 36882460029685601, Int.negSucc 52642966751561338,
    Int.ofNat 56848256105815262, Int.negSucc 50416948186783970, Int.ofNat 36950740378906991, Int.negSucc 21311253363864200, Int.ofNat 7848769086061154, Int.ofNat 917664560528983, Int.negSucc 4669727715203233, Int.ofNat 4732220404270995,
    Int.negSucc 3041246470653096, Int.ofNat 1208666730937452, Int.negSucc 58358033850819, Int.negSucc 324915126283863, Int.ofNat 250776469610142, Int.negSucc 65252333552876, Int.negSucc 42670194112059, Int.ofNat 50579522081089,
    Int.negSucc 15594372331702, Int.negSucc 10197357830195, Int.ofNat 12462396046578, Int.negSucc 3104981727675, Int.negSucc 3597769761608, Int.ofNat 3480161370115, Int.negSucc 329462243321, Int.negSucc 1456675162016,
    Int.ofNat 988929761063, Int.ofNat 181090327621, Int.negSucc 598227595576, Int.ofNat 244738205680, Int.ofNat 187832827802, Int.negSucc 234927751236, Int.ofNat 26205678105, Int.ofNat 111195766980,
    Int.negSucc 84390116665, Int.negSucc 25480870319, Int.ofNat 49484269615, Int.negSucc 20530750864, Int.negSucc 22045756190, Int.ofNat 19766928515, Int.ofNat 8319191349, Int.negSucc 5915304372,
    Int.ofNat 7332659834, Int.ofNat 12736954473, Int.negSucc 787007133, Int.negSucc 6110625744, Int.negSucc 1665568519, Int.negSucc 4355780260, Int.negSucc 9097990749, Int.negSucc 5867061407,
    Int.ofNat 2254431057, Int.ofNat 6835327396, Int.ofNat 3862295667, Int.ofNat 2738293778, Int.ofNat 8400454759, Int.ofNat 6132119924, Int.negSucc 8818524046, Int.negSucc 17287625290,
    Int.negSucc 7806217914, Int.ofNat 6073243523, Int.ofNat 10580171274, Int.ofNat 6323331431, Int.ofNat 61895060, Int.negSucc 3173503522, Int.negSucc 2795060566, Int.negSucc 1143145059,
    Int.ofNat 4564702, Int.ofNat 474833788, Int.ofNat 429262838, Int.ofNat 260940663, Int.ofNat 127387928, Int.ofNat 49028582, Int.ofNat 17483846, Int.ofNat 4883370
],
  [
    Int.negSucc 7242632078663433, Int.ofNat 17586367280936849, Int.negSucc 26228600936343077, Int.ofNat 38481058332361064, Int.negSucc 51376984150150127, Int.ofNat 61470255290995789, Int.negSucc 65726670562014494, Int.ofNat 62508100926001573,
    Int.negSucc 52222225934107426, Int.ofNat 37266013190826602, Int.negSucc 21200563890945871, Int.ofNat 7486397039050428, Int.ofNat 1658552100515043, Int.negSucc 5789130748164627, Int.ofNat 5993298458567918, Int.negSucc 4111486239171862,
    Int.ofNat 1862915067429831, Int.negSucc 281136205583235, Int.negSucc 382313525318088, Int.ofNat 394003966220009, Int.negSucc 163934306954557, Int.negSucc 21486608857412, Int.ofNat 75109172574870, Int.negSucc 42755144544379,
    Int.negSucc 1255763356223, Int.ofNat 18179582978458, Int.negSucc 11005582289942, Int.negSucc 997926016618, Int.ofNat 5513821219326, Int.negSucc 2881535806520, Int.negSucc 853601437560, Int.ofNat 1894936560306,
    Int.negSucc 682348812353, Int.negSucc 543585197132, Int.ofNat 664903017421, Int.negSucc 85161623934, Int.negSucc 301920238784, Int.ofNat 213328460119, Int.ofNat 49139829283, Int.negSucc 155916515621,
    Int.ofNat 49967943612, Int.ofNat 54552577132, Int.negSucc 72416588780, Int.negSucc 40993573, Int.ofNat 39364526442, Int.negSucc 23322084633, Int.negSucc 5280124573, Int.ofNat 28934629099,
    Int.negSucc 1178548757, Int.negSucc 6184459329, Int.ofNat 13748663543, Int.negSucc 3751327792, Int.negSucc 14366766762, Int.ofNat 1135569069, Int.negSucc 4083681193, Int.negSucc 12196657241,
    Int.ofNat 4693353359, Int.ofNat 11560699438, Int.ofNat 204003878, Int.ofNat 1990254717, Int.ofNat 11224521412, Int.ofNat 3754191763, Int.negSucc 12418556194, Int.negSucc 15921110183,
    Int.negSucc 5327649534, Int.ofNat 7138762116, Int.ofNat 10773257923, Int.ofNat 5390472062, Int.negSucc 967190723, Int.negSucc 3304542586, Int.negSucc 2555629761, Int.negSucc 968851859,
    Int.ofNat 185139123, Int.ofNat 485477522, Int.ofNat 409558948, Int.ofNat 240329757, Int.ofNat 106617231, Int.ofNat 42942689, Int.ofNat 13253236, Int.ofNat 4099479
],
  [
    Int.ofNat 34303995673928207, Int.negSucc 69298681684219558, Int.ofNat 70928009004707884, Int.negSucc 72279072719701602, Int.ofNat 71697066100185102, Int.negSucc 67623669586466481, Int.ofNat 59209968590446332, Int.negSucc 46784157154766617,
    Int.ofNat 31932413056566106, Int.negSucc 17081547854782908, Int.ofNat 4706673964188949, Int.ofNat 3505281772956859, Int.negSucc 7162216571510219, Int.ofNat 7129580904457091, Int.negSucc 5010965307604616, Int.ofNat 2436220562172446,
    Int.negSucc 501902719358942, Int.negSucc 424471659207181, Int.ofNat 544155645918418, Int.negSucc 289732812890480, Int.ofNat 24637119465587, Int.ofNat 92170838248043, Int.negSucc 77706439903773, Int.ofNat 18670172840093,
    Int.ofNat 19007610831333, Int.negSucc 20877892970272, Int.ofNat 5695589755898, Int.ofNat 5558961954784, Int.negSucc 6164134659134, Int.ofNat 1308694824568, Int.ofNat 2134850204725, Int.negSucc 1944024697401,
    Int.ofNat 126326094746, Int.ofNat 919875096445, Int.negSucc 606262727782, Int.negSucc 120470081888, Int.ofNat 396523500588, Int.negSucc 163695445835, Int.negSucc 127388946524, Int.ofNat 155832566078,
    Int.negSucc 24673207210, Int.negSucc 85242931031, Int.ofNat 49032990660, Int.ofNat 16670760671, Int.negSucc 40380315244, Int.ofNat 10819213409, Int.ofNat 28076700999, Int.negSucc 9799238567,
    Int.negSucc 2929048377, Int.ofNat 20396367346, Int.negSucc 1641703873, Int.negSucc 14934281673, Int.ofNat 1570230624, Int.negSucc 1924480119, Int.negSucc 13648792677, Int.negSucc 2876253705,
    Int.ofNat 8174766400, Int.ofNat 4937776684, Int.ofNat 1910940083, Int.ofNat 5614729671, Int.ofNat 8429411447, Int.ofNat 967170704, Int.negSucc 12672021877, Int.negSucc 15858430992,
    Int.negSucc 3213127185, Int.ofNat 9370112410, Int.ofNat 10202885316, Int.ofNat 4004287187, Int.negSucc 1566254263, Int.negSucc 3465491510, Int.negSucc 2370898328, Int.negSucc 631919846,
    Int.ofNat 262735675, Int.ofNat 511863466, Int.ofNat 388900630, Int.ofNat 206156518, Int.ofNat 95035275, Int.ofNat 32772198, Int.ofNat 11276127, Int.ofNat 2801747
],
  [
    Int.negSucc 34684255615047272, Int.ofNat 68630618153743549, Int.negSucc 66251716232352383, Int.ofNat 61822312171775394, Int.negSucc 54925528030944467, Int.ofNat 45453318971798106, Int.negSucc 33879706773513998, Int.ofNat 21347863118732769,
    Int.negSucc 9477122050151272, Int.negSucc 83402904254314, Int.ofNat 6188207583250414, Int.negSucc 8577771383039409, Int.ofNat 7924383885246651, Int.negSucc 5517529764768231, Int.ofNat 2743916691943836, Int.negSucc 610730521738107,
    Int.negSucc 485565116216254, Int.ofNat 690127617866420, Int.negSucc 422451385287911, Int.ofNat 86599164593464, Int.ofNat 99338436497436, Int.negSucc 115416049048202, Int.ofNat 48430308850091, Int.ofNat 12386010342420,
    Int.negSucc 30107923889319, Int.ofNat 16192992385088, Int.ofNat 2162097690541, Int.negSucc 8908648369977, Int.ofNat 4995995958563, Int.ofNat 947713534723, Int.negSucc 3033684699861, Int.ofNat 1476710929652,
    Int.ofNat 608262223289, Int.negSucc 1125455129006, Int.ofNat 375758890901, Int.ofNat 378329930806, Int.negSucc 429124785197, Int.ofNat 43556536074, Int.ofNat 212260255750, Int.negSucc 160792456728,
    Int.negSucc 37011549431, Int.ofNat 105460456854, Int.negSucc 51165725847, Int.negSucc 37238463385, Int.ofNat 49354851368, Int.negSucc 3460604383, Int.negSucc 18128856285, Int.ofNat 23970322212,
    Int.ofNat 9739514195, Int.negSucc 9794143320, Int.ofNat 4588117146, Int.negSucc 598380613, Int.negSucc 12721993104, Int.negSucc 3274756028, Int.negSucc 2759977775, Int.negSucc 7320595838,
    Int.ofNat 5956924016, Int.ofNat 10864748596, Int.ofNat 350341500, Int.ofNat 3012518499, Int.ofNat 10386462390, Int.negSucc 920833297, Int.negSucc 16443891409, Int.negSucc 13747537810,
    Int.ofNat 315925653, Int.ofNat 9910371337, Int.ofNat 9613167230, Int.ofNat 2971867389, Int.negSucc 2521201049, Int.negSucc 3463727488, Int.negSucc 1972193946, Int.negSucc 460446979,
    Int.ofNat 407644571, Int.ofNat 511263081, Int.ofNat 348199840, Int.ofNat 187870157, Int.ofNat 73582915, Int.ofNat 28332123, Int.ofNat 7721530, Int.ofNat 2313544
]
]

private def c2_HH_7_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 20693920517254407, Int.negSucc 40313983054082584, Int.ofNat 37112134714338670, Int.negSucc 31881408737872429, Int.ofNat 24899697364084432, Int.negSucc 16726558768812102, Int.ofNat 8234066129121309, Int.negSucc 504900257017717,
    Int.negSucc 5408482760890687, Int.ofNat 8791275566245113, Int.negSucc 9510208560001791, Int.ofNat 8067926910305842, Int.negSucc 5421402139421672, Int.ofNat 2633271562439758, Int.negSucc 511933295353278, Int.negSucc 601461507485820,
    Int.ofNat 823123174020724, Int.negSucc 536407338923945, Int.ofNat 145135158652120, Int.ofNat 101613899508632, Int.negSucc 152010421659698, Int.ofNat 83957596812204, Int.negSucc 1512835272329, Int.negSucc 36441810928191,
    Int.ofNat 28975890412261, Int.negSucc 5160739525017, Int.negSucc 9700826303637, Int.ofNat 9438793748622, Int.negSucc 1987440906142, Int.negSucc 3230488561663, Int.ofNat 3187553618134, Int.negSucc 488368829950,
    Int.negSucc 1301908678976, Int.ofNat 1100420543135, Int.negSucc 7234082478, Int.negSucc 579445003738, Int.ofNat 359330712360, Int.ofNat 99354825310, Int.negSucc 267238839568, Int.ofNat 92681730984,
    Int.ofNat 90457914705, Int.negSucc 118304133932, Int.ofNat 4965348402, Int.ofNat 64239306267, Int.negSucc 39816648587, Int.negSucc 13260002647, Int.ofNat 44639670751, Int.negSucc 3923885174,
    Int.negSucc 16923956573, Int.ofNat 22665502885, Int.ofNat 1275517845, Int.negSucc 22699123276, Int.ofNat 2354407227, Int.ofNat 1760277853, Int.negSucc 16400394125, Int.negSucc 58193351,
    Int.ofNat 13920979780, Int.ofNat 2631358010, Int.negSucc 249799136, Int.ofNat 8750399142, Int.ofNat 7211605546, Int.negSucc 5892300858, Int.negSucc 15484752698, Int.negSucc 11823706476,
    Int.ofNat 2182322792, Int.ofNat 11570257462, Int.ofNat 8624009478, Int.ofNat 1241567876, Int.negSucc 2954547482, Int.negSucc 3330600219, Int.negSucc 1741635287, Int.negSucc 121808411,
    Int.ofNat 462682227, Int.ofNat 495516658, Int.ofNat 326631669, Int.ofNat 149094513, Int.ofNat 64824793, Int.ofNat 19556127, Int.ofNat 6475615, Int.ofNat 1386212
],
  [
    Int.negSucc 5673950667408232, Int.ofNat 10594042049104342, Int.negSucc 8417102127973933, Int.ofNat 5076381478409150, Int.negSucc 1011523126257915, Int.negSucc 3178638523925580, Int.ofNat 6811497814075996, Int.negSucc 9258128779462670,
    Int.ofNat 10113431851511640, Int.negSucc 9335640071645130, Int.ofNat 7283281522045260, Int.negSucc 4611673122405726, Int.ofNat 2054756264997525, Int.negSucc 180110450218336, Int.negSucc 776206233615580, Int.ofNat 925832525594610,
    Int.negSucc 603220083344965, Int.ofNat 176051295920274, Int.ofNat 109733696841299, Int.negSucc 186137935190178, Int.ofNat 119567470781593, Int.negSucc 19310179920818, Int.negSucc 39470618513989, Int.ofNat 42227258384022,
    Int.negSucc 15698038368108, Int.negSucc 7753116342254, Int.ofNat 13588094330114, Int.negSucc 6462475441233, Int.negSucc 1944581101893, Int.ofNat 4644116841464, Int.negSucc 2285654814333, Int.negSucc 796157909629,
    Int.ofNat 1742093700801, Int.negSucc 737684773058, Int.negSucc 443996914974, Int.ofNat 693397139709, Int.negSucc 201577286759, Int.negSucc 264690811004, Int.ofNat 273838346090, Int.negSucc 31204710093,
    Int.negSucc 148623144183, Int.ofNat 98240389095, Int.ofNat 19222240221, Int.negSucc 69783889627, Int.ofNat 29595770495, Int.ofNat 31529401041, Int.negSucc 22892978877, Int.ofNat 4128490568,
    Int.ofNat 23303528215, Int.negSucc 7221003217, Int.negSucc 11178263908, Int.ofNat 2774295812, Int.negSucc 6230389643, Int.negSucc 10343729253, Int.negSucc 1629779435, Int.ofNat 1452252561,
    Int.ofNat 5573517694, Int.ofNat 7567739255, Int.ofNat 2409226890, Int.ofNat 4408197707, Int.ofNat 6537721205, Int.negSucc 6544362446, Int.negSucc 18153866373, Int.negSucc 9290552449,
    Int.ofNat 6309664973, Int.ofNat 11397457913, Int.ofNat 7059819155, Int.ofNat 261204249, Int.negSucc 3600925271, Int.negSucc 3188392594, Int.negSucc 1221522874, Int.ofNat 26499854,
    Int.ofNat 542398950, Int.ofNat 484526523, Int.ofNat 269702891, Int.ofNat 134327444, Int.ofNat 45429120, Int.ofNat 16691111, Int.ofNat 3891931, Int.ofNat 1127019
],
  [
    Int.negSucc 3026237345062712, Int.ofNat 6341383971169985, Int.negSucc 7137117154720342, Int.ofNat 8235809214518735, Int.negSucc 9331210167132182, Int.ofNat 10071380407224294, Int.negSucc 10141462945593991, Int.ofNat 9357745830272244,
    Int.negSucc 7743107401346329, Int.ofNat 5547002409517995, Int.negSucc 3187164974074615, Int.ofNat 1121705166203299, Int.ofNat 302250304275931, Int.negSucc 959170237803214, Int.ofNat 964330881331093, Int.negSucc 595384705119798,
    Int.ofNat 158262540792565, Int.ofNat 134336501423595, Int.negSucc 217554789227061, Int.ofNat 149078590147431, Int.negSucc 35336703223752, Int.negSucc 40968358577558, Int.ofNat 54646399972714, Int.negSucc 27794479496110,
    Int.negSucc 3368606526673, Int.ofNat 16665354715506, Int.negSucc 11810494661556, Int.ofNat 922717974925, Int.ofNat 5305972812681, Int.negSucc 4461871487706, Int.ofNat 546418747806, Int.ofNat 1950872229194,
    Int.negSucc 1658103998532, Int.ofNat 108725576991, Int.ofNat 829036171242, Int.negSucc 612740063200, Int.negSucc 64427499331, Int.ofNat 384870770020, Int.negSucc 220852366710, Int.negSucc 94312567209,
    Int.ofNat 181200104749, Int.negSucc 68673616790, Int.negSucc 72238937049, Int.ofNat 85505513674, Int.negSucc 5031440479, Int.negSucc 41093401375, Int.ofNat 41726084073, Int.ofNat 13962259613,
    Int.negSucc 26434846994, Int.ofNat 12996849680, Int.ofNat 7030818702, Int.negSucc 24008170730, Int.negSucc 1622454584, Int.ofNat 5083759822, Int.negSucc 14103729416, Int.ofNat 1795866556,
    Int.ofNat 16990493797, Int.ofNat 1199965277, Int.negSucc 1706721266, Int.ofNat 10511227866, Int.ofNat 4113903686, Int.negSucc 13135885645, Int.negSucc 16007076191, Int.negSucc 5084664907,
    Int.ofNat 7490046685, Int.ofNat 11777448973, Int.ofNat 5792768011, Int.negSucc 1504063821, Int.negSucc 3796518329, Int.negSucc 2721544880, Int.negSucc 978021486, Int.ofNat 304137086,
    Int.ofNat 571043905, Int.ofNat 427057496, Int.ofNat 249724354, Int.ofNat 96450146, Int.ofNat 39550564, Int.ofNat 10120423, Int.ofNat 3219286, Int.ofNat 567988
],
  [
    Int.ofNat 4897705774335015, Int.negSucc 9776744493971174, Int.ofNat 9687904987336673, Int.negSucc 9440337543438235, Int.ofNat 8918267560971178, Int.negSucc 8021871249048336, Int.ofNat 6715210047010900, Int.negSucc 5063674875370361,
    Int.ofNat 3242518283311018, Int.negSucc 1504644598617960, Int.ofNat 110520292603211, Int.ofNat 756592819505601, Int.negSucc 1054865338793873, Int.ofNat 895726041273741, Int.negSucc 494826643586235, Int.ofNat 83254385501775,
    Int.ofNat 178403252979137, Int.negSucc 243708355450364, Int.ofNat 166038755164128, Int.negSucc 43103467033842, Int.negSucc 44188644727606, Int.ofNat 65857181754828, Int.negSucc 39497912148808, Int.ofNat 2191933858277,
    Int.ofNat 18523577504171, Int.negSucc 17251920638427, Int.ofNat 4987768701314, Int.ofNat 4893973484256, Int.negSucc 6545199223104, Int.ofNat 2568992642277, Int.ofNat 1515404542781, Int.negSucc 2507720128074,
    Int.ofNat 1033751013897, Int.ofNat 626077265004, Int.negSucc 1009988832205, Int.ofNat 352489465186, Int.ofNat 322880886592, Int.negSucc 424947900434, Int.ofNat 86170141843, Int.ofNat 178343770494,
    Int.negSucc 175408793101, Int.negSucc 3336851062, Int.ofNat 102164978511, Int.negSucc 57493843099, Int.negSucc 23015954322, Int.ofNat 60442199248, Int.negSucc 6769761955, Int.negSucc 25585602662,
    Int.ofNat 28649112608, Int.ofNat 4164771911, Int.negSucc 27796976832, Int.ofNat 2411849066, Int.ofNat 4339900620, Int.negSucc 16752767043, Int.negSucc 1588189755, Int.ofNat 12435338019,
    Int.ofNat 4049104798, Int.ofNat 1878504988, Int.ofNat 6044792545, Int.ofNat 5641399207, Int.negSucc 773512253, Int.negSucc 12044450100, Int.negSucc 15872927493, Int.negSucc 2730199793,
    Int.ofNat 11179883728, Int.ofNat 10878792127, Int.ofNat 3367896959, Int.negSucc 2258363326, Int.negSucc 3910802800, Int.negSucc 2469594623, Int.negSucc 429047583, Int.ofNat 412596492,
    Int.ofNat 568258306, Int.ofNat 409585569, Int.ofNat 186005815, Int.ofNat 85882713, Int.ofNat 24355375, Int.ofNat 8530850, Int.ofNat 1628751, Int.ofNat 455107
],
  [
    Int.negSucc 3118868575705979, Int.ofNat 6123117389464728, Int.negSucc 5775440196237182, Int.ofNat 5188418323595727, Int.negSucc 4367491813413157, Int.ofNat 3347523629735785, Int.negSucc 2206485234299785, Int.ofNat 1065893208781740,
    Int.negSucc 72447910367486, Int.negSucc 638319569124400, Int.ofNat 985065777979576, Int.negSucc 972711038979154, Int.ofNat 695853788671668, Int.negSucc 307611058980637, Int.negSucc 35982927256912, Int.ofNat 231289177783202,
    Int.negSucc 256735439769356, Int.ofNat 163732354756950, Int.negSucc 37042443292353, Int.negSucc 52210643049874, Int.ofNat 75840154657875, Int.negSucc 48824891400066, Int.ofNat 6976011173605, Int.ofNat 19813657315287,
    Int.negSucc 22301051912978, Int.ofNat 9595028037673, Int.ofNat 3531871654312, Int.negSucc 8199635077465, Int.ofNat 4976675301596, Int.ofNat 382206374061, Int.negSucc 3005227683299, Int.ofNat 2142758406818,
    Int.ofNat 30221650062, Int.negSucc 1212412643977, Int.ofNat 873361268484, Int.ofNat 55839382071, Int.negSucc 549701315674, Int.ofNat 345305220519, Int.ofNat 69966276633, Int.negSucc 262750449953,
    Int.ofNat 128041996817, Int.ofNat 63220982434, Int.negSucc 118564880645, Int.ofNat 41562183077, Int.ofNat 52274359136, Int.negSucc 45121715920, Int.ofNat 8546132337, Int.ofNat 34094260570,
    Int.negSucc 19726358000, Int.negSucc 9817608549, Int.ofNat 10366655549, Int.negSucc 13927451373, Int.negSucc 10052927594, Int.ofNat 5252354599, Int.negSucc 4369987323, Int.ofNat 2473648111,
    Int.ofNat 14563710578, Int.ofNat 2013078472, Int.negSucc 1315574017, Int.ofNat 8643865828, Int.negSucc 1170161452, Int.negSucc 18193912133, Int.negSucc 13075825415, Int.ofNat 3283669949,
    Int.ofNat 11351636904, Int.ofNat 9448522869, Int.ofNat 2082738289, Int.negSucc 3590344947, Int.negSucc 3853137916, Int.negSucc 1736726174, Int.negSucc 212205124, Int.ofNat 569874666,
    Int.ofNat 573371056, Int.ofNat 322443900, Int.ofNat 169983834, Int.ofNat 54148700, Int.ofNat 20957960, Int.ofNat 4356474, Int.ofNat 1329821, Int.ofNat 180700
],
  [
    Int.ofNat 934848628577374, Int.negSucc 1785359957596073, Int.ofNat 1539550392025456, Int.negSucc 1155132530940026, Int.ofNat 672950389242000, Int.negSucc 152793889540666, Int.negSucc 330885016588536, Int.ofNat 700510896974491,
    Int.negSucc 893881626978543, Int.ofNat 884213338085297, Int.negSucc 693705193523551, Int.ofNat 391882375541366, Int.negSucc 75844025539995, Int.negSucc 162592716069045, Int.ofNat 269231105583573, Int.negSucc 244597139040198,
    Int.ofNat 136899819747946, Int.negSucc 14810563763313, Int.negSucc 65802199795351, Int.ofNat 83787942947863, Int.negSucc 53745879467132, Int.ofNat 8870199017750, Int.ofNat 21601343054141, Int.negSucc 26739312129843,
    Int.ofNat 13931831400037, Int.ofNat 1772279497873, Int.negSucc 9395437276462, Int.ofNat 7451417423810, Int.negSucc 1274151164645, Int.negSucc 3051950560761, Int.ofNat 3253409734606, Int.negSucc 923003967611,
    Int.negSucc 1093644603175, Int.ofNat 1368991690731, Int.negSucc 415822395615, Int.negSucc 484451675198, Int.ofNat 588291092552, Int.negSucc 148835701393, Int.negSucc 254909527901, Int.ofNat 257324455671,
    Int.negSucc 32871962867, Int.negSucc 139680634133, Int.ofNat 114451382984, Int.ofNat 17481283879, Int.negSucc 73447052044, Int.ofNat 50562484901, Int.ofNat 28910952213, Int.negSucc 44785317554,
    Int.ofNat 13885571339, Int.ofNat 19140937785, Int.negSucc 33489999889, Int.negSucc 4734506601, Int.ofNat 13882158927, Int.negSucc 16682944482, Int.negSucc 2673171572, Int.ofNat 20831719335,
    Int.ofNat 2909906642, Int.negSucc 4154653769, Int.ofNat 9222242372, Int.ofNat 5480357473, Int.negSucc 10188424193, Int.negSucc 15540659965, Int.negSucc 8825376185, Int.ofNat 4773327424,
    Int.ofNat 13168664852, Int.ofNat 8049831573, Int.negSucc 653664565, Int.negSucc 3988052290, Int.negSucc 3337656288, Int.negSucc 1438019379, Int.ofNat 238251165, Int.ofNat 632050543,
    Int.ofNat 493011119, Int.ofNat 303902226, Int.ofNat 110869975, Int.ofNat 47660808, Int.ofNat 10869423, Int.ofNat 3628953, Int.ofNat 530335, Int.ofNat 142846
],
  [
    Int.ofNat 159863465596227, Int.negSucc 347856031434049, Int.ofNat 425774966535050, Int.negSucc 534846951429008, Int.ofNat 646438090177766, Int.negSucc 726604514795432, Int.ofNat 743231046834090, Int.negSucc 675323459829749,
    Int.ofNat 521628365449707, Int.negSucc 305328437538326, Int.ofNat 70819353785659, Int.ofNat 128173759420353, Int.negSucc 246630224203645, Int.ofNat 265073489291030, Int.negSucc 197540162630467, Int.ofNat 85434967250495,
    Int.ofNat 20500807123877, Int.negSucc 81946466158895, Int.ofNat 87367966629139, Int.negSucc 52259505227622, Int.ofNat 6204335141594, Int.ofNat 24791623206864, Int.negSucc 30454008559133, Int.ofNat 17223448736650,
    Int.ofNat 336571671786, Int.negSucc 10324146622805, Int.ofNat 9716709754511, Int.negSucc 3123021100043, Int.negSucc 2723626616919, Int.ofNat 4208328303670, Int.negSucc 2066989086068, Int.negSucc 666527369687,
    Int.ofNat 1741231470836, Int.negSucc 1018001575269, Int.negSucc 211362978561, Int.ofNat 751417883618, Int.negSucc 457239234016, Int.negSucc 113961827065, Int.ofNat 342163465230, Int.negSucc 188185875790,
    Int.negSucc 78011202425, Int.ofNat 164335081040, Int.negSucc 58326403964, Int.negSucc 54059920990, Int.ofNat 81814373711, Int.negSucc 3663339695, Int.negSucc 40016062281, Int.ofNat 34831513853,
    Int.ofNat 6954935439, Int.negSucc 34395719518, Int.ofNat 3992742803, Int.ofNat 6046657515, Int.negSucc 17642288206, Int.ofNat 347788531, Int.ofNat 11021053396, Int.ofNat 2851230084,
    Int.ofNat 5730568887, Int.ofNat 5189482470, Int.ofNat 1333790071, Int.ofNat 1613859667, Int.negSucc 7961585594, Int.negSucc 17914432746, Int.negSucc 6333347979, Int.ofNat 10827613952,
    Int.ofNat 12319344792, Int.ofNat 4889786179, Int.negSucc 1661941602, Int.negSucc 4425274876, Int.negSucc 3083350888, Int.negSucc 625581316, Int.ofNat 397166902, Int.ofNat 639584930,
    Int.ofNat 483056473, Int.ofNat 207970223, Int.ofNat 100053188, Int.ofNat 25283888, Int.ofNat 9249792, Int.ofNat 1461039, Int.ofNat 427801, Int.ofNat 39672
],
  [
    Int.negSucc 262494205269330, Int.ofNat 521780973596541, Int.negSucc 509786084128329, Int.ofNat 482550006789159, Int.negSucc 431892296709069, Int.ofNat 351240232287491, Int.negSucc 239674631970097, Int.ofNat 105042725637273,
    Int.ofNat 35033889069117, Int.negSucc 156008748964475, Int.ofNat 232934358587466, Int.negSucc 249376689592947, Int.ofNat 204905983570098, Int.negSucc 117540799828832, Int.ofNat 18518736217455, Int.ofNat 59144844001668,
    Int.negSucc 93714018575180, Int.ofNat 82862626432241, Int.negSucc 42725374403355, Int.negSucc 1723043171710, Int.ofNat 29580993818695, Int.negSucc 33136670574478, Int.ofNat 18746897524753, Int.negSucc 27663889075,
    Int.negSucc 11345911381108, Int.ofNat 11659366253260, Int.negSucc 4841481317343, Int.negSucc 2206752639039, Int.ofNat 4945924917939, Int.negSucc 3234835207797, Int.negSucc 2920483432, Int.ofNat 1907184584803,
    Int.negSucc 1624779222747, Int.ofNat 224482798237, Int.ofNat 775601270132, Int.negSucc 767826865662, Int.ofNat 129400847849, Int.ofNat 351573229262, Int.negSucc 358263294903, Int.ofNat 48829982651,
    Int.ofNat 177378241651, Int.negSucc 157886994161, Int.ofNat 9454651863, Int.ofNat 100667787620, Int.negSucc 61606489569, Int.negSucc 7672334493, Int.ofNat 55265007322, Int.negSucc 28930542537,
    Int.negSucc 19331165032, Int.ofNat 22991663954, Int.negSucc 18062771461, Int.negSucc 15888273076, Int.ofNat 14355312920, Int.negSucc 5586864323, Int.negSucc 3103611697, Int.ofNat 20271963192,
    Int.ofNat 3779697311, Int.negSucc 6890341947, Int.ofNat 8477376566, Int.ofNat 2306855640, Int.negSucc 17889851290, Int.negSucc 14759312707, Int.ofNat 1647417699, Int.ofNat 11021331905,
    Int.ofNat 11090957653, Int.ofNat 3408319410, Int.negSucc 3802985908, Int.negSucc 4442260391, Int.negSucc 2072243168, Int.negSucc 352496725, Int.ofNat 636025169, Int.ofNat 661927028,
    Int.ofNat 354296471, Int.ofNat 193007431, Int.ofNat 54765297, Int.ofNat 22012432, Int.ofNat 3780713, Int.ofNat 1203771, Int.ofNat 119361, Int.ofNat 30979
]
]

private def c2_HH_7_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 35284750079177, Int.negSucc 63132386584208, Int.ofNat 40935181053179, Int.negSucc 4737324305097, Int.negSucc 43305078554900, Int.ofNat 98536572080034, Int.negSucc 153285672005325, Int.ofNat 197194453774484,
    Int.negSucc 219204640888219, Int.ofNat 210740541010930, Int.negSucc 169548642220464, Int.ofNat 102239902900827, Int.negSucc 24133926511820, Int.negSucc 44778630289696, Int.ofNat 86604098812846, Int.negSucc 92622065803507,
    Int.ofNat 67003187743038, Int.negSucc 25035079311256, Int.negSucc 13854963814975, Int.ofNat 34878669107255, Int.negSucc 33915206171342, Int.ofNat 17758324762432, Int.ofNat 1295186814582, Int.negSucc 12776252934179,
    Int.ofNat 13197198655743, Int.negSucc 6087664527488, Int.negSucc 1820446875269, Int.ofNat 5559248438612, Int.negSucc 4326404277082, Int.ofNat 771112899497, Int.ofNat 1890557994700, Int.negSucc 2172586181732,
    Int.ofNat 779684803070, Int.ofNat 629678480611, Int.negSucc 1010363800102, Int.ofNat 444158459816, Int.ofNat 243112909404, Int.negSucc 476978399393, Int.ofNat 213292417972, Int.ofNat 123686260217,
    Int.negSucc 227218090695, Int.ofNat 94327163331, Int.ofNat 85218415730, Int.negSucc 108467612247, Int.ofNat 34932112974, Int.ofNat 60048741245, Int.negSucc 59887618878, Int.ofNat 1872117892,
    Int.ofNat 35845860456, Int.negSucc 38894702822, Int.negSucc 13111057044, Int.ofNat 23547450930, Int.negSucc 15662412172, Int.negSucc 7297046668, Int.ofNat 23917866354, Int.ofNat 4394608800,
    Int.negSucc 5903365054, Int.ofNat 8283274981, Int.ofNat 4589770760, Int.negSucc 9246814050, Int.negSucc 13921528183, Int.negSucc 10448444828, Int.ofNat 2908671868, Int.ofNat 14394712759,
    Int.ofNat 9593822567, Int.negSucc 485034885, Int.negSucc 4331259613, Int.negSucc 3796615569, Int.negSucc 1731883233, Int.ofNat 290190432, Int.ofNat 726745202, Int.ofNat 539880167,
    Int.ofNat 339576966, Int.ofNat 110209988, Int.ofNat 48856609, Int.ofNat 9192247, Int.ofNat 3184716, Int.ofNat 339023, Int.ofNat 95239, Int.ofNat 4506
],
  [
    Int.ofNat 83888778701552, Int.negSucc 169349467855374, Int.ofNat 173451344961232, Int.negSucc 178340675994180, Int.ofNat 181108964671494, Int.negSucc 178046096988618, Int.ofNat 165192402878731, Int.negSucc 139530439282620,
    Int.ofNat 100306862866126, Int.negSucc 50387694614007, Int.negSucc 3358710064305, Int.ofNat 50988407138758, Int.negSucc 82179793701104, Int.ofNat 89844488317937, Int.negSucc 73411362624020, Int.ofNat 39925651576791,
    Int.negSucc 1999781958161, Int.negSucc 26972502601879, Int.ofNat 38328610439417, Int.negSucc 31533110034172, Int.ofNat 13745114557558, Int.ofNat 4463756735734, Int.negSucc 14591674909706, Int.ofNat 14124581264365,
    Int.negSucc 6526147810955, Int.negSucc 1870862916955, Int.ofNat 6161760255587, Int.negSucc 5234429506182, Int.ofNat 1465802399869, Int.ofNat 1807533919285, Int.negSucc 2642735617318, Int.ofNat 1366381395052,
    Int.ofNat 369179234210, Int.negSucc 1179041022369, Int.ofNat 796107587975, Int.ofNat 28589942351, Int.negSucc 526551834235, Int.ofNat 404478357635, Int.negSucc 9490535412, Int.negSucc 243263920344,
    Int.ofNat 194541357120, Int.ofNat 12525647579, Int.negSucc 119367886647, Int.ofNat 89482393285, Int.ofNat 26853638231, Int.negSucc 66924867983, Int.ofNat 33351864772, Int.ofNat 20033559627,
    Int.negSucc 45657131197, Int.ofNat 3082110952, Int.ofNat 13154932968, Int.negSucc 20655459074, Int.ofNat 1904639820, Int.ofNat 13480812793, Int.negSucc 52543322, Int.ofNat 7926802893,
    Int.ofNat 6478737350, Int.negSucc 3568742545, Int.ofNat 1153915207, Int.negSucc 4508089055, Int.negSucc 18688183254, Int.negSucc 8281449493, Int.ofNat 11570770774, Int.ofNat 13404814789,
    Int.ofNat 5387105410, Int.negSucc 1613687415, Int.negSucc 5004914454, Int.negSucc 3532699552, Int.negSucc 598049784, Int.ofNat 486044777, Int.ofNat 714440668, Int.ofNat 538008731,
    Int.ofNat 205303957, Int.ofNat 100936231, Int.ofNat 20997909, Int.ofNat 7924631, Int.ofNat 909985, Int.ofNat 276609, Int.ofNat 13918, Int.ofNat 3481
],
  [
    Int.negSucc 47985292716996, Int.ofNat 93927191959976, Int.negSucc 87644737631073, Int.ofNat 76677405638566, Int.negSucc 60566672184804, Int.ofNat 39146050161826, Int.negSucc 13062976966102, Int.negSucc 15826713396233,
    Int.ofNat 44181306292546, Int.negSucc 67460171876526, Int.ofNat 80770823335260, Int.negSucc 80380622308876, Int.ofNat 65354504699100, Int.negSucc 38705934554039, Int.ofNat 7227856790931, Int.ofNat 20322469468486,
    Int.negSucc 36264256331709, Int.ofNat 37082444811261, Int.negSucc 24940036414072, Int.ofNat 6764711384202, Int.ofNat 9028203894126, Int.negSucc 16361982903621, Int.ofNat 14128584281876, Int.negSucc 5908933873956,
    Int.negSucc 2541065554428, Int.ofNat 6821755143401, Int.negSucc 5884216644337, Int.ofNat 1930187361666, Int.ofNat 1759572943219, Int.negSucc 3024078855030, Int.ofNat 1891204978642, Int.ofNat 70142902608,
    Int.negSucc 1268301641983, Int.ofNat 1121960462580, Int.negSucc 232886453108, Int.negSucc 511092081308, Int.ofNat 582036453587, Int.negSucc 185080217862, Int.negSucc 215112237738, Int.ofNat 292013176200,
    Int.negSucc 94999467724, Int.negSucc 99880617193, Int.ofNat 150626562577, Int.negSucc 35766527600, Int.negSucc 57862393524, Int.ofNat 74592387122, Int.negSucc 17912372398, Int.negSucc 43950790028,
    Int.ofNat 33455690330, Int.negSucc 10758526029, Int.negSucc 27948907162, Int.ofNat 21428582227, Int.ofNat 213638309, Int.negSucc 10148504079, Int.ofNat 23172424245, Int.ofNat 7356586827,
    Int.negSucc 12342491865, Int.ofNat 6766881685, Int.ofNat 4540558723, Int.negSucc 18392114026, Int.negSucc 15218944206, Int.ofNat 2316764184, Int.ofNat 11295568726, Int.ofNat 11899851567,
    Int.ofNat 3848998980, Int.negSucc 4547172777, Int.negSucc 5039341239, Int.negSucc 2103726585, Int.negSucc 287195873, Int.ofNat 765753361, Int.ofNat 749671513, Int.ofNat 351933338,
    Int.ofNat 193481992, Int.ofNat 45041114, Int.ofNat 18546840, Int.ofNat 2310187, Int.ofNat 759751, Int.ofNat 40786, Int.ofNat 11001, Int.ofNat 0
],
  [
    Int.negSucc 16563963777877, Int.ofNat 34559745674292, Int.negSucc 38735349359224, Int.ofNat 45208140760673, Int.negSucc 53198617133220, Int.ofNat 61464882505318, Int.negSucc 68345097347768, Int.ofNat 71825397556815,
    Int.negSucc 69913772679788, Int.ofNat 61140041587103, Int.negSucc 45260747580737, Int.ofNat 23795604124871, Int.negSucc 188015105284, Int.negSucc 20764911084684, Int.ofNat 34230224170799, Int.negSucc 37046158250581,
    Int.ofNat 29202889239513, Int.negSucc 14170299940980, Int.negSucc 2143727011797, Int.ofNat 13798668065552, Int.negSucc 17223092672583, Int.ofNat 12756794080592, Int.negSucc 4057249082088, Int.negSucc 3895254978909,
    Int.ofNat 7538697362424, Int.negSucc 6210494021064, Int.ofNat 2040994322798, Int.ofNat 1864236397682, Int.negSucc 3361534307561, Int.ofNat 2325110244291, Int.negSucc 211505038772, Int.negSucc 1296370989939,
    Int.ofNat 1395569932423, Int.negSucc 513671774338, Int.negSucc 425760215831, Int.ofNat 705528836267, Int.negSucc 370374203977, Int.negSucc 133731810222, Int.ofNat 348801145777, Int.negSucc 202877753988,
    Int.negSucc 48731835637, Int.ofNat 184735402925, Int.negSucc 99584549779, Int.negSucc 32518347586, Int.ofNat 102055336253, Int.negSucc 54032780364, Int.negSucc 32833458237, Int.ofNat 55020760961,
    Int.negSucc 33072036908, Int.negSucc 30083343235, Int.ofNat 33979787933, Int.negSucc 8921263074, Int.negSucc 14612003072, Int.ofNat 27141983881, Int.ofNat 6976995396, Int.negSucc 9619756931,
    Int.ofNat 7706879707, Int.ofNat 3702854863, Int.negSucc 10897514142, Int.negSucc 12476635556, Int.negSucc 9581116209, Int.ofNat 2594435687, Int.ofNat 15751836853, Int.ofNat 10352606902,
    Int.negSucc 1438597724, Int.negSucc 5080682795, Int.negSucc 3995063800, Int.negSucc 1731966492, Int.ofNat 514995539, Int.ofNat 872730982, Int.ofNat 549714276, Int.ofNat 342344318,
    Int.ofNat 90623513, Int.ofNat 40809293, Int.ofNat 5550740, Int.ofNat 1975203, Int.ofNat 113551, Int.ofNat 33004, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29542488167187, Int.negSucc 58843636993872, Int.ofNat 57997158881082, Int.negSucc 56211364954675, Int.ofNat 52967130102805, Int.negSucc 47666742440070, Int.ofNat 39770412008801, Int.negSucc 29013382782858,
    Int.ofNat 15648638193556, Int.negSucc 652060428607, Int.negSucc 14192690123431, Int.ofNat 26505684651255, Int.negSucc 33789543229774, Int.ofNat 34253041927515, Int.negSucc 27568360009743, Int.ofNat 15423065553056,
    Int.negSucc 1246714014495, Int.negSucc 10696214149390, Int.ofNat 16931621509722, Int.negSucc 16094236757471, Int.ofNat 9629419685545, Int.negSucc 1028680713830, Int.negSucc 5720893724125, Int.ofNat 8108522131871,
    Int.negSucc 6045888550574, Int.ofNat 1660807753222, Int.ofNat 2228982256972, Int.negSucc 3693517874093, Int.ofNat 2624331518065, Int.negSucc 386771717566, Int.negSucc 1341556620487, Int.ofNat 1636457664305,
    Int.negSucc 788098057818, Int.negSucc 304374374217, Int.ofNat 792254983044, Int.negSucc 561634375244, Int.negSucc 502329881, Int.ofNat 358756774589, Int.negSucc 310476328768, Int.ofNat 43214080889,
    Int.ofNat 174669314002, Int.negSucc 157047085673, Int.ofNat 24170540602, Int.ofNat 96320094815, Int.negSucc 84051165403, Int.negSucc 36049778, Int.ofNat 50227727314, Int.negSucc 51756685714,
    Int.negSucc 11485827240, Int.ofNat 29393380366, Int.negSucc 20829443108, Int.negSucc 3178290466, Int.ofNat 20967661146, Int.negSucc 1574550533, Int.ofNat 5185450895, Int.ofNat 9131580433,
    Int.negSucc 7172589550, Int.negSucc 2238869462, Int.negSucc 2063195108, Int.negSucc 18171507036, Int.negSucc 8664145415, Int.ofNat 13935723415, Int.ofNat 14482341011, Int.ofNat 4356878313,
    Int.negSucc 2501981012, Int.negSucc 5600016714, Int.negSucc 3702976571, Int.negSucc 246470158, Int.ofNat 727237156, Int.ofNat 768832507, Int.ofNat 554450374, Int.ofNat 170706492,
    Int.ofNat 84339016, Int.ofNat 12628100, Int.ofNat 4863904, Int.ofNat 300702, Int.ofNat 94124, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5364290468462, Int.ofNat 9990901592442, Int.negSucc 7780165180076, Int.ofNat 4124979122604, Int.ofNat 884915150251, Int.negSucc 7024986953661, Int.ofNat 13874983910340, Int.negSucc 20747504381506,
    Int.ofNat 26701282051799, Int.negSucc 30603610818295, Int.ofNat 31364689207752, Int.negSucc 28219584264546, Int.ofNat 21131029953847, Int.negSucc 11009384907847, Int.negSucc 215111969426, Int.ofNat 10027714041430,
    Int.negSucc 15982577785284, Int.ofNat 16676577117803, Int.negSucc 12312578683620, Int.ofNat 4877228834512, Int.ofNat 2666311618828, Int.negSucc 7473991705749, Int.ofNat 8157029241109, Int.negSucc 5214025872115,
    Int.ofNat 744356522034, Int.ofNat 2831692344659, Int.negSucc 3969606590230, Int.ofNat 2710141047602, Int.negSucc 373494362724, Int.negSucc 1453920859708, Int.ofNat 1838427893166, Int.negSucc 997064862328,
    Int.negSucc 207569573976, Int.ofNat 866470769440, Int.negSucc 737999421221, Int.ofNat 140358965442, Int.ofNat 347458094391, Int.negSucc 415154934406, Int.ofNat 156045956405, Int.ofNat 141648677824,
    Int.negSucc 211641411128, Int.ofNat 103203456861, Int.ofNat 67325060787, Int.negSucc 115669910404, Int.ofNat 52023575281, Int.ofNat 29195195025, Int.negSucc 71941087683, Int.ofNat 24616100741,
    Int.ofNat 14799589145, Int.negSucc 40186625433, Int.ofNat 18973036479, Int.ofNat 14680304860, Int.negSucc 16440009008, Int.ofNat 20523310768, Int.ofNat 13013460170, Int.negSucc 17565772006,
    Int.ofNat 2834207029, Int.ofNat 6821907743, Int.negSucc 19512954113, Int.negSucc 15361669879, Int.ofNat 5913377256, Int.ofNat 12777195900, Int.ofNat 11338063658, Int.ofNat 2982935113,
    Int.negSucc 5869109731, Int.negSucc 5586254076, Int.negSucc 1659921286, Int.ofNat 78504556, Int.ofNat 929472976, Int.ofNat 810113728, Int.ofNat 300139589, Int.ofNat 163436105,
    Int.ofNat 27208378, Int.ofNat 11350111, Int.ofNat 758258, Int.ofNat 255482, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12293014216268, Int.ofNat 24806608554546, Int.negSucc 25411189816464, Int.ofNat 26252340982175, Int.negSucc 27064945779075, Int.ofNat 27501261871815, Int.negSucc 27122137931078, Int.ofNat 25488240760059,
    Int.negSucc 22207352730393, Int.ofNat 17112297545671, Int.negSucc 10340135535044, Int.ofNat 2509526541727, Int.ofNat 5348463974424, Int.negSucc 11841892769120, Int.ofNat 15641519442481, Int.negSucc 15806775579224,
    Int.ofNat 12329086780620, Int.negSucc 6195148137361, Int.negSucc 662141202728, Int.ofNat 6101268779920, Int.negSucc 8448314757345, Int.ofNat 7309870149050, Int.negSucc 3639560599915, Int.negSucc 622926187373,
    Int.ofNat 3551921384803, Int.negSucc 4101273875068, Int.ofNat 2539070445033, Int.negSucc 148393010136, Int.negSucc 1636555247953, Int.ofNat 1988076211806, Int.negSucc 1113727111362, Int.negSucc 160801457570,
    Int.ofNat 924529070862, Int.negSucc 873709745693, Int.ofNat 259512595855, Int.ofNat 322372010419, Int.negSucc 490969515748, Int.ofNat 258783625543, Int.ofNat 97659272103, Int.negSucc 248278727108,
    Int.ofNat 173568686340, Int.ofNat 29497720773, Int.negSucc 136198287697, Int.ofNat 100843038393, Int.ofNat 5624624178, Int.negSucc 85339798181, Int.ofNat 55991226351, Int.negSucc 1438103540,
    Int.negSucc 54212244984, Int.ofNat 36903311372, Int.ofNat 9508764271, Int.negSucc 25483182905, Int.ofNat 26999343148, Int.ofNat 13675903684, Int.negSucc 16658549936, Int.ofNat 5458601212,
    Int.ofNat 5282730364, Int.negSucc 14699346629, Int.negSucc 12338936917, Int.negSucc 5378603513, Int.ofNat 4359047711, Int.ofNat 16666007885, Int.ofNat 9985523216, Int.negSucc 3746337141,
    Int.negSucc 6288841528, Int.negSucc 3650618152, Int.negSucc 1273141569, Int.ofNat 887799068, Int.ofNat 1038663353, Int.ofNat 490214332, Int.ofNat 296171759, Int.ofNat 55516916,
    Int.ofNat 25105590, Int.ofNat 1822466, Int.ofNat 660729, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8470092539561, Int.negSucc 16683705666008, Int.ofNat 15914121567992, Int.negSucc 14553455344838, Int.ofNat 12546365392976, Int.negSucc 9803197551469, Int.ofNat 6328510109541, Int.negSucc 2178458041267,
    Int.negSucc 2395879508765, Int.ofNat 7016379365482, Int.negSucc 11081181142363, Int.ofNat 13940585270817, Int.negSucc 14924345304413, Int.ofNat 13654222531718, Int.negSucc 10130176888324, Int.ofNat 4979258149598,
    Int.ofNat 699659971860, Int.negSucc 5469670814062, Int.ofNat 8103804723474, Int.negSucc 7947879425223, Int.ofNat 5325669427504, Int.negSucc 1392948649383, Int.negSucc 2226014932528, Int.ofNat 4186166159833,
    Int.negSucc 3959647923712, Int.ofNat 2058200121897, Int.ofNat 302454086914, Int.negSucc 1899919153851, Int.ofNat 2088707134561, Int.negSucc 1134234464967, Int.negSucc 183509610092, Int.ofNat 990452729513,
    Int.negSucc 980232928979, Int.ofNat 361032006128, Int.ofNat 287313669720, Int.negSucc 539994135152, Int.ofNat 351102248955, Int.ofNat 33141256797, Int.negSucc 255469428406, Int.ofNat 229499064037,
    Int.negSucc 22175691033, Int.negSucc 127041714988, Int.ofNat 134437950106, Int.negSucc 27912187145, Int.negSucc 76639600249, Int.ofNat 72062367969, Int.negSucc 23949415113, Int.negSucc 46714580585,
    Int.ofNat 44486580418, Int.negSucc 4998437821, Int.negSucc 19319316388, Int.ofNat 28174269289, Int.ofNat 4019383023, Int.negSucc 4702568895, Int.ofNat 10390225923, Int.negSucc 6708054578,
    Int.negSucc 8586136995, Int.negSucc 1278881716, Int.negSucc 14964749148, Int.negSucc 7314322524, Int.ofNat 17411370715, Int.ofNat 15396287823, Int.ofNat 1205494391, Int.negSucc 4569502797,
    Int.negSucc 5784905601, Int.negSucc 3330360713, Int.ofNat 445155463, Int.ofNat 1096011328, Int.ofNat 738045748, Int.ofNat 499767059, Int.ofNat 107238300, Int.ofNat 52638002,
    Int.ofNat 4178808, Int.ofNat 1629800, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 2532389034008, Int.negSucc 5282496677165, Int.ofNat 5941648774794, Int.negSucc 6978264722462, Int.ofNat 8330342775035, Int.negSucc 9846515825977, Int.ofNat 11360011217315, Int.negSucc 12602476575319,
    Int.ofNat 13306364305017, Int.negSucc 13149954150327, Int.ofNat 11915157800702, Int.negSucc 9469903667362, Int.ofNat 5957608593870, Int.negSucc 1743038832647, Int.negSucc 2484877190109, Int.ofNat 5941295801403,
    Int.negSucc 7829934165471, Int.ofNat 7726806884771, Int.negSucc 5673334885155, Int.ofNat 2363252694659, Int.ofNat 1132688660562, Int.negSucc 3637840952817, Int.ofNat 4401691761842, Int.negSucc 3367608574150,
    Int.ofNat 1215634324004, Int.ofNat 952801831161, Int.negSucc 2195539145223, Int.ofNat 2093776540506, Int.negSucc 1010916835219, Int.negSucc 316055695617, Int.ofNat 1097294985613, Int.negSucc 1063987337149,
    Int.ofNat 421698566367, Int.ofNat 276456695897, Int.negSucc 593637718430, Int.ofNat 439218062414, Int.negSucc 36383965284, Int.negSucc 252757398845, Int.ofNat 287559962305, Int.negSucc 88263148992,
    Int.negSucc 99741732261, Int.ofNat 162874460168, Int.negSucc 78521674587, Int.negSucc 48347642237, Int.ofNat 84285152051, Int.negSucc 58279918071, Int.negSucc 21733342069, Int.ofNat 48489411580,
    Int.negSucc 32923869571, Int.negSucc 2241599288, Int.ofNat 32847483009, Int.negSucc 14387634224, Int.ofNat 8146772062, Int.ofNat 18860048883, Int.negSucc 19636747421, Int.negSucc 4870870480,
    Int.ofNat 9366521606, Int.negSucc 19144942082, Int.negSucc 15556668701, Int.ofNat 12341462518, Int.ofNat 15628275279, Int.ofNat 8220354442, Int.ofNat 265458521, Int.negSucc 7235952839,
    Int.negSucc 5710101949, Int.negSucc 601630703, Int.ofNat 762054480, Int.ofNat 1010812175, Int.ofNat 779946845, Int.ofNat 195950935, Int.ofNat 104582265, Int.ofNat 9148502,
    Int.ofNat 3837917, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5788163925856, Int.ofNat 11560227555407, Int.negSucc 11465134953128, Int.ofNat 11275222612290, Int.negSucc 10885061314859, Int.ofNat 10233260164762, Int.negSucc 9187725609222, Int.ofNat 7697682629101,
    Int.negSucc 5687301265772, Int.ofNat 3226535100335, Int.negSucc 419690168322, Int.negSucc 2433988946177, Int.ofNat 4999481523857, Int.negSucc 6812091280807, Int.ofNat 7520084848559, Int.negSucc 6868264856456,
    Int.ofNat 4949555720532, Int.negSucc 2139148259792, Int.negSucc 848531961238, Int.ofNat 3224595508960, Int.negSucc 4324742344981, Int.ofNat 3903646811594, Int.negSucc 2254034895535, Int.ofNat 98288321211,
    Int.ofNat 1657245896970, Int.negSucc 2384102150962, Int.ofNat 1918163182399, Int.negSucc 709491383769, Int.negSucc 556714246944, Int.ofNat 1218328054450, Int.negSucc 1092569318272, Int.ofNat 403432757424,
    Int.ofNat 314848556421, Int.negSucc 652155630533, Int.ofNat 503415185671, Int.negSucc 76753580553, Int.negSucc 260181314372, Int.ofNat 341790370095, Int.negSucc 147500527493, Int.negSucc 78776611501,
    Int.ofNat 190917670856, Int.negSucc 128743548593, Int.negSucc 18392080719, Int.ofNat 98959860193, Int.negSucc 94584865601, Int.ofNat 2382382262, Int.ofNat 52907314653, Int.negSucc 60816724250,
    Int.ofNat 14393224260, Int.ofNat 39376630613, Int.negSucc 30770793917, Int.ofNat 14824554356, Int.ofNat 25004038667, Int.negSucc 23579749112, Int.negSucc 2247963805, Int.ofNat 10672635122,
    Int.negSucc 18172949254, Int.negSucc 14619665996, Int.ofNat 3045881388, Int.ofNat 8870471567, Int.ofNat 15230838879, Int.ofNat 7560806139, Int.negSucc 6962051541, Int.negSucc 7538704485,
    Int.negSucc 2361974975, Int.negSucc 218071329, Int.ofNat 1228168144, Int.ofNat 1112955783, Int.ofNat 338265947, Int.ofNat 196765897, Int.ofNat 19137052, Int.ofNat 8635314,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1348818601443, Int.negSucc 2562879436602, Int.ofNat 2191416560806, Int.negSucc 1549603443388, Int.ofNat 676142626652, Int.ofNat 442853598265, Int.negSucc 1731156304263, Int.ofNat 3143007525176,
    Int.negSucc 4526066538390, Int.ofNat 5747820745876, Int.negSucc 6583958434291, Int.ofNat 6865380742572, Int.negSucc 6409774026170, Int.ofNat 5183540651915, Int.negSucc 3256248063885, Int.ofNat 915835034848,
    Int.ofNat 1428970577793, Int.negSucc 3267268815994, Int.ofNat 4173285590898, Int.negSucc 3925244509526, Int.ofNat 2635792493934, Int.negSucc 756191203278, Int.negSucc 1070514863075, Int.ofNat 2207911280654,
    Int.negSucc 2337449225395, Int.ofNat 1520096510360, Int.negSucc 260979699391, Int.negSucc 853041636521, Int.ofNat 1307399602701, Int.negSucc 1043256352254, Int.ofNat 309943994247, Int.ofNat 391055820196,
    Int.negSucc 696390424224, Int.ofNat 530124349704, Int.negSucc 85937114928, Int.negSucc 272234339442, Int.ofNat 374323348680, Int.negSucc 186449525409, Int.negSucc 62513034103, Int.ofNat 207188583273,
    Int.negSucc 160675343579, Int.ofNat 7046787292, Int.ofNat 102737659194, Int.negSucc 118092783998, Int.ofNat 20604626482, Int.ofNat 49803641211, Int.negSucc 73349211015, Int.ofNat 27349312141,
    Int.ofNat 35376001762, Int.negSucc 36344518500, Int.ofNat 20073007022, Int.ofNat 21131144798, Int.negSucc 18127655534, Int.ofNat 4004074607, Int.ofNat 944452745, Int.negSucc 15748799552,
    Int.negSucc 4304424306, Int.negSucc 6702028990, Int.negSucc 2968278206, Int.ofNat 19563817886, Int.ofNat 14937424201, Int.negSucc 4121304755, Int.negSucc 7575525980, Int.negSucc 4724525300,
    Int.negSucc 2030446425, Int.ofNat 1250721689, Int.ofNat 1422081967, Int.ofNat 550554117, Int.ofNat 350150844, Int.ofNat 38275511, Int.ofNat 18579010, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2639678928348, Int.negSucc 5318939403265, Int.ofNat 5457348052208, Int.negSucc 5644182423718, Int.ofNat 5867438367773, Int.negSucc 6044253259808, Int.ofNat 6131259629151, Int.negSucc 6020412786256,
    Int.ofNat 5656597303131, Int.negSucc 4944868822330, Int.ofNat 3877209106265, Int.negSucc 2450187134840, Int.ofNat 786557653804, Int.ofNat 956153470818, Int.negSucc 2506205064673, Int.ofNat 3605577267557,
    Int.negSucc 4001655503122, Int.ofNat 3590940361092, Int.negSucc 2439005141376, Int.ofNat 826198467171, Int.ofNat 804479191794, Int.negSucc 1999818133805, Int.ofNat 2398722422356, Int.negSucc 1963393156247,
    Int.ofNat 897412276794, Int.ofNat 289634631592, Int.negSucc 1149945901536, Int.ofNat 1337223009343, Int.negSucc 909576864422, Int.ofNat 150414622176, Int.ofNat 498924224125, Int.negSucc 734975969479,
    Int.ofNat 529455363204, Int.negSucc 75520315815, Int.negSucc 288688021381, Int.ofNat 396813913444, Int.negSucc 215447658562, Int.negSucc 40287455160, Int.ofNat 210972216094, Int.negSucc 184646253625,
    Int.ofNat 36753661018, Int.ofNat 88585174201, Int.negSucc 130446079120, Int.ofNat 45150926113, Int.ofNat 32411468797, Int.negSucc 73893055782, Int.ofNat 43473772166, Int.ofNat 15066599755,
    Int.negSucc 33554495340, Int.ofNat 33053970283, Int.ofNat 6523317572, Int.negSucc 11914392249, Int.ofNat 16117213040, Int.negSucc 12583025578, Int.negSucc 15334243605, Int.ofNat 8944923626,
    Int.negSucc 13300515236, Int.negSucc 14329812525, Int.ofNat 19267646803, Int.ofNat 18878933555, Int.ofNat 1406880188, Int.negSucc 4656973184, Int.negSucc 7254890572, Int.negSucc 4632985445,
    Int.ofNat 886399276, Int.ofNat 1556085102, Int.ofNat 842186152, Int.ofNat 588221906, Int.ofNat 73240954, Int.ofNat 38250903, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2028445506477, Int.ofNat 4018653371790, Int.negSucc 3866386924662, Int.ofNat 3622872103712, Int.negSucc 3239223987147, Int.ofNat 2731707160712, Int.negSucc 2056252103313, Int.ofNat 1243977017259,
    Int.negSucc 285162734237, Int.negSucc 743931737227, Int.ofNat 1787944355180, Int.negSucc 2710727143364, Int.ofNat 3397111411552, Int.negSucc 3698019569692, Int.ofNat 3523254086447, Int.negSucc 2839607129749,
    Int.ofNat 1719597069538, Int.negSucc 361015763036, Int.negSucc 972013788280, Int.ofNat 1948319047753, Int.negSucc 2351320969289, Int.ofNat 2056064862069, Int.negSucc 1217513946336, Int.ofNat 101940619123,
    Int.ofNat 856180767387, Int.negSucc 1360896274667, Int.ofNat 1245576413463, Int.negSucc 662355944255, Int.negSucc 89815906861, Int.ofNat 638105497561, Int.negSucc 766274868442, Int.ofNat 493660843788,
    Int.negSucc 25695199579, Int.negSucc 328577711630, Int.ofNat 427524783638, Int.negSucc 236509023137, Int.negSucc 28875596204, Int.ofNat 220912485138, Int.negSucc 215903123959, Int.ofNat 69180681924,
    Int.ofNat 74279969617, Int.negSucc 145076119733, Int.ofNat 79238353220, Int.ofNat 9029676721, Int.negSucc 77869010560, Int.ofNat 66029441118, Int.negSucc 10403608962, Int.negSucc 31195407792,
    Int.ofNat 53024740692, Int.negSucc 10883032895, Int.negSucc 11664387714, Int.ofNat 29924177138, Int.negSucc 20572832141, Int.negSucc 16480816208, Int.ofNat 16311497805, Int.negSucc 15839246628,
    Int.negSucc 18808056055, Int.ofNat 14351041306, Int.ofNat 16366642686, Int.ofNat 8672314904, Int.ofNat 1613021395, Int.negSucc 9194527126, Int.negSucc 7589827583, Int.negSucc 73513231,
    Int.ofNat 1283518234, Int.ofNat 1204900096, Int.ofNat 930054794, Int.ofNat 134157336, Int.ofNat 75408923, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 574038216365, Int.ofNat 1199845702528, Int.negSucc 1335933269456, Int.ofNat 1566041834948, Int.negSucc 1861072847942, Int.ofNat 2214869695479, Int.negSucc 2582884439631, Int.ofNat 2934587374677,
    Int.negSucc 3207322643832, Int.ofNat 3347524062436, Int.negSucc 3289918948454, Int.ofNat 2985650905835, Int.negSucc 2413181049062, Int.ofNat 1584894195724, Int.negSucc 582730831647, Int.negSucc 477688870035,
    Int.ofNat 1408357114419, Int.negSucc 2048223835391, Int.ofNat 2230969993685, Int.negSucc 1929254477980, Int.ofNat 1186694189841, Int.negSucc 233258499705, Int.negSucc 684467028567, Int.ofNat 1259193133922,
    Int.negSucc 1359635227807, Int.ofNat 962525850281, Int.negSucc 292502127134, Int.negSucc 380757815889, Int.ofNat 764981080268, Int.negSucc 742669454117, Int.ofNat 393552009950, Int.ofNat 79822441659,
    Int.negSucc 391281559124, Int.ofNat 448401875918, Int.negSucc 229623294387, Int.negSucc 50244023384, Int.ofNat 245060988367, Int.negSucc 242831703237, Int.ofNat 87460309457, Int.ofNat 76780714129,
    Int.negSucc 164142480059, Int.ofNat 106529277045, Int.negSucc 6347962816, Int.negSucc 88385856250, Int.ofNat 86828194437, Int.negSucc 26289118497, Int.negSucc 31921636874, Int.ofNat 67821699307,
    Int.negSucc 22804724497, Int.negSucc 13445313526, Int.ofNat 37879561211, Int.negSucc 20774483372, Int.negSucc 14893731257, Int.ofNat 13474896974, Int.negSucc 16707060009, Int.negSucc 13333297085,
    Int.ofNat 7019181234, Int.ofNat 6876439332, Int.ofNat 15777286080, Int.ofNat 10225520390, Int.negSucc 9623616744, Int.negSucc 9993678979, Int.negSucc 1784248690, Int.ofNat 321044551,
    Int.ofNat 1599461049, Int.ofNat 1377577564, Int.ofNat 235352252, Int.ofNat 142439078, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1488474785546, Int.negSucc 2971048439323, Int.ofNat 2958448721625, Int.negSucc 2922219211435, Int.ofNat 2855458652367, Int.negSucc 2732380704578, Int.ofNat 2537678096912, Int.negSucc 2245383692527,
    Int.ofNat 1843105678705, Int.negSucc 1322981449328, Int.ofNat 696170493327, Int.ofNat 2242738681, Int.negSucc 718482377719, Int.ofNat 1363401388713, Int.negSucc 1852628796641, Int.ofNat 2079215431763,
    Int.negSucc 1998517476039, Int.ofNat 1575378397474, Int.negSucc 900458147826, Int.ofNat 74391367567, Int.ofNat 677411566436, Int.negSucc 1206727176608, Int.ofNat 1334712485256, Int.negSucc 1080518566299,
    Int.ofNat 510201269447, Int.ofNat 133408724173, Int.negSucc 634785351329, Int.ofNat 812870461345, Int.negSucc 629962844018, Int.ofNat 228073424633, Int.ofNat 212401650980, Int.negSucc 447053283951,
    Int.ofNat 433406380943, Int.negSucc 185660101163, Int.negSucc 94073475009, Int.ofNat 269520040839, Int.negSucc 247955883267, Int.ofNat 84678644837, Int.ofNat 87468223399, Int.negSucc 176976996764,
    Int.ofNat 115962544016, Int.negSucc 12538879130, Int.negSucc 92790053304, Int.ofNat 97030092651, Int.negSucc 33316013733, Int.negSucc 29379041364, Int.ofNat 68760090614, Int.negSucc 29345509294,
    Int.negSucc 7250308614, Int.ofNat 36471013418, Int.negSucc 20025753413, Int.negSucc 6650646812, Int.ofNat 4232375349, Int.negSucc 19481284883, Int.negSucc 764879104, Int.ofNat 482842848,
    Int.negSucc 6545072855, Int.ofNat 20582025239, Int.ofNat 18624411273, Int.negSucc 7786323668, Int.negSucc 10584299124, Int.negSucc 4254603762, Int.negSucc 1589582683, Int.ofNat 1943061116,
    Int.ofNat 1896905227, Int.ofNat 395602177, Int.ofNat 257930222, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 366909025911, Int.ofNat 705168262266, Int.negSucc 617068588363, Int.ofNat 470587307902, Int.negSucc 265379300821, Int.ofNat 3225768060, Int.ofNat 306972013659, Int.negSucc 657209010011,
    Int.ofNat 1019334973735, Int.negSucc 1373863913915, Int.ofNat 1667485882868, Int.negSucc 1873582393732, Int.ofNat 1923908222484, Int.negSucc 1810026955835, Int.ofNat 1483420430839, Int.negSucc 997210927421,
    Int.ofNat 364665216864, Int.ofNat 276463030798, Int.negSucc 854785496741, Int.ofNat 1204830566303, Int.negSucc 1287426746135, Int.ofNat 1042530299510, Int.negSucc 570766432310, Int.negSucc 13216923664,
    Int.ofNat 513975191689, Int.negSucc 781286612001, Int.ofNat 747121013333, Int.negSucc 439040767727, Int.ofNat 25274324284, Int.ofNat 339113266171, Int.negSucc 475798955701, Int.ofNat 387155149459,
    Int.negSucc 117158334582, Int.negSucc 141546548235, Int.ofNat 286115351413, Int.negSucc 239495365729, Int.ofNat 71308749907, Int.ofNat 93616075421, Int.negSucc 181661643092, Int.ofNat 119183984650,
    Int.negSucc 18724183140, Int.negSucc 86026223918, Int.ofNat 100352946110, Int.negSucc 44436755797, Int.negSucc 18962840287, Int.ofNat 62585456037, Int.negSucc 37404962720, Int.ofNat 9882508802,
    Int.ofNat 29995989889, Int.negSucc 26383197832, Int.ofNat 7329029641, Int.negSucc 2901061521, Int.negSucc 25610807830, Int.ofNat 11566445671, Int.negSucc 3084275777, Int.negSucc 18224166044,
    Int.ofNat 21745816324, Int.ofNat 23398116021, Int.negSucc 3477011632, Int.negSucc 8122149634, Int.negSucc 7262197906, Int.negSucc 4556369702, Int.ofNat 2103231850, Int.ofNat 2396320666,
    Int.ofNat 637391086, Int.ofNat 447984071, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 751879569925, Int.ofNat 1509076108991, Int.negSucc 1548694330795, Int.ofNat 1592214961985, Int.negSucc 1657844104754, Int.ofNat 1706497628323, Int.negSucc 1751928635875, Int.ofNat 1745746824925,
    Int.negSucc 1700716083592, Int.ofNat 1563899249951, Int.negSucc 1356778761627, Int.ofNat 1035543070601, Int.negSucc 646814352007, Int.ofNat 175020296743, Int.ofNat 295345707256, Int.negSucc 744468490631,
    Int.ofNat 1064236175268, Int.negSucc 1228710433442, Int.ofNat 1162974082251, Int.negSucc 897823705561, Int.ofNat 456862662099, Int.ofNat 40652907477, Int.negSucc 486268581249, Int.ofNat 752011055420,
    Int.negSucc 772054057799, Int.ofNat 555674302336, Int.negSucc 180950105398, Int.negSucc 191640467981, Int.ofNat 448625019023, Int.negSucc 470103946844, Int.ofNat 313152187094, Int.negSucc 27844060997,
    Int.negSucc 199358098117, Int.ofNat 301688103886, Int.negSucc 229702928035, Int.ofNat 50602435590, Int.ofNat 105944299468, Int.negSucc 189826533101, Int.ofNat 128733797788, Int.negSucc 25231850338,
    Int.negSucc 82560702659, Int.ofNat 107802940592, Int.negSucc 63356898404, Int.negSucc 6735100631, Int.ofNat 63469350874, Int.negSucc 50717372264, Int.ofNat 28441738136, Int.ofNat 26118220207,
    Int.negSucc 39538875605, Int.ofNat 21258492266, Int.negSucc 2599541364, Int.negSucc 32760200715, Int.ofNat 16948811137, Int.negSucc 4060326650, Int.negSucc 22775658570, Int.ofNat 19543466631,
    Int.ofNat 21738310466, Int.ofNat 2698204594, Int.negSucc 1956455422, Int.negSucc 10322208485, Int.negSucc 8390637398, Int.ofNat 1905163987, Int.ofNat 2707149924, Int.ofNat 984712337,
    Int.ofNat 746640119, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 592880341606, Int.negSucc 1180819503291, Int.ofNat 1137382817535, Int.negSucc 1080829467432, Int.ofNat 979386157762, Int.negSucc 857275729976, Int.ofNat 682027995439, Int.negSucc 481267080823,
    Int.ofNat 227077120746, Int.ofNat 42718136539, Int.negSucc 344755420815, Int.ofNat 625170883422, Int.negSucc 886620393902, Int.ofNat 1062202316695, Int.negSucc 1151127730390, Int.ofNat 1093927065472,
    Int.negSucc 913982762125, Int.ofNat 592853454021, Int.negSucc 204644271688, Int.negSucc 211950976525, Int.ofNat 548628708023, Int.negSucc 749387358480, Int.ofNat 752364160789, Int.negSucc 563008407407,
    Int.ofNat 244711559217, Int.ofNat 120239940671, Int.negSucc 384966674929, Int.ofNat 505559269654, Int.negSucc 404997443944, Int.ofNat 189181301492, Int.ofNat 88725404340, Int.negSucc 270266269984,
    Int.ofNat 309985964723, Int.negSucc 202220145975, Int.ofNat 9492820178, Int.ofNat 139390395817, Int.negSucc 204795681512, Int.ofNat 133567050579, Int.negSucc 19770308430, Int.negSucc 95931701268,
    Int.ofNat 121210026100, Int.negSucc 76800070811, Int.negSucc 3262587400, Int.ofNat 74813933702, Int.negSucc 64303411420, Int.ofNat 36436391945, Int.ofNat 27860070114, Int.negSucc 50389071003,
    Int.ofNat 29423188177, Int.ofNat 2159286879, Int.negSucc 36546087054, Int.ofNat 14380426276, Int.negSucc 5126087655, Int.negSucc 18433664258, Int.ofNat 15884138490, Int.ofNat 13053687088,
    Int.ofNat 9372986127, Int.ofNat 7423114494, Int.negSucc 12751438576, Int.negSucc 12495392601, Int.ofNat 1157838847, Int.ofNat 2577233219, Int.ofNat 1459139828, Int.ofNat 1194624190,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 183979053985, Int.negSucc 389278930730, Int.ofNat 417852649723, Int.negSucc 487268560979, Int.ofNat 558960676743, Int.negSucc 664668779904, Int.ofNat 760195704332, Int.negSucc 874573275406,
    Int.ofNat 955957232554, Int.negSucc 1030839599279, Int.ofNat 1041174979501, Int.negSucc 1015002651505, Int.ofNat 896625265794, Int.negSucc 725290962035, Int.ofNat 463635064273, Int.negSucc 172485355550,
    Int.negSucc 152773811400, Int.ofNat 433898847490, Int.negSucc 648122903669, Int.ofNat 734700982634, Int.negSucc 677779798739, Int.ofNat 488512019064, Int.negSucc 192540823674, Int.negSucc 109808019594,
    Int.ofNat 373846960048, Int.negSucc 481589517957, Int.ofNat 452604343435, Int.negSucc 258013188553, Int.ofNat 16469989450, Int.ofNat 212687299997, Int.negSucc 319660921413, Int.ofNat 284578726602,
    Int.negSucc 135574533710, Int.negSucc 55946190425, Int.ofNat 180899064722, Int.negSucc 211422617338, Int.ofNat 114790112027, Int.ofNat 4272656712, Int.negSucc 117887930290, Int.ofNat 130414310779,
    Int.negSucc 72697778763, Int.negSucc 10664710100, Int.ofNat 85515887055, Int.negSucc 70578601458, Int.ofNat 33192527747, Int.ofNat 31093676888, Int.negSucc 50955497685, Int.ofNat 31377183476,
    Int.ofNat 3065210302, Int.negSucc 34428390903, Int.ofNat 9406751899, Int.negSucc 9217654741, Int.negSucc 8514691997, Int.ofNat 13358182894, Int.negSucc 206726642, Int.ofNat 14857911556,
    Int.ofNat 18156689442, Int.negSucc 13841209795, Int.negSucc 15860880343, Int.negSucc 300549335, Int.ofNat 1687956031, Int.ofNat 2074320847, Int.ofNat 1835642049, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 470692542390, Int.ofNat 927886204660, Int.negSucc 936140496146, Int.ofNat 914580312519, Int.negSucc 908933602619, Int.ofNat 865646616922, Int.negSucc 827687568176, Int.ofNat 741868837494,
    Int.negSucc 649601599403, Int.ofNat 503130480904, Int.negSucc 344799298980, Int.ofNat 140240549810, Int.ofNat 64844986472, Int.negSucc 283553511058, Int.ofNat 469127986158, Int.negSucc 612708264499,
    Int.ofNat 680000741588, Int.negSucc 653665906327, Int.ofNat 536581302528, Int.negSucc 325756048908, Int.ofNat 79092133276, Int.ofNat 184405626999, Int.negSucc 371936488577, Int.ofNat 474835477923,
    Int.negSucc 428550729734, Int.ofNat 285481285754, Int.negSucc 55961303621, Int.negSucc 152327564660, Int.ofNat 298050524243, Int.negSucc 311013918997, Int.ofNat 211986129012, Int.negSucc 41845925759,
    Int.negSucc 126320301927, Int.ofNat 203554722603, Int.negSucc 195846369213, Int.ofNat 75294733503, Int.ofNat 37524144111, Int.negSucc 130914325623, Int.ofNat 128013026254, Int.negSucc 57157608619,
    Int.negSucc 21181214786, Int.ofNat 86162289398, Int.negSucc 69081495426, Int.ofNat 29551913340, Int.ofNat 30446282129, Int.negSucc 43859675701, Int.ofNat 32021920399, Int.negSucc 4894520101,
    Int.negSucc 28341426541, Int.ofNat 9558726770, Int.negSucc 17094235701, Int.ofNat 370780074, Int.ofNat 13764288497, Int.negSucc 13254974631, Int.ofNat 17833398902, Int.ofNat 27360711202,
    Int.negSucc 13104055739, Int.negSucc 17225760396, Int.negSucc 2545149587, Int.negSucc 297203260, Int.ofNat 2829652931, Int.ofNat 2709757311, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 111386192735, Int.negSucc 221546526927, Int.ofNat 189858916218, Int.negSucc 155167533250, Int.ofNat 90657541580, Int.negSucc 22498797480, Int.negSucc 72139833789, Int.ofNat 168291561008,
    Int.negSucc 281289918385, Int.ofNat 387106816733, Int.negSucc 490565353271, Int.ofNat 569728618284, Int.negSucc 618903398744, Int.ofNat 623222844475, Int.negSucc 572176315528, Int.ofNat 467859130173,
    Int.negSucc 305531309852, Int.ofNat 114549495976, Int.ofNat 97369370303, Int.negSucc 274939005243, Int.ofNat 409425087685, Int.negSucc 442921984698, Int.ofNat 397568546402, Int.negSucc 246309621368,
    Int.ofNat 64833170321, Int.ofNat 138088635671, Int.negSucc 264745639899, Int.ofNat 314503716601, Int.negSucc 246702248746, Int.ofNat 107082495120, Int.ofNat 50109693690, Int.negSucc 180549393931,
    Int.ofNat 201860074497, Int.negSucc 161228011270, Int.ofNat 32768459295, Int.ofNat 68611202857, Int.negSucc 133910057083, Int.ofNat 118530008028, Int.negSucc 44168544846, Int.negSucc 29173894514,
    Int.ofNat 82739353541, Int.negSucc 66818583715, Int.ofNat 33541316696, Int.ofNat 26636081248, Int.negSucc 40228677294, Int.ofNat 36262167671, Int.negSucc 17593638917, Int.negSucc 23503287381,
    Int.ofNat 17869706539, Int.negSucc 26422124622, Int.ofNat 2542311107, Int.ofNat 17007596656, Int.negSucc 21134373227, Int.ofNat 17984539254, Int.ofNat 32076958349, Int.negSucc 10509984280,
    Int.negSucc 15410353079, Int.negSucc 5510378599, Int.negSucc 3652969455, Int.ofNat 3704542715, Int.ofNat 3844074325, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 246528029339, Int.negSucc 500679592890, Int.ofNat 505956860146, Int.negSucc 524644825398, Int.ofNat 538089006186, Int.negSucc 559233054516, Int.ofNat 569131202611, Int.negSucc 577016444402,
    Int.ofNat 565104992901, Int.negSucc 538782374232, Int.ofNat 484601430174, Int.negSucc 405413634271, Int.ofNat 297697786186, Int.negSucc 164174645911, Int.ofNat 18091738238, Int.ofNat 137325982008,
    Int.negSucc 268438915941, Int.ofNat 377854866743, Int.negSucc 417509223845, Int.ofNat 411671421790, Int.negSucc 314734937516, Int.ofNat 188375512875, Int.negSucc 5427218262, Int.negSucc 143049444311,
    Int.ofNat 269839955649, Int.negSucc 301488490401, Int.ofNat 259492792190, Int.negSucc 144087085658, Int.negSucc 10162303586, Int.ofNat 130516155186, Int.negSucc 212397129135, Int.ofNat 185214357253,
    Int.negSucc 114495864794, Int.negSucc 10230653827, Int.ofNat 98044386024, Int.negSucc 138995420331, Int.ofNat 108045584038, Int.negSucc 33309485031, Int.negSucc 39098293408, Int.ofNat 88192065999,
    Int.negSucc 68482729522, Int.ofNat 39249737528, Int.ofNat 26412697050, Int.negSucc 47650747789, Int.ofNat 43637649655, Int.negSucc 24922532388, Int.negSucc 24229263199, Int.ofNat 29998503394,
    Int.negSucc 33235741678, Int.negSucc 2883269696, Int.ofNat 21139079017, Int.negSucc 21332761100, Int.ofNat 16223983560, Int.ofNat 30522679535, Int.negSucc 6605744499, Int.negSucc 9749613129,
    Int.negSucc 8959326637, Int.negSucc 8494199988, Int.ofNat 4655057780, Int.ofNat 5241919534, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 195629912506, Int.ofNat 385176960296, Int.negSucc 376290423677, Int.ofNat 354864140804, Int.negSucc 327940792559, Int.ofNat 287911652880, Int.negSucc 237967024536, Int.ofNat 175939802289,
    Int.negSucc 100018607686, Int.ofNat 17685495699, Int.ofNat 78803868063, Int.negSucc 167899341156, Int.ofNat 264680900770, Int.negSucc 330972453541, Int.ofNat 392316301631, Int.negSucc 396486772879,
    Int.ofNat 384909249383, Int.negSucc 301236272206, Int.ofNat 207435228884, Int.negSucc 57313159177, Int.negSucc 71491837854, Int.ofNat 206361644211, Int.negSucc 277632378794, Int.ofNat 300039162973,
    Int.negSucc 248518809539, Int.ofNat 139144077485, Int.negSucc 9956924242, Int.negSucc 124413376703, Int.ofNat 194104741770, Int.negSucc 215133387701, Int.ofNat 146091154032, Int.negSucc 51844369380,
    Int.negSucc 64953458113, Int.ofNat 128494094976, Int.negSucc 144654444521, Int.ofNat 91269325388, Int.negSucc 9763117949, Int.negSucc 57716274088, Int.ofNat 102884973186, Int.negSucc 69258041714,
    Int.ofNat 33289149643, Int.ofNat 34964066644, Int.negSucc 61449821761, Int.ofNat 48495441872, Int.negSucc 20251416986, Int.negSucc 30421005443, Int.ofNat 37710872479, Int.negSucc 34765973758,
    Int.negSucc 11362469231, Int.ofNat 23615050383, Int.negSucc 15314975402, Int.ofNat 14315219843, Int.ofNat 23085908652, Int.negSucc 2436138175, Int.negSucc 480008890, Int.negSucc 12494553945,
    Int.negSucc 14684867025, Int.ofNat 5614713256, Int.ofNat 6872738945, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 76162480498, Int.ofNat 163794047302, Int.negSucc 167480173168, Int.ofNat 194072529989, Int.negSucc 210474913080, Int.ofNat 249281243080, Int.negSucc 272565962101, Int.ofNat 316252794982,
    Int.negSucc 335622983083, Int.ofNat 370916680164, Int.negSucc 370194068551, Int.ofNat 378801616242, Int.negSucc 340046579520, Int.ofNat 305112785238, Int.negSucc 218768406089, Int.ofNat 137973202427,
    Int.negSucc 17626696431, Int.negSucc 82851865734, Int.ofNat 191997958376, Int.negSucc 257928294711, Int.ofNat 294566776374, Int.negSucc 274196962559, Int.ofNat 207053037188, Int.negSucc 103307210951,
    Int.negSucc 22365858071, Int.ofNat 127741404456, Int.negSucc 205355098010, Int.ofNat 210610529440, Int.negSucc 171729934093, Int.ofNat 68077867392, Int.ofNat 27664902254, Int.negSucc 124504897614,
    Int.ofNat 148452897106, Int.negSucc 130079285079, Int.ofNat 57372763464, Int.ofNat 32059173180, Int.negSucc 81438633488, Int.ofNat 111048409942, Int.negSucc 59741149153, Int.ofNat 11252651775,
    Int.ofNat 49591890376, Int.negSucc 69297129582, Int.ofNat 45507485073, Int.negSucc 6853760994, Int.negSucc 37908509428, Int.ofNat 35940272711, Int.negSucc 31440034083, Int.negSucc 16243748814,
    Int.ofNat 23019561565, Int.negSucc 7885254488, Int.ofNat 14018972384, Int.ofNat 12508191212, Int.ofNat 740731701, Int.ofNat 11092297358, Int.negSucc 15617785009, Int.negSucc 21786606126,
    Int.ofNat 6500432606, Int.ofNat 8665627365, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 172323711648, Int.negSucc 333123804062, Int.ofNat 341791755564, Int.negSucc 326524586399, Int.ofNat 329912194644, Int.negSucc 306912803101, Int.ofNat 299713675964, Int.negSucc 262909186948,
    Int.ofNat 238512204817, Int.negSucc 182280302440, Int.ofNat 136315294113, Int.negSucc 60155869364, Int.negSucc 3854228985, Int.ofNat 89351297106, Int.negSucc 154455292973, Int.ofNat 224298320864,
    Int.negSucc 260486141472, Int.ofNat 281567666643, Int.negSucc 259134648033, Int.ofNat 210791044728, Int.negSucc 126570046956, Int.ofNat 27172985204, Int.ofNat 74350839457, Int.negSucc 161528998905,
    Int.ofNat 204105949705, Int.negSucc 212013764522, Int.ofNat 151722987525, Int.negSucc 79230145925, Int.negSucc 34469351764, Int.ofNat 102833889626, Int.negSucc 157169773888, Int.ofNat 138546376013,
    Int.negSucc 82662835710, Int.ofNat 7179368555, Int.ofNat 75650453481, Int.negSucc 96723478351, Int.ofNat 98808082580, Int.negSucc 36921646111, Int.negSucc 16197853572, Int.ofNat 61942240152,
    Int.negSucc 64195335983, Int.ofNat 34747393076, Int.ofNat 5317142061, Int.negSucc 42302464021, Int.ofNat 27269139568, Int.negSucc 26421814041, Int.negSucc 13781761145, Int.ofNat 20109474494,
    Int.negSucc 4527068015, Int.ofNat 16170278881, Int.ofNat 3012991617, Int.ofNat 1860232820, Int.ofNat 22765814052, Int.negSucc 17829814329, Int.negSucc 29075673510, Int.ofNat 7223454133,
    Int.ofNat 10509377869, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19469069468, Int.ofNat 45027332748, Int.negSucc 27476417871, Int.ofNat 22175750181, Int.ofNat 6816645646, Int.negSucc 23077434981, Int.ofNat 62564767238, Int.negSucc 87683223128,
    Int.ofNat 134015461815, Int.negSucc 162219583474, Int.ofNat 206974933432, Int.negSucc 227262049767, Int.ofNat 256502294474, Int.negSucc 253722977533, Int.ofNat 251144856720, Int.negSucc 212344753463,
    Int.ofNat 168283994907, Int.negSucc 94540669309, Int.ofNat 18480601584, Int.ofNat 64169137210, Int.negSucc 137637196406, Int.ofNat 182110336051, Int.negSucc 207906028674, Int.ofNat 175857960503,
    Int.negSucc 135220500918, Int.ofNat 39528439100, Int.ofNat 29825646394, Int.negSucc 115190000781, Int.ofNat 141295419723, Int.negSucc 140929348281, Int.ofNat 93962651597, Int.negSucc 17892812881,
    Int.negSucc 43006637447, Int.ofNat 99346502638, Int.negSucc 93310676258, Int.ofNat 70034821665, Int.negSucc 7682204273, Int.negSucc 35076125930, Int.ofNat 66018665796, Int.negSucc 51295240851,
    Int.ofNat 21130439773, Int.ofNat 9412928867, Int.negSucc 42760622625, Int.ofNat 19723496777, Int.negSucc 23004579630, Int.negSucc 6146569114, Int.ofNat 17434515804, Int.negSucc 8169806361,
    Int.ofNat 20173121890, Int.negSucc 1349956054, Int.ofNat 429130268, Int.ofNat 31964927804, Int.negSucc 18745778075, Int.negSucc 35640906850, Int.ofNat 7703446172, Int.ofNat 12260940847,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 105493996209, Int.ofNat 224512580243, Int.negSucc 214419948833, Int.ofNat 230810130942, Int.negSucc 222605724870, Int.ofNat 239061015300, Int.negSucc 229103628061, Int.ofNat 240464771867,
    Int.negSucc 223283795764, Int.ofNat 222491380945, Int.negSucc 192081203877, Int.ofNat 172126020873, Int.negSucc 125087233329, Int.ofNat 83100760248, Int.negSucc 23552747202, Int.negSucc 33816587917,
    Int.ofNat 89969633397, Int.negSucc 143605263576, Int.ofNat 170437658533, Int.negSucc 194219737134, Int.ofNat 168984483048, Int.negSucc 146760977786, Int.ofNat 71963903929, Int.negSucc 17530406470,
    Int.negSucc 65925243035, Int.ofNat 107811526558, Int.negSucc 140961292266, Int.ofNat 128883299846, Int.negSucc 87850337868, Int.ofNat 31373579572, Int.ofNat 37542931108, Int.negSucc 76021784779,
    Int.ofNat 99037837141, Int.negSucc 72988156998, Int.ofNat 39598073989, Int.ofNat 18724649362, Int.negSucc 42861159536, Int.ofNat 62710038525, Int.negSucc 41019591988, Int.ofNat 9098005231,
    Int.ofNat 8197381455, Int.negSucc 42193559320, Int.ofNat 19637276232, Int.negSucc 21913534990, Int.negSucc 69170808, Int.ofNat 17721970856, Int.negSucc 17312643667, Int.ofNat 24203635900,
    Int.ofNat 1566253358, Int.negSucc 3279647681, Int.ofNat 36466274293, Int.negSucc 18191852060, Int.negSucc 40550059800, Int.ofNat 7882848313, Int.ofNat 13762280542, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73507466563, Int.negSucc 137476217615, Int.ofNat 140884847721, Int.negSucc 125628143522, Int.ofNat 121495118785, Int.negSucc 100147898641, Int.ofNat 86467696902, Int.negSucc 58707926682,
    Int.ofNat 34012933192, Int.negSucc 1059397544, Int.negSucc 33695743154, Int.ofNat 67183862541, Int.negSucc 106465769898, Int.ofNat 131073850112, Int.negSucc 163802689131, Int.ofNat 166591491554,
    Int.negSucc 178710931161, Int.ofNat 149062049290, Int.negSucc 131273229346, Int.ofNat 70876432060, Int.negSucc 29113012852, Int.negSucc 40191581146, Int.ofNat 80419320980, Int.negSucc 122203291188,
    Int.ofNat 128503256702, Int.negSucc 116481789573, Int.ofNat 78208977083, Int.negSucc 24814268992, Int.negSucc 27055180385, Int.ofNat 72706266867, Int.negSucc 86463716158, Int.ofNat 85762907057,
    Int.negSucc 44013492742, Int.ofNat 14483065049, Int.ofNat 38929716106, Int.negSucc 48134856177, Int.ofNat 56151742363, Int.negSucc 36557494126, Int.negSucc 1599890899, Int.ofNat 10662604237,
    Int.negSucc 43809218805, Int.ofNat 25784701716, Int.negSucc 20671506784, Int.negSucc 1984937729, Int.ofNat 22052995187, Int.negSucc 26697921453, Int.ofNat 26040388095, Int.ofNat 11018518199,
    Int.negSucc 8301337983, Int.ofNat 35083429077, Int.negSucc 16252312369, Int.negSucc 43046293967, Int.ofNat 7737973769, Int.ofNat 14863262986, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37058478129, Int.negSucc 79914174843, Int.ofNat 79558704094, Int.negSucc 91175618838, Int.ofNat 95032318852, Int.negSucc 111833159903, Int.ofNat 117603877868, Int.negSucc 137435657491,
    Int.ofNat 141347152860, Int.negSucc 159993712487, Int.ofNat 156664160799, Int.negSucc 167895967239, Int.ofNat 151217629638, Int.negSucc 148336835081, Int.ofNat 114106748277, Int.negSucc 93594962016,
    Int.ofNat 43766052904, Int.negSucc 10167174759, Int.negSucc 43461916111, Int.ofNat 74921686907, Int.negSucc 112042574437, Int.ofNat 120382510005, Int.negSucc 122375578802, Int.ofNat 95478517233,
    Int.negSucc 61345967222, Int.ofNat 12138997129, Int.ofNat 33702606323, Int.negSucc 67836855010, Int.ofNat 90967818359, Int.negSucc 76916300415, Int.ofNat 65188380084, Int.negSucc 11269052678,
    Int.negSucc 11139808286, Int.ofNat 54314628034, Int.negSucc 56236565203, Int.ofNat 47038410708, Int.negSucc 30103247960, Int.negSucc 14534218138, Int.ofNat 22084635325, Int.negSucc 47302233508,
    Int.ofNat 29963600180, Int.negSucc 15547871944, Int.negSucc 13173269583, Int.ofNat 29005555270, Int.negSucc 30193458517, Int.ofNat 24104751221, Int.ofNat 23621841630, Int.negSucc 13297535507,
    Int.ofNat 28055181359, Int.negSucc 13250780615, Int.negSucc 42721155327, Int.ofNat 7283967920, Int.ofNat 15446136044, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78128415947, Int.ofNat 148858902381, Int.negSucc 155320218726, Int.ofNat 146562651413, Int.negSucc 151352283036, Int.ofNat 139730583284, Int.negSucc 141062104739, Int.ofNat 124286129687,
    Int.negSucc 119761822665, Int.ofNat 95466540715, Int.negSucc 83106757585, Int.ofNat 50190624407, Int.negSucc 30176184289, Int.negSucc 9313375619, Int.ofNat 32623625712, Int.negSucc 71861398096,
    Int.ofNat 89067687543, Int.negSucc 116799408181, Int.ofNat 115983501234, Int.negSucc 120726258642, Int.ofNat 94715192829, Int.negSucc 72622332734, Int.ofNat 28372571031, Int.ofNat 9951532926,
    Int.negSucc 48197664308, Int.ofNat 80105156535, Int.negSucc 83198926676, Int.ofNat 89381751214, Int.negSucc 48915615664, Int.ofNat 31453491090, Int.ofNat 23628706184, Int.negSucc 41018302878,
    Int.ofNat 63412370728, Int.negSucc 59576316170, Int.ofNat 31336838250, Int.negSucc 12272413903, Int.negSucc 31175092166, Int.ofNat 37399631483, Int.negSucc 48275168119, Int.ofNat 23655631233,
    Int.negSucc 4598286611, Int.negSucc 28406558743, Int.ofNat 35302126417, Int.negSucc 24202746942, Int.ofNat 18191105604, Int.ofNat 34732199364, Int.negSucc 16991906202, Int.ofNat 16985236452,
    Int.negSucc 9671025292, Int.negSucc 39612673982, Int.ofNat 6572227653, Int.ofNat 15446136044, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15677237337, Int.negSucc 38143044178, Int.ofNat 26598172565, Int.negSucc 28892120455, Int.ofNat 12263152340, Int.negSucc 10347814258, Int.negSucc 11487632366, Int.ofNat 16873465645,
    Int.negSucc 43217917442, Int.ofNat 50207118054, Int.negSucc 78716272057, Int.ofNat 83686168057, Int.negSucc 109713644425, Int.ofNat 107322297624, Int.negSucc 124159401383, Int.ofNat 108898185961,
    Int.negSucc 109752277957, Int.ofNat 79507666205, Int.negSucc 61414090016, Int.ofNat 21992681374, Int.ofNat 9934918732, Int.negSucc 42876490774, Int.ofNat 74620494526, Int.negSucc 81123372869,
    Int.ofNat 96104126686, Int.negSucc 66151585661, Int.ofNat 57501573680, Int.negSucc 5298630459, Int.negSucc 15428095016, Int.ofNat 54082752184, Int.negSucc 63752950248, Int.ofNat 59240553336,
    Int.negSucc 45358328052, Int.ofNat 6191786328, Int.ofNat 15571713793, Int.negSucc 47191033369, Int.ofNat 44503763782, Int.negSucc 41513561420, Int.ofNat 5250838930, Int.ofNat 10483683316,
    Int.negSucc 39044477490, Int.ofNat 37537094504, Int.negSucc 9641411706, Int.ofNat 9548370075, Int.ofNat 40317205930, Int.negSucc 18554310264, Int.ofNat 4352992004, Int.negSucc 6042383647,
    Int.negSucc 34198103497, Int.ofNat 5680883426, Int.ofNat 14863262986, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79701079157, Int.negSucc 170158701281, Int.ofNat 160106270345, Int.negSucc 171651961140, Int.ofNat 161005447169, Int.negSucc 172157735160, Int.ofNat 158501012534, Int.negSucc 166817605457,
    Int.ofNat 146933541554, Int.negSucc 149000907118, Int.ofNat 119745949274, Int.negSucc 112093018254, Int.ofNat 72148984496, Int.negSucc 53037064304, Int.ofNat 5448148435, Int.ofNat 22739467345,
    Int.negSucc 68328252577, Int.ofNat 97400256982, Int.negSucc 125197535700, Int.ofNat 142482818116, Int.negSucc 136485614249, Int.ofNat 131065719282, Int.negSucc 86655557216, Int.ofNat 58968908715,
    Int.ofNat 6158054474, Int.negSucc 38577933708, Int.ofNat 86798875407, Int.negSucc 97134219205, Int.ofNat 95207044538, Int.negSucc 69831258109, Int.ofNat 22337387838, Int.ofNat 19415134922,
    Int.negSucc 64193540917, Int.ofNat 79593458529, Int.negSucc 75896069702, Int.ofNat 41645534515, Int.negSucc 4839395681, Int.negSucc 47333738603, Int.ofNat 56133218710, Int.negSucc 64731892224,
    Int.ofNat 33797957871, Int.ofNat 13447251173, Int.negSucc 18700947549, Int.ofNat 53463740396, Int.negSucc 15671711935, Int.negSucc 11063326737, Int.ofNat 11693394651, Int.negSucc 37792579347,
    Int.ofNat 4700766781, Int.ofNat 13762280542, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r2_e0_M : List (List Int) := c2_HH_7_r2_e0_p0 ++ c2_HH_7_r2_e0_p1 ++ c2_HH_7_r2_e0_p2 ++ c2_HH_7_r2_e0_p3 ++ c2_HH_7_r2_e0_p4 ++ c2_HH_7_r2_e0_p5 ++ c2_HH_7_r2_e0_p6
private def c2_HH_7_r2_e0 : List (List Int) × Nat := (c2_HH_7_r2_e0_M, 632944886342133452)
private def c2_HH_7_r2 : List (List (List Int) × Nat) := [c2_HH_7_r2_e0]

private def c2_HH_7_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 529757372074117957, Int.ofNat 996584085935216245, Int.negSucc 825025373425746697, Int.ofNat 590013555312077945, Int.negSucc 348086438892305523, Int.ofNat 147924987419779679, Int.negSucc 16519750563299744, Int.negSucc 44505561986759682,
    Int.ofNat 52752244997340875, Int.negSucc 33604685248657006, Int.ofNat 9327430815834407, Int.ofNat 7117923181613463, Int.negSucc 12544889684811708, Int.ofNat 10096141618802460, Int.negSucc 4791600528674736, Int.ofNat 370047365285259,
    Int.ofNat 1761768989643861, Int.negSucc 1974745306107859, Int.ofNat 1298595005743994, Int.negSucc 570305235151516, Int.ofNat 140721986833614, Int.ofNat 6786554464563, Int.negSucc 16590039293290, Int.negSucc 326443876049,
    Int.ofNat 5130180966142, Int.negSucc 1200109816665, Int.negSucc 1615400355299, Int.ofNat 1056989834841, Int.ofNat 306718995230, Int.negSucc 577295529913, Int.ofNat 94163250218, Int.ofNat 244192050806,
    Int.negSucc 136321013579, Int.negSucc 55844040736, Int.ofNat 97453483175, Int.negSucc 7712909552, Int.negSucc 47049642587, Int.ofNat 19632299459, Int.ofNat 12727257456, Int.negSucc 25601007683,
    Int.negSucc 7103785416, Int.ofNat 8474074156, Int.negSucc 9123106563, Int.negSucc 7106090424, Int.ofNat 7714920274, Int.ofNat 3651700878, Int.ofNat 1163802414, Int.ofNat 9119039956,
    Int.ofNat 7128089587, Int.ofNat 1283277832, Int.ofNat 2335336457, Int.negSucc 1522341788, Int.negSucc 8075887533, Int.negSucc 6864366306, Int.negSucc 5526847100, Int.negSucc 6173485187,
    Int.ofNat 156170054, Int.ofNat 8555107346, Int.ofNat 9310598915, Int.ofNat 6511819236, Int.ofNat 5421476857, Int.ofNat 1320689785, Int.negSucc 8245831374, Int.negSucc 14857873382,
    Int.negSucc 10330214368, Int.ofNat 1999420638, Int.ofNat 11626960746, Int.ofNat 12429385880, Int.ofNat 6528821966, Int.negSucc 310402428, Int.negSucc 4243268894, Int.negSucc 4931219093,
    Int.negSucc 3793342534, Int.negSucc 2297068429, Int.negSucc 1162851590, Int.negSucc 504969882, Int.negSucc 192681066, Int.negSucc 64606709, Int.negSucc 19467878, Int.negSucc 5189560
],
  [
    Int.ofNat 870527870714693900, Int.negSucc 1632427687132937923, Int.ofNat 1337097409439429362, Int.negSucc 934959664590407537, Int.ofNat 525416115406681032, Int.negSucc 192979430022353030, Int.negSucc 17137525019619104, Int.ofNat 104935608804488364,
    Int.negSucc 103903954250490401, Int.ofNat 60072029645050374, Int.negSucc 12507257944376231, Int.negSucc 17282743916542898, Int.ofNat 25505294795172324, Int.negSucc 19313859600697795, Int.ofNat 8540238911915087, Int.negSucc 78194992140779,
    Int.negSucc 3748987560928125, Int.ofNat 3911308222803814, Int.negSucc 2480657253147600, Int.ofNat 1048744222095069, Int.negSucc 237674606405828, Int.negSucc 25090978016802, Int.ofNat 32762897882356, Int.ofNat 2067383785778,
    Int.negSucc 10326461433951, Int.ofNat 1998576244752, Int.ofNat 3375404408029, Int.negSucc 2001832150062, Int.negSucc 680147394287, Int.ofNat 1159260324222, Int.negSucc 126787619000, Int.negSucc 476213818050,
    Int.ofNat 271532355741, Int.ofNat 142914978620, Int.negSucc 186161110976, Int.ofNat 11018219959, Int.ofNat 96146095894, Int.negSucc 54220934117, Int.negSucc 41051469034, Int.ofNat 30752370213,
    Int.negSucc 12427748485, Int.negSucc 31009413157, Int.ofNat 1926959352, Int.ofNat 4868835575, Int.negSucc 3994358755, Int.ofNat 3623157057, Int.ofNat 16195349941, Int.ofNat 14712680811,
    Int.ofNat 6394357575, Int.ofNat 8926692021, Int.ofNat 6600360983, Int.negSucc 8411931247, Int.negSucc 14700459574, Int.negSucc 11321512052, Int.negSucc 13074351172, Int.negSucc 12570599010,
    Int.ofNat 1569369132, Int.ofNat 16806360339, Int.ofNat 18288730094, Int.ofNat 13269860785, Int.ofNat 10824534332, Int.ofNat 2401500523, Int.negSucc 16578804520, Int.negSucc 29702350791,
    Int.negSucc 20545479870, Int.ofNat 4143625533, Int.ofNat 23367289806, Int.ofNat 24808437115, Int.ofNat 12948303437, Int.negSucc 671677726, Int.negSucc 8541526599, Int.negSucc 9848270059,
    Int.negSucc 7570263128, Int.negSucc 4578437393, Int.negSucc 2310640581, Int.negSucc 1005654834, Int.negSucc 381264656, Int.negSucc 128652558, Int.negSucc 38333689, Int.negSucc 10342182
],
  [
    Int.negSucc 389862936024868190, Int.ofNat 716272766445537175, Int.negSucc 546012193685824708, Int.ofNat 320946958246696221, Int.negSucc 104138476554434660, Int.negSucc 53798156662563007, Int.ofNat 130409028284527429, Int.negSucc 133593531056808484,
    Int.ofNat 91563376020296584, Int.negSucc 37249034833398316, Int.negSucc 4960614766703933, Int.ofNat 25124005134171412, Int.negSucc 25924668389847399, Int.ofNat 16389460923851965, Int.negSucc 5445806934196013, Int.negSucc 1772251401584389,
    Int.ofNat 4315324965079937, Int.negSucc 3745784224959202, Int.ofNat 2123078447969646, Int.negSucc 782625663392281, Int.ofNat 116351274694433, Int.ofNat 54311159444849, Int.negSucc 30064500391745, Int.negSucc 6288503367380,
    Int.ofNat 10327433465585, Int.negSucc 764423860255, Int.negSucc 3712147483393, Int.ofNat 1671189213915, Int.ofNat 955964978964, Int.negSucc 1101769299805, Int.ofNat 24529052238, Int.ofNat 528952117002,
    Int.negSucc 215194221646, Int.negSucc 153595230773, Int.ofNat 184317090478, Int.ofNat 8963342760, Int.negSucc 99242860901, Int.ofNat 28617330542, Int.ofNat 32307494464, Int.negSucc 48717155703,
    Int.negSucc 18999414092, Int.ofNat 17746881434, Int.negSucc 15795812492, Int.negSucc 15270755031, Int.ofNat 14884228284, Int.ofNat 8491882936, Int.ofNat 2572047640, Int.ofNat 17567216953,
    Int.ofNat 14341586396, Int.ofNat 2770586543, Int.ofNat 4089352768, Int.negSucc 3471726580, Int.negSucc 16058219539, Int.negSucc 13763560236, Int.negSucc 11125544870, Int.negSucc 12021126624,
    Int.ofNat 835496065, Int.ofNat 17375650906, Int.ofNat 18569707780, Int.ofNat 12902449535, Int.ofNat 10653712687, Int.ofNat 2191017911, Int.negSucc 17005381721, Int.negSucc 29775502078,
    Int.negSucc 20129532415, Int.ofNat 4674398031, Int.ofNat 23564068351, Int.ofNat 24699940490, Int.ofNat 12682928447, Int.negSucc 931463962, Int.negSucc 8616702807, Int.negSucc 9847752634,
    Int.negSucc 7513471678, Int.negSucc 4522105856, Int.negSucc 2277576585, Int.negSucc 984360955, Int.negSucc 373871629, Int.negSucc 124805164, Int.negSucc 37425674, Int.negSucc 9932048
],
  [
    Int.negSucc 169346727538794368, Int.ofNat 345608753383692405, Int.negSucc 359929856024500755, Int.ofNat 365994204918442179, Int.negSucc 347677122005439775, Int.ofNat 297397204383146589, Int.negSucc 220483741627868762, Int.ofNat 132869879203107122,
    Int.negSucc 53833654192326422, Int.negSucc 2062969614532161, Int.ofNat 29820130444267435, Int.negSucc 33888371857435601, Int.ofNat 24156547762816445, Int.negSucc 10785146181794520, Int.ofNat 511049290453837, Int.ofNat 4386377519869319,
    Int.negSucc 4910811951103115, Int.ofNat 3320734803116069, Int.negSucc 1512685929368104, Int.ofNat 373907756246124, Int.ofNat 52958615992536, Int.negSucc 86745567830550, Int.ofNat 21383729304034, Int.ofNat 12971512512886,
    Int.negSucc 9703023028859, Int.negSucc 1321969242198, Int.ofNat 4137783458612, Int.negSucc 1040362531812, Int.negSucc 1319777080688, Int.ofNat 1010083123506, Int.ofNat 200081970879, Int.negSucc 539980859944,
    Int.ofNat 150095736374, Int.ofNat 221141338115, Int.negSucc 161227831556, Int.negSucc 37676080595, Int.ofNat 102927503937, Int.negSucc 32907420710, Int.negSucc 54009802763, Int.ofNat 24320825277,
    Int.negSucc 2651102439, Int.negSucc 31573736405, Int.negSucc 2881843885, Int.ofNat 8067877720, Int.negSucc 1828566629, Int.ofNat 1613863834, Int.ofNat 16542776738, Int.ofNat 16134790925,
    Int.ofNat 5384160952, Int.ofNat 8094973369, Int.ofNat 6807142341, Int.negSucc 9170039557, Int.negSucc 15387774735, Int.negSucc 11007476428, Int.negSucc 12905698635, Int.negSucc 12244022346,
    Int.ofNat 2621040542, Int.ofNat 17474303690, Int.ofNat 18108847659, Int.ofNat 12988541499, Int.ofNat 10478203778, Int.ofNat 1491578851, Int.negSucc 17611852644, Int.negSucc 29791364559,
    Int.negSucc 19461537124, Int.ofNat 5484696504, Int.ofNat 23967394878, Int.ofNat 24480053167, Int.ofNat 12192221668, Int.negSucc 1287089544, Int.negSucc 8793488237, Int.negSucc 9816340212,
    Int.negSucc 7421574568, Int.negSucc 4435294625, Int.negSucc 2215345085, Int.negSucc 955085447, Int.negSucc 358825325, Int.negSucc 119952528, Int.negSucc 35425574, Int.negSucc 9459169
],
  [
    Int.ofNat 577380632221038068, Int.negSucc 1112995599494829559, Int.ofNat 994123070748184478, Int.negSucc 816378693526275505, Int.ofNat 606671481595075750, Int.negSucc 395510585798213399, Int.ofNat 210771132373709862, Int.negSucc 71848558958578882,
    Int.negSucc 13930286418760765, Int.ofNat 51340536399448099, Int.negSucc 53780860055752003, Int.ofNat 37764325406977986, Int.negSucc 17602724816471113, Int.ofNat 2160506548502610, Int.ofNat 5620838578780879, Int.negSucc 7031911451391279,
    Int.ofNat 5087392874605690, Int.negSucc 2484607418810884, Int.ofNat 664876589417213, Int.ofNat 116202960781260, Int.negSucc 224565771377409, Int.ofNat 102979305361446, Int.negSucc 3309483696991, Int.negSucc 20842852767281,
    Int.ofNat 7551918080775, Int.ofNat 4209067426732, Int.negSucc 4337524998756, Int.ofNat 74085162522, Int.ofNat 1789481240635, Int.negSucc 775074848070, Int.negSucc 454658354875, Int.ofNat 578536313352,
    Int.negSucc 19946932139, Int.negSucc 257451376923, Int.ofNat 133715837490, Int.ofNat 79745111617, Int.negSucc 104948473740, Int.negSucc 6106963173, Int.ofNat 49254736027, Int.negSucc 38333613517,
    Int.negSucc 32703915378, Int.ofNat 18366829946, Int.negSucc 7997751633, Int.negSucc 17658328575, Int.ofNat 12671767577, Int.ofNat 11860580444, Int.ofNat 3684600024, Int.ofNat 15445853129,
    Int.ofNat 14373535089, Int.ofNat 3509237684, Int.ofNat 2376524113, Int.negSucc 4849446518, Int.negSucc 15710165553, Int.negSucc 13797200029, Int.negSucc 11353526111, Int.negSucc 11001012421,
    Int.ofNat 2431504685, Int.ofNat 18105697735, Int.ofNat 18363103144, Int.ofNat 12532267624, Int.ofNat 10055055205, Int.ofNat 805540892, Int.negSucc 18506177044, Int.negSucc 29853518288,
    Int.negSucc 18470441655, Int.ofNat 6678085963, Int.ofNat 24418614327, Int.ofNat 24162923949, Int.ofNat 11546363520, Int.negSucc 1841305346, Int.negSucc 8979502474, Int.negSucc 9786853104,
    Int.negSucc 7289245945, Int.negSucc 4308251185, Int.negSucc 2136945302, Int.negSucc 910533223, Int.negSucc 341046651, Int.negSucc 112335780, Int.negSucc 33194729, Int.negSucc 8691234
],
  [
    Int.negSucc 698984781788411360, Int.ofNat 1329213348960776810, Int.negSucc 1138137404002375034, Int.ofNat 865735697448940012, Int.negSucc 566700445762520349, Int.ofNat 294086636448459498, Int.negSucc 85969931744035587, Int.negSucc 41761795622446545,
    Int.ofNat 94919980641087971, Int.negSucc 94202018504241741, Int.ofNat 65487189788499761, Int.negSucc 31113827509014678, Int.ofNat 4850217277682266, Int.ofNat 8738178965211354, Int.negSucc 11671242122247467, Int.ofNat 8745307502743551,
    Int.negSucc 4395052690041652, Int.ofNat 1158597445057612, Int.ofNat 340538029418820, Int.negSucc 594179958098566, Int.ofNat 344504415801758, Int.negSucc 85740777317380, Int.negSucc 24447497843300, Int.ofNat 27183840357267,
    Int.negSucc 2899481083222, Int.negSucc 7566084626094, Int.ofNat 3989634131657, Int.ofNat 1287108561001, Int.negSucc 2158468654585, Int.ofNat 401285917481, Int.ofNat 801533639333, Int.negSucc 522675229047,
    Int.negSucc 128204492359, Int.ofNat 329411627060, Int.negSucc 76263413706, Int.negSucc 127458160457, Int.ofNat 96974143049, Int.ofNat 14172046935, Int.negSucc 72185380108, Int.ofNat 6063543183,
    Int.ofNat 15346226194, Int.negSucc 29191993799, Int.negSucc 13080918181, Int.ofNat 12907873371, Int.ofNat 3444951290, Int.negSucc 1936903696, Int.ofNat 16451272563, Int.ofNat 18918440786,
    Int.ofNat 3773822419, Int.ofNat 6190218308, Int.ofNat 6993502059, Int.negSucc 10435913393, Int.negSucc 16666860284, Int.negSucc 10469169665, Int.negSucc 12464609130, Int.negSucc 11446343234,
    Int.ofNat 4685214116, Int.ofNat 18685197326, Int.ofNat 17680302728, Int.ofNat 12395985657, Int.ofNat 9716401945, Int.negSucc 385014196, Int.negSucc 19592689302, Int.negSucc 29769232349,
    Int.negSucc 17164219394, Int.ofNat 8116441555, Int.ofNat 25013074709, Int.ofNat 23704956268, Int.ofNat 10658853772, Int.negSucc 2472911200, Int.negSucc 9241920572, Int.negSucc 9719562136,
    Int.negSucc 7115868346, Int.negSucc 4153615567, Int.negSucc 2032341123, Int.negSucc 859679409, Int.negSucc 317160131, Int.negSucc 104031535, Int.negSucc 30179474, Int.negSucc 7889497
],
  [
    Int.ofNat 544950871506661666, Int.negSucc 1019521818706902826, Int.ofNat 826823023143379444, Int.negSucc 560697858730172696, Int.ofNat 283872294647482133, Int.negSucc 52863610574164128, Int.negSucc 97760096161212099, Int.ofNat 161531004143164710,
    Int.negSucc 155818177654261437, Int.ofNat 110574200175101793, Int.negSucc 55667868100589126, Int.ofNat 11781832936096854, Int.ofNat 12728654191157238, Int.negSucc 19628823691874220, Int.ofNat 15836381221875864, Int.negSucc 8587054802218223,
    Int.ofNat 2579236848020823, Int.ofNat 568470848729772, Int.negSucc 1339138107156412, Int.ofNat 945104950700360, Int.negSucc 365563365265248, Int.ofNat 28167723475463, Int.ofNat 56434526707693, Int.negSucc 28017254268455,
    Int.negSucc 4807615086451, Int.ofNat 10679837292655, Int.negSucc 2623444428341, Int.negSucc 2938852522856, Int.ofNat 2347372246929, Int.ofNat 213984253713, Int.negSucc 1105541136492, Int.ofNat 423350214003,
    Int.ofNat 339745736151, Int.negSucc 342308490692, Int.negSucc 2120029167, Int.ofNat 178768117389, Int.negSucc 82544417852, Int.negSucc 68114741891, Int.ofNat 63605814069, Int.negSucc 12914442100,
    Int.negSucc 51737041300, Int.ofNat 13632785509, Int.ofNat 5642363791, Int.negSucc 18750329471, Int.ofNat 7386614764, Int.ofNat 16546379641, Int.ofNat 6730188655, Int.ofNat 11726077828,
    Int.ofNat 13646807347, Int.ofNat 5073728355, Int.negSucc 306492460, Int.negSucc 7431067643, Int.negSucc 14951133815, Int.negSucc 13613178013, Int.negSucc 11747846701, Int.negSucc 9175890954,
    Int.ofNat 5154998501, Int.ofNat 19101213345, Int.ofNat 17852759104, Int.ofNat 11892492136, Int.ofNat 8952420716, Int.negSucc 1605378259, Int.negSucc 20852477264, Int.negSucc 29642665964,
    Int.negSucc 15503558507, Int.ofNat 9919124490, Int.ofNat 25584837560, Int.ofNat 23076198788, Int.ofNat 9622674170, Int.negSucc 3278414763, Int.negSucc 9492735122, Int.negSucc 9632545504,
    Int.negSucc 6902848206, Int.negSucc 3960367705, Int.negSucc 1915128037, Int.negSucc 796888835, Int.negSucc 291547640, Int.negSucc 93900413, Int.negSucc 27058959, Int.negSucc 6925728
],
  [
    Int.negSucc 243147898460255916, Int.ofNat 433517167381033598, Int.negSucc 291908799502688140, Int.ofNat 105085773815549725, Int.ofNat 73159614457607747, Int.negSucc 198261274692973889, Int.ofNat 248789392580499322, Int.negSucc 229833775997168871,
    Int.ofNat 166000556963635993, Int.negSucc 88622237450411731, Int.ofNat 23454817164124251, Int.ofNat 16343916416316869, Int.negSucc 30520042604853867, Int.ofNat 27117374714458296, Int.negSucc 16363863595505254, Int.ofNat 6054100661026360,
    Int.ofNat 221968294411477, Int.negSucc 2393672693565325, Int.ofNat 2101515453835191, Int.negSucc 1063561488082407, Int.ofNat 266261816317120, Int.ofNat 59460213579572, Int.negSucc 81536797952932, Int.ofNat 19466810314150,
    Int.ofNat 14955049625435, Int.negSucc 12323028273367, Int.negSucc 28987052611, Int.ofNat 4677946453119, Int.negSucc 2054696558667, Int.negSucc 1012958857001, Int.ofNat 1378073658813, Int.negSucc 161100239966,
    Int.negSucc 548874145288, Int.ofNat 348047648630, Int.ofNat 113103544319, Int.negSucc 222767466050, Int.ofNat 42301776455, Int.ofNat 85542353513, Int.negSucc 77221508584, Int.negSucc 31080591370,
    Int.ofNat 35499563250, Int.negSucc 17434845506, Int.negSucc 28108708278, Int.ofNat 15821112283, Int.ofNat 12995964456, Int.negSucc 5568696175, Int.ofNat 14485667958, Int.ofNat 22589418859,
    Int.ofNat 2469730656, Int.ofNat 2895230083, Int.ofNat 6595756657, Int.negSucc 11720055775, Int.negSucc 18260657362, Int.negSucc 9912964994, Int.negSucc 11567467890, Int.negSucc 9872933620,
    Int.ofNat 7648611235, Int.ofNat 20160991868, Int.ofNat 16886889955, Int.ofNat 11439863317, Int.ofNat 8392218231, Int.negSucc 3316236862, Int.negSucc 22307645315, Int.negSucc 29231571800,
    Int.negSucc 13436177091, Int.ofNat 11895833011, Int.ofNat 26187057217, Int.ofNat 22267024303, Int.ofNat 8329693641, Int.negSucc 4128714283, Int.negSucc 9778195337, Int.negSucc 9498751183,
    Int.negSucc 6641585101, Int.negSucc 3744675074, Int.negSucc 1776859784, Int.negSucc 730313306, Int.negSucc 262139267, Int.negSucc 83514390, Int.negSucc 23579464, Int.negSucc 5963563
]
]

private def c2_HH_7_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 44241250053222714, Int.ofNat 115876742865710489, Int.negSucc 186071255676417614, Int.ofNat 268549954637511107, Int.negSucc 327889052394682484, Int.ofNat 338859554755201546, Int.negSucc 295953909960232954, Int.ofNat 213517114175007990,
    Int.negSucc 117535217910091641, Int.ofNat 33926155718190407, Int.ofNat 20941243997666794, Int.negSucc 43841026143152251, Int.ofNat 42193446010799709, Int.negSucc 28101245038937927, Int.ofNat 12436334982335401, Int.negSucc 1469119077163788,
    Int.negSucc 3400569047806900, Int.ofNat 3852770546147035, Int.negSucc 2404334411921878, Int.ofNat 897951986437426, Int.negSucc 67346391922042, Int.negSucc 149052289054618, Int.ofNat 86211457960827, Int.negSucc 51351544633,
    Int.negSucc 25196864582382, Int.ofNat 11078723334575, Int.ofNat 4007267091862, Int.negSucc 6009379032459, Int.ofNat 1180633772507, Int.ofNat 1979870228980, Int.negSucc 1420024531382, Int.negSucc 202390841839,
    Int.ofNat 768068188620, Int.negSucc 252262915587, Int.negSucc 249167512988, Int.ofNat 246404963374, Int.ofNat 6351955966, Int.negSucc 145577889569, Int.ofNat 51352940963, Int.ofNat 32564418038,
    Int.negSucc 65842825732, Int.negSucc 3538244411, Int.ofNat 23149489302, Int.negSucc 13813367529, Int.negSucc 2042464813, Int.ofNat 20370072064, Int.ofNat 13068910895, Int.ofNat 6745644330,
    Int.ofNat 10975581244, Int.ofNat 7618547375, Int.negSucc 3497672395, Int.negSucc 11481719751, Int.negSucc 13673756460, Int.negSucc 12856893036, Int.negSucc 12228197455, Int.negSucc 6417612222,
    Int.ofNat 9006903622, Int.ofNat 20035857974, Int.ofNat 16821816110, Int.ofNat 10942528616, Int.ofNat 7184301873, Int.negSucc 5143391630, Int.negSucc 23742507025, Int.negSucc 28629273503,
    Int.negSucc 10999910329, Int.ofNat 14177084647, Int.ofNat 26664717201, Int.ofNat 21190702014, Int.ofNat 6908614060, Int.negSucc 5107251655, Int.negSucc 10024045343, Int.negSucc 9317549183,
    Int.negSucc 6343888425, Int.negSucc 3494562947, Int.negSucc 1630983856, Int.negSucc 656446056, Int.negSucc 232235169, Int.negSucc 72457534, Int.negSucc 20129739, Int.negSucc 4988696
],
  [
    Int.ofNat 204364257565124252, Int.negSucc 413858209814387235, Int.ofNat 422720751593760082, Int.negSucc 419478601786336911, Int.ofNat 388096989001790430, Int.negSucc 321745449892860520, Int.ofNat 227397044205034858, Int.negSucc 123386283921856174,
    Int.ofNat 31586422865614273, Int.ofNat 31471775714583597, Int.negSucc 60165066289302902, Int.ofNat 59914108177777566, Int.negSucc 42793269447264883, Int.ofNat 21522340276899921, Int.negSucc 4870282403437959, Int.negSucc 3931644726146762,
    Int.ofNat 6027422095379658, Int.negSucc 4487184468658618, Int.ofNat 2132672880573491, Int.negSucc 488967978825256, Int.negSucc 166200570498911, Int.ofNat 203119700553726, Int.negSucc 61266092024368, Int.negSucc 26921867080049,
    Int.ofNat 31570617554190, Int.negSucc 5804595715289, Int.negSucc 8651509070676, Int.ofNat 6356104188258, Int.ofNat 460535183333, Int.negSucc 2875717364341, Int.ofNat 1208250455865, Int.ofNat 726935901535,
    Int.negSucc 895757889388, Int.ofNat 100933734832, Int.ofNat 391419269980, Int.negSucc 236836751652, Int.negSucc 93205340671, Int.ofNat 154569532401, Int.negSucc 41191185499, Int.negSucc 86262925080,
    Int.ofNat 43529110510, Int.ofNat 9962555296, Int.negSucc 43066794774, Int.ofNat 11346951488, Int.ofNat 26500319161, Int.negSucc 6171486322, Int.ofNat 9154094429, Int.ofNat 25635052555,
    Int.ofNat 2842852483, Int.negSucc 1802713972, Int.ofNat 4595054206, Int.negSucc 12389467211, Int.negSucc 19567535004, Int.negSucc 9666058124, Int.negSucc 10009455737, Int.negSucc 7060078090,
    Int.ofNat 11266077269, Int.ofNat 21432731181, Int.ofNat 15604613371, Int.ofNat 10055832626, Int.ofNat 6271839018, Int.negSucc 7360854004, Int.negSucc 25334792111, Int.negSucc 27579691569,
    Int.negSucc 8064486953, Int.ofNat 16510504449, Int.ofNat 27006415517, Int.ofNat 19899549290, Int.ofNat 5234106479, Int.negSucc 6083084180, Int.negSucc 10248497962, Int.negSucc 9082183085,
    Int.negSucc 5993165259, Int.negSucc 3229596366, Int.negSucc 1471419875, Int.negSucc 581728601, Int.negSucc 201232130, Int.negSucc 61576650, Int.negSucc 16758369, Int.negSucc 4044160
],
  [
    Int.negSucc 213942548070908262, Int.ofNat 420053195706441795, Int.negSucc 394446525431312053, Int.ofNat 346793595923547540, Int.negSucc 275451746999215919, Int.ofNat 185653039769806377, Int.negSucc 90195798976653732, Int.ofNat 5758855093521482,
    Int.ofNat 53309402083764408, Int.negSucc 80410041690678553, Int.ofNat 78566432611348057, Int.negSucc 58094546767130167, Int.ofNat 31655071913271041, Int.negSucc 9357741890685777, Int.negSucc 3922601088163883, Int.ofNat 8391207428488006,
    Int.negSucc 7224908477646506, Int.ofNat 4065467633189357, Int.negSucc 1363356561973159, Int.negSucc 25579331805260, Int.ofNat 344708338161265, Int.negSucc 191557026794224, Int.ofNat 8785792315542, Int.ofNat 52794231848833,
    Int.negSucc 29767297602718, Int.negSucc 3351403004660, Int.ofNat 12706338435552, Int.negSucc 5045536422983, Int.negSucc 2634364780062, Int.ofNat 3472716481082, Int.negSucc 558511156332, Int.negSucc 1275053899873,
    Int.ofNat 908416739493, Int.ofNat 169127412829, Int.negSucc 524160583124, Int.ofNat 173113968294, Int.ofNat 174364152813, Int.negSucc 192033488816, Int.negSucc 15238656373, Int.ofNat 88434766959,
    Int.negSucc 56133968826, Int.negSucc 36862787838, Int.ofNat 36724673419, Int.ofNat 2738176068, Int.negSucc 14090008176, Int.ofNat 19468804048, Int.ofNat 23241666917, Int.ofNat 2045420698,
    Int.ofNat 5013556418, Int.ofNat 10606475956, Int.negSucc 6288357990, Int.negSucc 16946788326, Int.negSucc 12028265783, Int.negSucc 11109465836, Int.negSucc 12468899125, Int.negSucc 2659539796,
    Int.ofNat 13784123018, Int.ofNat 20484991441, Int.ofNat 15045087676, Int.ofNat 9601299253, Int.ofNat 4525209285, Int.negSucc 9829167497, Int.negSucc 26628094887, Int.negSucc 26123991378,
    Int.negSucc 4800561916, Int.ofNat 19014127323, Int.ofNat 27102719052, Int.ofNat 18244508185, Int.ofNat 3476083422, Int.negSucc 7114543501, Int.negSucc 10403215171, Int.negSucc 8771942274,
    Int.negSucc 5613325338, Int.negSucc 2938302123, Int.negSucc 1310133280, Int.negSucc 505122517, Int.negSucc 170912843, Int.negSucc 51155331, Int.negSucc 13519977, Int.negSucc 3211968
],
  [
    Int.ofNat 124645440312863184, Int.negSucc 238272493131476743, Int.ofNat 205686654654937414, Int.negSucc 153738089066606593, Int.ofNat 87989457970488450, Int.negSucc 18095760932637451, Int.negSucc 43688184057060878, Int.ofNat 86096581009521027,
    Int.negSucc 102882370570077054, Int.ofNat 95120797852795083, Int.negSucc 70489344516525764, Int.ofNat 39890302170615209, Int.negSucc 13174002813580621, Int.negSucc 3988124922519059, Int.ofNat 10889122416099763, Int.negSucc 10401554251383083,
    Int.ofNat 6600045544695515, Int.negSucc 2739935828997559, Int.ofNat 368595880831778, Int.ofNat 455496302201611, Int.negSucc 392707961074556, Int.ofNat 109640048935874, Int.ofNat 54683723802889, Int.negSucc 65914855363620,
    Int.ofNat 17446725054928, Int.ofNat 14442849960828, Int.negSucc 14325575351796, Int.ofNat 1842210418052, Int.ofNat 4984326933185, Int.negSucc 3374904580536, Int.negSucc 433404521300, Int.ofNat 1777151865764,
    Int.negSucc 696169655694, Int.negSucc 485939420064, Int.ofNat 588226699475, Int.negSucc 54780750569, Int.negSucc 285811197402, Int.ofNat 155903032737, Int.ofNat 55887021144, Int.negSucc 136289327050,
    Int.ofNat 18608522110, Int.ofNat 51303630978, Int.negSucc 46006603354, Int.negSucc 5260977831, Int.ofNat 39545349008, Int.ofNat 771528986, Int.ofNat 346449148, Int.ofNat 24994868718,
    Int.ofNat 6193824719, Int.negSucc 7041733261, Int.negSucc 369858858, Int.negSucc 11952628036, Int.negSucc 19559221448, Int.negSucc 10062208581, Int.negSucc 7661401719, Int.negSucc 2472923104,
    Int.ofNat 15105506406, Int.ofNat 21835859119, Int.ofNat 13747965899, Int.ofNat 8170267800, Int.ofNat 3046454485, Int.negSucc 12438019037, Int.negSucc 27949103656, Int.negSucc 24080762520,
    Int.negSucc 994446711, Int.ofNat 21388897318, Int.ofNat 26850937123, Int.ofNat 16367064548, Int.ofNat 1507657170, Int.negSucc 8083518713, Int.negSucc 10472530672, Int.negSucc 8406220278,
    Int.negSucc 5182190355, Int.negSucc 2641897248, Int.negSucc 1144325616, Int.negSucc 430479783, Int.negSucc 142095843, Int.negSucc 41228052, Int.negSucc 10706120, Int.negSucc 2423079
],
  [
    Int.negSucc 15019809168905789, Int.ofNat 22163903768604084, Int.ofNat 125796873707364, Int.negSucc 32751368237690233, Int.ofNat 69016517088075872, Int.negSucc 100562283615923140, Int.ofNat 119432836155331617, Int.negSucc 120693071068202983,
    Int.ofNat 104374511902141780, Int.negSucc 75611331896571338, Int.ofNat 42698061451148616, Int.negSucc 13926935836999757, Int.negSucc 5290018156214195, Int.ofNat 13734142212060149, Int.negSucc 13769192198687624, Int.ofNat 9448471022911355,
    Int.negSucc 4484546745028709, Int.ofNat 1022723186157431, Int.ofNat 485485042737358, Int.negSucc 641783718182980, Int.ofNat 289012014032434, Int.ofNat 13608210819715, Int.negSucc 102959365502916, Int.ofNat 57273229078495,
    Int.ofNat 3480834488707, Int.negSucc 23559043902228, Int.ofNat 11978294129049, Int.ofNat 2936968402009, Int.negSucc 6656053095860, Int.ofNat 2374314220027, Int.ofNat 1719635285067, Int.negSucc 2001103107660,
    Int.ofNat 266345267811, Int.ofNat 832350881619, Int.negSucc 567739099880, Int.negSucc 128991522476, Int.ofNat 345911073035, Int.negSucc 128665547534, Int.negSucc 138161442371, Int.ofNat 117553481738,
    Int.negSucc 3127442847, Int.negSucc 76732003163, Int.ofNat 31989086034, Int.ofNat 32585437807, Int.negSucc 22067634986, Int.ofNat 9539083795, Int.ofNat 34959521471, Int.ofNat 688062244,
    Int.negSucc 4741368451, Int.ofNat 12162200703, Int.negSucc 7461647242, Int.negSucc 22911696544, Int.negSucc 10590022880, Int.negSucc 8094293932, Int.negSucc 11722124252, Int.ofNat 2016579705,
    Int.ofNat 18873375450, Int.ofNat 19995165184, Int.ofNat 12385522638, Int.ofNat 7705558274, Int.ofNat 714366438, Int.negSucc 15445878452, Int.negSucc 28632595225, Int.negSucc 21370481061,
    Int.ofNat 3002507004, Int.ofNat 23693798066, Int.ofNat 26240188878, Int.ofNat 14064170837, Int.negSucc 468621156, Int.negSucc 9007963193, Int.negSucc 10447596857, Int.negSucc 7946593921,
    Int.negSucc 4734374719, Int.negSucc 2331712126, Int.negSucc 982692052, Int.negSucc 359308119, Int.negSucc 114829060, Int.negSucc 32631039, Int.negSucc 8070304, Int.negSucc 1818694
],
  [
    Int.negSucc 56434571912049598, Int.ofNat 115724936848217672, Int.negSucc 123162915366644327, Int.ofNat 132009340408731500, Int.negSucc 137758460761137431, Int.ofNat 135846707972858348, Int.negSucc 123279622098721758, Int.ofNat 100019924253869830,
    Int.negSucc 69409383180460431, Int.ofNat 37226133022310287, Int.negSucc 9661754161063144, Int.negSucc 8885637656448395, Int.ofNat 17171899231440957, Int.negSucc 17049086737215041, Int.ofNat 12175140758939606, Int.negSucc 6271509700238206,
    Int.ofNat 1802275208706108, Int.ofNat 437862535817984, Int.negSucc 907149526347276, Int.ofNat 536585541619996, Int.negSucc 83935009726841, Int.negSucc 125130478448784, Int.ofNat 112433254092676, Int.negSucc 26421999879739,
    Int.negSucc 26103177682535, Int.ofNat 26360249708683, Int.negSucc 5195924717317, Int.negSucc 7960571854125, Int.ofNat 6881527593568, Int.negSucc 390066650267, Int.negSucc 2890212989264, Int.ofNat 1808993926188,
    Int.ofNat 389776472309, Int.negSucc 1088530562438, Int.ofNat 391044493928, Int.ofNat 336955405319, Int.negSucc 398717131309, Int.ofNat 14806428892, Int.ofNat 186149906686, Int.negSucc 129955298150,
    Int.negSucc 50642546953, Int.ofNat 86547568762, Int.negSucc 20902429195, Int.negSucc 31555166306, Int.ofNat 42084850046, Int.ofNat 18464894469, Int.negSucc 8606837641, Int.ofNat 16615252421,
    Int.ofNat 12382036675, Int.negSucc 10658691886, Int.negSucc 9297961847, Int.negSucc 10547769017, Int.negSucc 16929571496, Int.negSucc 11110194081, Int.negSucc 4568654147, Int.ofNat 4222058800,
    Int.ofNat 18530708142, Int.ofNat 20607834645, Int.ofNat 11296827437, Int.ofNat 5680582597, Int.negSucc 1593561765, Int.negSucc 18156817641, Int.negSucc 29064720555, Int.negSucc 18027877624,
    Int.ofNat 7460800414, Int.ofNat 25640668155, Int.ofNat 25055838787, Int.ofNat 11582516375, Int.negSucc 2554161411, Int.negSucc 9806454999, Int.negSucc 10277137774, Int.negSucc 7440367350,
    Int.negSucc 4246742451, Int.negSucc 2027247218, Int.negSucc 826423240, Int.negSucc 292233959, Int.negSucc 91083319, Int.negSucc 24664538, Int.negSucc 6045405, Int.negSucc 1253563
],
  [
    Int.ofNat 72504874203376018, Int.negSucc 144126760480013790, Int.ofNat 140932195784267144, Int.negSucc 134012035434644949, Int.ofNat 121715205004005228, Int.negSucc 103048102318692416, Int.ofNat 78522001856839576, Int.negSucc 50539017445327449,
    Int.ofNat 22999781218289470, Int.negSucc 158239142682405, Int.negSucc 14833172189047420, Int.ofNat 21012846882251709, Int.negSucc 19803955917158614, Int.ofNat 14239293789661775, Int.negSucc 7644946581738970, Int.ofNat 2445825290898415,
    Int.ofNat 391222659741541, Int.negSucc 1170463215441679, Int.ofNat 820816346221060, Int.negSucc 230041383026001, Int.negSucc 122496590411944, Int.ofNat 173972572422679, Int.negSucc 76061900301192, Int.negSucc 15639967489955,
    Int.ofNat 40772257703253, Int.negSucc 20029499747812, Int.negSucc 4421947525918, Int.ofNat 11410362262276, Int.negSucc 4989043868663, Int.negSucc 2150930467809, Int.ofNat 3598352335226, Int.negSucc 1067343159301,
    Int.negSucc 1113268015153, Int.ofNat 1157451849995, Int.negSucc 94614626581, Int.negSucc 549485131259, Int.ofNat 333636452898, Int.ofNat 89818647187, Int.negSucc 250483666245, Int.ofNat 64303546268,
    Int.ofNat 88471121287, Int.negSucc 92399271037, Int.negSucc 3851908131, Int.ofNat 65558649029, Int.negSucc 14453250644, Int.negSucc 9985057389, Int.ofNat 41233325093, Int.ofNat 6027986016,
    Int.negSucc 16254990766, Int.ofNat 8974199206, Int.negSucc 6218743245, Int.negSucc 27086254918, Int.negSucc 10236644412, Int.negSucc 4016124890, Int.negSucc 8780220892, Int.ofNat 7320535414,
    Int.ofNat 23076125536, Int.ofNat 18194405258, Int.ofNat 8902743779, Int.ofNat 4960528781, Int.negSucc 4452107433, Int.negSucc 21324011018, Int.negSucc 28539002010, Int.negSucc 13782994240,
    Int.ofNat 11845177242, Int.ofNat 27164258580, Int.ofNat 23448317147, Int.ofNat 8694436723, Int.negSucc 4542671302, Int.negSucc 10442858815, Int.negSucc 10002985625, Int.negSucc 6838207722,
    Int.negSucc 3759442323, Int.negSucc 1725088481, Int.negSucc 679153486, Int.negSucc 233003919, Int.negSucc 69270270, Int.negSucc 18481864, Int.negSucc 4183718, Int.negSucc 884726
],
  [
    Int.negSucc 49808395028740478, Int.ofNat 97327053249020600, Int.negSucc 90402455073854838, Int.ofNat 78802872126404222, Int.negSucc 62830296799864245, Int.ofNat 43502130023928280, Int.negSucc 22749643054794333, Int.ofNat 3238664551120628,
    Int.ofNat 12238619973512020, Int.negSucc 21618376717943746, Int.ofNat 24291983702023646, Int.negSucc 21330685394937924, Int.ofNat 15055446545881313, Int.negSucc 8137004594718325, Int.ofNat 2652959210724641, Int.ofNat 469012833068446,
    Int.negSucc 1431735493715838, Int.ofNat 1097567083096633, Int.negSucc 392980632283237, Int.negSucc 99952575118553, Int.ofNat 233554449262778, Int.negSucc 140116767790058, Int.ofNat 10095499988181, Int.ofNat 50407509243674,
    Int.negSucc 39746933764031, Int.ofNat 5749663840068, Int.ofNat 13502319683711, Int.negSucc 11381262655523, Int.ofNat 1194042348336, Int.ofNat 4533455832890, Int.negSucc 3347512154586, Int.negSucc 134908980775,
    Int.ofNat 1725690732647, Int.negSucc 950146164512, Int.negSucc 332027717774, Int.ofNat 670209776654, Int.negSucc 227448928962, Int.negSucc 250796612618, Int.ofNat 242686150605, Int.negSucc 19197353210,
    Int.negSucc 136053807505, Int.ofNat 77142543265, Int.ofNat 37608469260, Int.negSucc 50648674896, Int.ofNat 22358764181, Int.ofNat 43033444184, Int.negSucc 10141511991, Int.negSucc 1713144671,
    Int.ofNat 17997864535, Int.negSucc 9707757112, Int.negSucc 21332380592, Int.negSucc 9350619140, Int.negSucc 10757895163, Int.negSucc 11977469519, Int.negSucc 954317893, Int.ofNat 12646058435,
    Int.ofNat 20751839446, Int.ofNat 17155835013, Int.ofNat 8268655059, Int.ofNat 2408536858, Int.negSucc 7765702891, Int.negSucc 23605854323, Int.negSucc 27308918095, Int.negSucc 9042841581,
    Int.ofNat 16402994891, Int.ofNat 28096170088, Int.ofNat 21093996136, Int.ofNat 5740536620, Int.negSucc 6476097877, Int.negSucc 10901710554, Int.negSucc 9543708746, Int.negSucc 6210473360,
    Int.negSucc 3254254983, Int.negSucc 1438690546, Int.negSucc 546158731, Int.negSucc 178907129, Int.negSucc 52054426, Int.negSucc 12881853, Int.negSucc 2946238, Int.negSucc 540267
]
]

private def c2_HH_7_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 16613270636783775, Int.negSucc 31307701235102429, Int.ofNat 25723999305444092, Int.negSucc 17027683072169472, Int.ofNat 6216855259674010, Int.ofNat 5252239431830669, Int.negSucc 15607534555617491, Int.ofNat 23102719421957509,
    Int.negSucc 26493539732013537, Int.ofNat 25466873415439010, Int.negSucc 20804192102910546, Int.ofNat 14148368896766433, Int.negSucc 7433944681611932, Int.ofNat 2221621185468799, Int.ofNat 761605563666329, Int.negSucc 1687024917861638,
    Int.ofNat 1315553200790349, Int.negSucc 524003309358248, Int.negSucc 78620920622933, Int.ofNat 288680582581349, Int.negSucc 209508332497126, Int.ofNat 47449708575676, Int.ofNat 52795190788551, Int.negSucc 61105776003699,
    Int.ofNat 22266453542672, Int.ofNat 11159621608189, Int.negSucc 17942369534576, Int.ofNat 7264212699907, Int.ofNat 3496251745265, Int.negSucc 5730615757733, Int.ofNat 2035411433612, Int.ofNat 1519146252205,
    Int.negSucc 1952977894831, Int.ofNat 422673477665, Int.ofNat 738325652836, Int.negSucc 675867369615, Int.negSucc 16108224687, Int.ofNat 353491951515, Int.negSucc 218233282832, Int.negSucc 88849965128,
    Int.ofNat 161489924805, Int.negSucc 44496756618, Int.negSucc 62153438247, Int.ofNat 75772791714, Int.ofNat 17019328898, Int.negSucc 30022027862, Int.ofNat 31729393847, Int.ofNat 18034721794,
    Int.negSucc 23737756702, Int.negSucc 2156586675, Int.negSucc 3445758420, Int.negSucc 25990090057, Int.negSucc 11449049893, Int.ofNat 167957002, Int.negSucc 2369501011, Int.ofNat 12740736161,
    Int.ofNat 24667793041, Int.ofNat 14909827468, Int.ofNat 4896482282, Int.ofNat 941679724, Int.negSucc 10912120912, Int.negSucc 26134336185, Int.negSucc 24955426696, Int.negSucc 3333348727,
    Int.ofNat 20505146412, Int.ofNat 28184092627, Int.ofNat 18352617076, Int.ofNat 2521426119, Int.negSucc 8195158319, Int.negSucc 11087688191, Int.negSucc 8994696664, Int.negSucc 5507576034,
    Int.negSucc 2768331525, Int.negSucc 1171545222, Int.negSucc 424909429, Int.negSucc 135208740, Int.negSucc 36651912, Int.negSucc 9071611, Int.negSucc 1818423, Int.negSucc 357293
],
  [
    Int.ofNat 6572701533198031, Int.negSucc 14034529683223926, Int.ofNat 16516627931583692, Int.negSucc 20051891216812279, Int.ofNat 23805126227801786, Int.negSucc 26775306612390158, Int.ofNat 28008167226470924, Int.negSucc 26863987402227733,
    Int.ofNat 23255945939100559, Int.negSucc 17747266843408094, Int.ofNat 11424313786351542, Int.negSucc 5558690502535942, Int.ofNat 1181836986252515, Int.ofNat 1241401200054422, Int.negSucc 1893788632366561, Int.ofNat 1417288639757941,
    Int.negSucc 570370606955131, Int.negSucc 87621764396760, Int.ofNat 342587242780786, Int.negSucc 274126901789959, Int.ofNat 87405013573085, Int.ofNat 49774410628951, Int.negSucc 81402652891432, Int.ofNat 42969726204770,
    Int.ofNat 3896450552867, Int.negSucc 22961875277725, Int.ofNat 15251398523943, Int.negSucc 118791646413, Int.negSucc 7223611299239, Int.ofNat 5064311869745, Int.ofNat 145056972946, Int.negSucc 2617455752355,
    Int.ofNat 1626233182967, Int.ofNat 298089844316, Int.negSucc 1047033033293, Int.ofNat 471984218595, Int.ofNat 250212943329, Int.negSucc 429449237880, Int.ofNat 97872005317, Int.ofNat 163518597066,
    Int.negSucc 156503533639, Int.negSucc 4190832059, Int.ofNat 101993458123, Int.negSucc 34526976408, Int.negSucc 20181139581, Int.ofNat 58516353273, Int.ofNat 3503995346, Int.negSucc 25400524875,
    Int.ofNat 15997780091, Int.negSucc 2774103087, Int.negSucc 32108757934, Int.negSucc 10211747903, Int.negSucc 1701049399, Int.negSucc 10659619096, Int.ofNat 2976936987, Int.ofNat 21108043173,
    Int.ofNat 20946090232, Int.ofNat 11477660797, Int.ofNat 4621111627, Int.negSucc 1932398246, Int.negSucc 15047251862, Int.negSucc 27194565406, Int.negSucc 21352187519, Int.ofNat 2488410122,
    Int.ofNat 24239004882, Int.ofNat 27523736329, Int.ofNat 14837511371, Int.negSucc 583370654, Int.negSucc 9652234444, Int.negSucc 11076282686, Int.negSucc 8258580174, Int.negSucc 4810111244,
    Int.negSucc 2293734070, Int.negSucc 927144446, Int.negSucc 323988085, Int.negSucc 96464467, Int.negSucc 25874297, Int.negSucc 5672834, Int.negSucc 1197102, Int.negSucc 182420
],
  [
    Int.negSucc 14072830139219452, Int.ofNat 28197799748667517, Int.negSucc 28251201280292448, Int.ofNat 28022349819505188, Int.negSucc 27124227658091943, Int.ofNat 25187454217483500, Int.negSucc 22005187231078370, Int.ofNat 17658219829790548,
    Int.negSucc 12565455702480076, Int.ofNat 7414745283910309, Int.negSucc 2974841551677433, Int.negSucc 151887003117664, Int.ofNat 1731367792780370, Int.negSucc 1958939028993907, Int.ofNat 1346659289950872, Int.negSucc 493251456933398,
    Int.negSucc 148503132672470, Int.ofNat 397693154255573, Int.negSucc 323457356463823, Int.ofNat 117771156418465, Int.ofNat 47229128865331, Int.negSucc 99774095894579, Int.ofNat 64710771471532, Int.negSucc 6822218907873,
    Int.negSucc 25659758378667, Int.ofNat 23921429418808, Int.negSucc 6124357154061, Int.negSucc 7071253035857, Int.ofNat 8284385265206, Int.negSucc 2443422683395, Int.negSucc 2441337262213, Int.ofNat 2931865019065,
    Int.negSucc 727497560088, Int.negSucc 1060387945638, Int.ofNat 1060742322115, Int.negSucc 133815542518, Int.negSucc 515587108078, Int.ofNat 376090177954, Int.ofNat 32851711911, Int.negSucc 242922622755,
    Int.ofNat 123102861024, Int.ofNat 68502360315, Int.negSucc 96586221712, Int.ofNat 36126645517, Int.ofNat 61555997221, Int.negSucc 31127527998, Int.ofNat 917526471, Int.ofNat 28804673640,
    Int.negSucc 19562547984, Int.negSucc 20550193970, Int.negSucc 2496984227, Int.negSucc 16750738125, Int.negSucc 13115337495, Int.ofNat 3008540318, Int.ofNat 7780903519, Int.ofNat 17533372682,
    Int.ofNat 21959068804, Int.ofNat 10229768767, Int.ofNat 769831249, Int.negSucc 4737039250, Int.negSucc 17978226067, Int.negSucc 27859369834, Int.negSucc 16778151282, Int.ofNat 8985400518,
    Int.ofNat 27097222233, Int.ofNat 25656298336, Int.ofNat 11111103003, Int.negSucc 3677533107, Int.negSucc 10798567800, Int.negSucc 10723366758, Int.negSucc 7472785689, Int.negSucc 4080294390,
    Int.negSucc 1854770985, Int.negSucc 715875443, Int.negSucc 234954575, Int.negSucc 68452590, Int.negSucc 16433273, Int.negSucc 3726191, Int.negSucc 624708, Int.negSucc 113606
],
  [
    Int.ofNat 10952209190741864, Int.negSucc 21605711859209154, Int.ofNat 20686161921571288, Int.negSucc 19092433588053904, Int.ofNat 16786793453653201, Int.negSucc 13808436579650173, Int.ofNat 10326762234670592, Int.negSucc 6659579460711951,
    Int.ofNat 3233050980740806, Int.negSucc 482299331738731, Int.negSucc 1279915964839276, Int.ofNat 1972324373994869, Int.negSucc 1777852258990017, Int.ofNat 1074309764388999, Int.negSucc 288680722622105, Int.negSucc 258711329387674,
    Int.ofNat 446772048139890, Int.negSucc 345600854849467, Int.ofNat 126168114332997, Int.ofNat 52578711421911, Int.negSucc 116879387551635, Int.ofNat 84199574436613, Int.negSucc 17990473939844, Int.negSucc 26629240110405,
    Int.ofNat 32206983077833, Int.negSucc 13609611456155, Int.negSucc 5157830338788, Int.ofNat 11037635155840, Int.negSucc 5909657927919, Int.negSucc 1184606572384, Int.ofNat 3929211815210, Int.negSucc 2215278593387,
    Int.negSucc 511874551232, Int.ofNat 1514614852520, Int.negSucc 769826595286, Int.negSucc 332762567007, Int.ofNat 618171642981, Int.negSucc 236293881302, Int.negSucc 213048722435, Int.ofNat 257200567765,
    Int.negSucc 37273374550, Int.negSucc 118120210061, Int.ofNat 110223458476, Int.ofNat 29535648774, Int.negSucc 59925444765, Int.ofNat 42440324843, Int.ofNat 29881988392, Int.negSucc 40196452439,
    Int.negSucc 171589791, Int.ofNat 6528506308, Int.negSucc 33993785248, Int.negSucc 13867283669, Int.ofNat 7047168037, Int.negSucc 4596874837, Int.ofNat 7349762293, Int.ofNat 26440708331,
    Int.ofNat 18425268176, Int.ofNat 4512190179, Int.ofNat 145516160, Int.negSucc 7624982743, Int.negSucc 22039795968, Int.negSucc 26749491587, Int.negSucc 10578200914, Int.ofNat 14980631911,
    Int.ofNat 28854933403, Int.ofNat 23064451212, Int.ofNat 6820593486, Int.negSucc 6445899163, Int.negSucc 11486434256, Int.negSucc 10201642837, Int.negSucc 6545103748, Int.negSucc 3389789832,
    Int.negSucc 1456580321, Int.negSucc 529493027, Int.negSucc 168106264, Int.negSucc 44264280, Int.negSucc 10797308, Int.negSucc 1989711, Int.negSucc 384589, Int.negSucc 42389
],
  [
    Int.negSucc 4945865200956694, Int.ofNat 9609655694893663, Int.negSucc 8779276956607327, Int.ofNat 7453286263762428, Int.negSucc 5734216150516881, Int.ofNat 3785196760659223, Int.negSucc 1827089274613994, Int.ofNat 111127732214092,
    Int.ofNat 1133256168317215, Int.negSucc 1763433155309800, Int.ofNat 1775360723033033, Int.negSucc 1315007973033218, Int.ofNat 634375652021777, Int.negSucc 3894810308731, Int.negSucc 383000987686785, Int.ofNat 468834794255090,
    Int.negSucc 327629045206449, Int.ofNat 103536922320581, Int.ofNat 71012736550449, Int.negSucc 133107077166932, Int.ofNat 98220928538667, Int.negSucc 25867536057420, Int.negSucc 27628424851252, Int.ofNat 39631101011657,
    Int.negSucc 21343849460360, Int.negSucc 2038612303326, Int.ofNat 12979845959077, Int.negSucc 9712418010520, Int.ofNat 1050013373435, Int.ofNat 4303430651716, Int.negSucc 3866610420417, Int.ofNat 604318428073,
    Int.ofNat 1620909190304, Int.negSucc 1512033041224, Int.ofNat 160129485944, Int.ofNat 698427370286, Int.negSucc 589163281004, Int.negSucc 14388080473, Int.ofNat 326579580962, Int.negSucc 207123144925,
    Int.negSucc 51432069172, Int.ofNat 163290817684, Int.negSucc 47608364322, Int.negSucc 44553662060, Int.ofNat 81181497214, Int.ofNat 1955048439, Int.negSucc 39240643048, Int.ofNat 23404158024,
    Int.negSucc 1404294235, Int.negSucc 37737075310, Int.negSucc 7478457917, Int.negSucc 540161964, Int.negSucc 11838248966, Int.ofNat 3762550444, Int.ofNat 19476111797, Int.ofNat 20610506206,
    Int.ofNat 14431111761, Int.ofNat 4461694145, Int.negSucc 3326628364, Int.negSucc 11966882159, Int.negSucc 23911845240, Int.negSucc 24212096564, Int.negSucc 3988209404, Int.ofNat 20851020572,
    Int.ofNat 29435694478, Int.ofNat 19154801526, Int.ofNat 2629806614, Int.negSucc 8838959203, Int.negSucc 11830456893, Int.negSucc 9346341302, Int.negSucc 5626700824, Int.negSucc 2722070471,
    Int.negSucc 1103021148, Int.negSucc 383302752, Int.negSucc 110961215, Int.negSucc 29172227, Int.negSucc 5907103, Int.negSucc 1214509, Int.negSucc 150549, Int.negSucc 26007
],
  [
    Int.ofNat 861183394450716, Int.negSucc 1584661732431983, Int.ofNat 1191863011405457, Int.negSucc 604155197186542, Int.negSucc 82701407396899, Int.ofNat 747641367628835, Int.negSucc 1264005964537074, Int.ofNat 1527577169838684,
    Int.negSucc 1487502929616961, Int.ofNat 1168189177324786, Int.negSucc 670102686448438, Int.ofNat 142396272460449, Int.ofNat 266566002127621, Int.negSucc 462259206546744, Int.ofNat 436189698434132, Int.negSucc 260733536189299,
    Int.ofNat 48693787615311, Int.ofNat 101532236401454, Int.negSucc 146207078478665, Int.ofNat 103273629103581, Int.negSucc 26810892346752, Int.negSucc 30794412837502, Int.ofNat 46192027683135, Int.negSucc 28059503093980,
    Int.ofNat 1194796499601, Int.ofNat 14279668758339, Int.negSucc 13396628868664, Int.ofNat 3898823060026, Int.ofNat 3979445063812, Int.negSucc 5384889021101, Int.ofNat 2146703204263, Int.ofNat 1250924682417,
    Int.negSucc 2151071890029, Int.ofNat 895971748575, Int.ofNat 518047272949, Int.negSucc 900753474587, Int.ofNat 324173145815, Int.ofNat 269552850742, Int.negSucc 379527545966, Int.ofNat 98983438887,
    Int.ofNat 162834535995, Int.negSucc 146195477275, Int.ofNat 20604443572, Int.ofNat 101888208305, Int.negSucc 52074419991, Int.negSucc 10916277120, Int.ofNat 47496012480, Int.negSucc 29400215168,
    Int.negSucc 27557273595, Int.ofNat 8687694679, Int.negSucc 20732092344, Int.negSucc 17388025572, Int.ofNat 10716701038, Int.ofNat 7159459803, Int.ofNat 12552397867, Int.ofNat 25062013083,
    Int.ofNat 12848968433, Int.negSucc 2034613776, Int.negSucc 5473010690, Int.negSucc 14490481744, Int.negSucc 26129354489, Int.negSucc 20155698241, Int.ofNat 4010368220, Int.ofNat 25522922957,
    Int.ofNat 28233463463, Int.ofNat 14803767042, Int.negSucc 1653493185, Int.negSucc 10735100426, Int.negSucc 11605404137, Int.negSucc 8401525878, Int.negSucc 4652288020, Int.negSucc 2119975795,
    Int.negSucc 811115372, Int.negSucc 258972682, Int.negSucc 73574510, Int.negSucc 16375342, Int.negSucc 3585922, Int.negSucc 497281, Int.negSucc 89384, Int.negSucc 4186
],
  [
    Int.ofNat 459571053990893, Int.negSucc 945862075979855, Int.ofNat 1015084245511612, Int.negSucc 1096412759749392, Int.ofNat 1146734677277577, Int.negSucc 1121539109605580, Int.ofNat 988891609286869, Int.negSucc 743224586345764,
    Int.ofNat 413410991392517, Int.negSucc 60278121116868, Int.negSucc 239189099733841, Int.ofNat 417465110270244, Int.negSucc 442648479628614, Int.ofNat 332794557879361, Int.negSucc 149626606273279, Int.negSucc 27332541002464,
    Int.ofNat 134773429708188, Int.negSucc 150280004264833, Int.ofNat 95725409872334, Int.negSucc 18345587339222, Int.negSucc 37444848747371, Int.ofNat 51742000085697, Int.negSucc 32509011989235, Int.ofNat 3212139925198,
    Int.ofNat 15490721608136, Int.negSucc 16682338323123, Int.ofNat 6827070881278, Int.ofNat 3189609173711, Int.negSucc 6622680375523, Int.ofNat 3892120928250, Int.ofNat 439390498137, Int.negSucc 2548600314529,
    Int.ofNat 1759492702190, Int.ofNat 44967856741, Int.negSucc 1055074002610, Int.ofNat 737795610181, Int.ofNat 43814260405, Int.negSucc 468405105542, Int.ofNat 297940160141, Int.ofNat 72882303199,
    Int.negSucc 210441751368, Int.ofNat 116819459503, Int.ofNat 77934364095, Int.negSucc 97183608316, Int.ofNat 37011536534, Int.ofNat 53145624834, Int.negSucc 56835396592, Int.negSucc 7227859377,
    Int.ofNat 19236610052, Int.negSucc 39187184546, Int.negSucc 18078640660, Int.ofNat 14922490222, Int.negSucc 3550162465, Int.ofNat 3994106081, Int.ofNat 27495093476, Int.ofNat 20365011487,
    Int.ofNat 3883246860, Int.negSucc 1982389674, Int.negSucc 7814516084, Int.negSucc 19432886280, Int.negSucc 25777183996, Int.negSucc 13730103344, Int.ofNat 11441429395, Int.ofNat 28847813164,
    Int.ofNat 25868889543, Int.ofNat 9464333147, Int.negSucc 5467872443, Int.negSucc 11918221336, Int.negSucc 11098275539, Int.negSucc 7221242030, Int.negSucc 3747298730, Int.negSucc 1591099831,
    Int.negSucc 562671442, Int.negSucc 173343128, Int.negSucc 42444031, Int.negSucc 9917470, Int.negSucc 1532778, Int.negSucc 287480, Int.negSucc 17170, Int.negSucc 3589
],
  [
    Int.negSucc 289781198893607, Int.ofNat 567449651707968, Int.negSucc 528765701608758, Int.ofNat 457767677848626, Int.negSucc 349145922787547, Int.ofNat 203080896575688, Int.negSucc 29995168575816, Int.negSucc 147498156339723,
    Int.ofNat 297343353556067, Int.negSucc 386276660483233, Int.ofNat 391670758780121, Int.negSucc 312457898666519, Int.ofNat 173545776683496, Int.negSucc 19565727557691, Int.negSucc 100928244917451, Int.ofNat 154852639814744,
    Int.negSucc 137613450000537, Int.ofNat 73224352510155, Int.negSucc 402004948796, Int.negSucc 47013767335443, Int.ofNat 55387568536861, Int.negSucc 33471442026578, Int.ofNat 2823133511070, Int.ofNat 17231164473733,
    Int.negSucc 19422673013269, Int.ofNat 9279695814813, Int.ofNat 2349910765325, Int.negSucc 7589233763349, Int.ofNat 5597979124623, Int.negSucc 636586438905, Int.negSucc 2673308198075, Int.ofNat 2610515967192,
    Int.negSucc 647373862464, Int.negSucc 1005048875173, Int.ofNat 1145031169324, Int.negSucc 328780357148, Int.negSucc 429262449901, Int.ofNat 501161277384, Int.negSucc 113040173463, Int.negSucc 202702581685,
    Int.ofNat 224518624984, Int.negSucc 7332684773, Int.negSucc 103995352661, Int.ofNat 98825077696, Int.ofNat 19401964642, Int.negSucc 65819538238, Int.ofNat 26867529114, Int.ofNat 6520960346,
    Int.negSucc 47642058757, Int.negSucc 4591729582, Int.ofNat 4328252691, Int.negSucc 13965758817, Int.ofNat 7036246697, Int.ofNat 21093089511, Int.ofNat 18136784521, Int.ofNat 15541306696,
    Int.ofNat 4541069693, Int.negSucc 6739444522, Int.negSucc 12200274373, Int.negSucc 21029024029, Int.negSucc 23966354440, Int.negSucc 6722567490, Int.ofNat 19110802060, Int.ofNat 30483169862,
    Int.ofNat 21484594043, Int.ofNat 4209856057, Int.negSucc 8746361136, Int.negSucc 12559382923, Int.negSucc 10062555858, Int.negSucc 6060903571, Int.negSucc 2887057654, Int.negSucc 1137286146,
    Int.negSucc 381625266, Int.negSucc 102959049, Int.negSucc 25730385, Int.negSucc 4420358, Int.negSucc 867470, Int.negSucc 63405, Int.negSucc 12618, Int.ofNat 870
]
]

private def c2_HH_7_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 63599164024948, Int.ofNat 135932136289468, Int.negSucc 161252907366410, Int.ofNat 200175618146885, Int.negSucc 246854831714393, Int.ofNat 292004096102902, Int.negSucc 323334566926683, Int.ofNat 327712390601761,
    Int.negSucc 295036332985187, Int.ofNat 222993917993790, Int.negSucc 120536730689351, Int.ofNat 7987777023647, Int.ofNat 87982621349121, Int.negSucc 143277165568209, Int.ofNat 146303604251170, Int.negSucc 103454994765392,
    Int.ofNat 37269690835294, Int.ofNat 23502365784636, Int.negSucc 56473670371786, Int.ofNat 55224668712537, Int.negSucc 29800552464180, Int.negSucc 718773996565, Int.ofNat 19847859120874, Int.negSucc 21465699426835,
    Int.ofNat 10749053994805, Int.ofNat 1941848437292, Int.negSucc 8440369231264, Int.ofNat 7103920227840, Int.negSucc 1754918628048, Int.negSucc 2587471564218, Int.ofNat 3348578955409, Int.negSucc 1445463523827,
    Int.negSucc 753849844752, Int.ofNat 1458467873282, Int.negSucc 776768862078, Int.negSucc 254360174060, Int.ofNat 646927194972, Int.negSucc 350662761131, Int.negSucc 113960292208, Int.ofNat 308552708926,
    Int.negSucc 131836895150, Int.negSucc 66639358334, Int.ofNat 156194204973, Int.negSucc 45233123370, Int.negSucc 52522959150, Int.ofNat 68235284878, Int.negSucc 26025852410, Int.negSucc 47206864029,
    Int.ofNat 19782845488, Int.negSucc 16445164167, Int.negSucc 24912456325, Int.ofNat 18756888137, Int.ofNat 11897912892, Int.ofNat 7388085479, Int.ofNat 25809711006, Int.ofNat 14937609968,
    Int.negSucc 5738023214, Int.negSucc 8636248041, Int.negSucc 13318465107, Int.negSucc 24074038025, Int.negSucc 20221627402, Int.ofNat 2598120614, Int.ofNat 25164768831, Int.ofNat 29601021349,
    Int.ofNat 16405061906, Int.negSucc 1228139345, Int.negSucc 11276449640, Int.negSucc 12330164785, Int.negSucc 8897005143, Int.negSucc 4828785064, Int.negSucc 2135389033, Int.negSucc 784950744,
    Int.negSucc 233873477, Int.negSucc 62695763, Int.negSucc 11952110, Int.negSucc 2461171, Int.negSucc 214433, Int.negSucc 41562, Int.ofNat 2273, Int.negSucc 181
],
  [
    Int.ofNat 124648144262834, Int.negSucc 248181727548156, Int.ofNat 244113262034227, Int.negSucc 234958358258618, Int.ofNat 217594276428365, Int.negSucc 188597666662629, Int.ofNat 145559040693138, Int.negSucc 88591799653130,
    Int.ofNat 21904564639210, Int.ofNat 45750519553339, Int.negSucc 102095686692955, Int.ofNat 134677088656083, Int.negSucc 135251640994423, Int.ofNat 104167234146061, Int.negSucc 51661430280185, Int.negSucc 4553062903980,
    Int.ofNat 46022269687964, Int.negSucc 60848149247474, Int.ofNat 48898127328345, Int.negSucc 20889362104327, Int.negSucc 7289473292956, Int.ofNat 23027080582302, Int.negSucc 22407182724034, Int.ofNat 10740400708933,
    Int.ofNat 2413010687851, Int.negSucc 9374040446509, Int.ofNat 8307171802641, Int.negSucc 2666738558775, Int.negSucc 2460016682268, Int.ofNat 3967803242772, Int.negSucc 2249614857216, Int.negSucc 363271295141,
    Int.ofNat 1648964259343, Int.negSucc 1240975095768, Int.ofNat 44879152703, Int.ofNat 690745192901, Int.negSucc 592065626608, Int.ofNat 57329822220, Int.ofNat 325054538146, Int.negSucc 259414564533,
    Int.ofNat 18872170029, Int.ofNat 175479059769, Int.negSucc 113906940004, Int.negSucc 11339084514, Int.ofNat 91084838864, Int.negSucc 62538751905, Int.negSucc 32084683629, Int.ofNat 35989465302,
    Int.negSucc 37259891732, Int.negSucc 26803866155, Int.ofNat 24638521646, Int.ofNat 1412296180, Int.ofNat 954990507, Int.ofNat 28869049452, Int.ofNat 21055479774, Int.ofNat 1190543092,
    Int.negSucc 5114856250, Int.negSucc 9871912766, Int.negSucc 18770730501, Int.negSucc 23700292943, Int.negSucc 13162810870, Int.ofNat 11086214269, Int.ofNat 29477764884, Int.ofNat 27082830731,
    Int.ofNat 9874329164, Int.negSucc 5976422259, Int.negSucc 12732842933, Int.negSucc 11691770392, Int.negSucc 7403516861, Int.negSucc 3715659621, Int.negSucc 1507318188, Int.negSucc 497556340,
    Int.negSucc 143595861, Int.negSucc 30349954, Int.negSucc 6577495, Int.negSucc 670976, Int.negSucc 128669, Int.ofNat 5278, Int.negSucc 670, Int.ofNat 271
],
  [
    Int.negSucc 18461711590345, Int.ofNat 33549502488267, Int.negSucc 23428028885095, Int.ofNat 6789025668795, Int.ofNat 15763212690718, Int.negSucc 42707348458491, Int.ofNat 71351776424486, Int.negSucc 97502108477367,
    Int.ofNat 115949384604777, Int.negSucc 121312782246347, Int.ofNat 109924670219532, Int.negSucc 81520820749255, Int.ofNat 40750880954266, Int.ofNat 3353571598600, Int.negSucc 39450195731545, Int.ofNat 58083787327116,
    Int.negSucc 55344338370719, Int.ofNat 35143984653266, Int.negSucc 7521500812064, Int.negSucc 15499520954308, Int.ofNat 25632905742788, Int.negSucc 21557628926960, Int.ofNat 8867586192169, Int.ofNat 3983869155766,
    Int.negSucc 10445040921588, Int.ofNat 9071242890012, Int.negSucc 3123880258439, Int.negSucc 2491965226129, Int.ofNat 4502937022518, Int.negSucc 2955623595176, Int.ofNat 46827179324, Int.ofNat 1754362274856,
    Int.negSucc 1676121612897, Int.ofNat 414595603843, Int.ofNat 641903225617, Int.negSucc 811473008394, Int.ofNat 290737062225, Int.ofNat 264647398855, Int.negSucc 369776010246, Int.ofNat 150600501038,
    Int.ofNat 140754976926, Int.negSucc 172074067707, Int.ofNat 62178926906, Int.ofNat 77240142928, Int.negSucc 95147150700, Int.ofNat 7332851216, Int.ofNat 30895147780, Int.negSucc 57121227687,
    Int.negSucc 9872394892, Int.ofNat 17631601101, Int.negSucc 14357376804, Int.ofNat 7905630833, Int.ofNat 26679036850, Int.ofNat 15509938321, Int.ofNat 12779865714, Int.ofNat 3724253141,
    Int.negSucc 10900357744, Int.negSucc 14791549869, Int.negSucc 19068820259, Int.negSucc 21622545762, Int.negSucc 5726690368, Int.ofNat 20076913985, Int.ofNat 31523269635, Int.ofNat 21713065432,
    Int.ofNat 3505775633, Int.negSucc 9879726260, Int.negSucc 13410356276, Int.negSucc 10312856401, Int.negSucc 5969123352, Int.negSucc 2698400956, Int.negSucc 991144574, Int.negSucc 309305363,
    Int.negSucc 72469124, Int.negSucc 16583366, Int.negSucc 1955689, Int.negSucc 375406, Int.ofNat 10366, Int.negSucc 2295, Int.ofNat 857, Int.ofNat 0
],
  [
    Int.negSucc 46689309064946, Int.ofNat 94183916439507, Int.negSucc 96297622035503, Int.ofNat 98997523554901, Int.negSucc 100960143760000, Int.ofNat 100522890532023, Int.negSucc 95680254704971, Int.ofNat 84683841650792,
    Int.negSucc 66415219301653, Int.ofNat 41315739751966, Int.negSucc 11695025713104, Int.negSucc 17944787516231, Int.ofNat 41927773163063, Int.negSucc 54714580972687, Int.ofNat 53265847950310, Int.negSucc 38407381797963,
    Int.ofNat 15482752366615, Int.ofNat 7524184675236, Int.negSucc 22740917785210, Int.ofNat 25975172934614, Int.negSucc 18201646039047, Int.ofNat 5033142454953, Int.ofNat 6515823444342, Int.negSucc 11481180490460,
    Int.ofNat 9215959899828, Int.negSucc 2938186712830, Int.negSucc 2825908471345, Int.ofNat 4985129967343, Int.negSucc 3478221358804, Int.ofNat 361288999075, Int.ofNat 1826264571566, Int.negSucc 2045475112939,
    Int.ofNat 782530048350, Int.ofNat 532855600354, Int.negSucc 983868393884, Int.ofNat 540196281091, Int.ofNat 148937897788, Int.negSucc 445087608107, Int.ofNat 299787847680, Int.ofNat 63562254093,
    Int.negSucc 210588861368, Int.ofNat 151444208377, Int.ofNat 33628533879, Int.negSucc 118184476454, Int.ofNat 62884282833, Int.ofNat 8298648847, Int.negSucc 75431399415, Int.ofNat 19841517329,
    Int.ofNat 3047149113, Int.negSucc 33034357763, Int.ofNat 22375176101, Int.ofNat 22843522531, Int.ofNat 2794604639, Int.ofNat 22768595134, Int.ofNat 15890924093, Int.negSucc 10640720043,
    Int.negSucc 13620836396, Int.negSucc 13335724445, Int.negSucc 21922410063, Int.negSucc 17764877101, Int.ofNat 5021611866, Int.ofNat 26871728083, Int.ofNat 30024020277, Int.ofNat 15495313706,
    Int.negSucc 2951813429, Int.negSucc 12698799834, Int.negSucc 12854434312, Int.negSucc 8801360646, Int.negSucc 4492914012, Int.negSucc 1847287278, Int.negSucc 626704649, Int.negSucc 162869707,
    Int.negSucc 39494003, Int.negSucc 5334905, Int.negSucc 1034586, Int.ofNat 14662, Int.negSucc 7361, Int.ofNat 2573, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27128262880975, Int.negSucc 53163393466562, Int.ofNat 49867394556759, Int.negSucc 44090045774917, Int.ofNat 35642863423391, Int.negSucc 24317708276143, Int.ofNat 10364010298207, Int.ofNat 5559563904444,
    Int.negSucc 21927543628314, Int.ofNat 36627282093720, Int.negSucc 46925563368542, Int.ofNat 50382295141339, Int.negSucc 45403067210249, Int.ofNat 32423015709474, Int.negSucc 14030547525957, Int.negSucc 5080576600420,
    Int.ofNat 19731978600837, Int.negSucc 25857280168549, Int.ofNat 22480879361114, Int.negSucc 12050383742519, Int.negSucc 346399148458, Int.ofNat 9434221427504, Int.negSucc 12049219539998, Int.ofNat 8500587003408,
    Int.negSucc 1981816419825, Int.negSucc 3530342756233, Int.ofNat 5423533251753, Int.negSucc 3758438523540, Int.ofNat 483320044137, Int.ofNat 1930989268194, Int.negSucc 2350377195645, Int.ofNat 1104363303764,
    Int.ofNat 399659260497, Int.negSucc 1101917983785, Int.ofNat 775175000284, Int.negSucc 5512037097, Int.negSucc 469292537625, Int.ofNat 434928931486, Int.negSucc 44745538300, Int.negSucc 211537168205,
    Int.ofNat 230061770856, Int.negSucc 29168830548, Int.negSucc 116707687677, Int.ofNat 111667140229, Int.negSucc 26177385222, Int.negSucc 79544141558, Int.ofNat 46238566716, Int.negSucc 15904964992,
    Int.negSucc 42089931214, Int.ofNat 32618423481, Int.ofNat 14334596569, Int.negSucc 4159824135, Int.ofNat 28454994257, Int.ofNat 21972990118, Int.negSucc 4835262947, Int.negSucc 10232390635,
    Int.negSucc 12007863286, Int.negSucc 18988363198, Int.negSucc 20999747106, Int.negSucc 9117523276, Int.ofNat 14294077542, Int.ofNat 31034292558, Int.ofNat 26499017205, Int.ofNat 7526603188,
    Int.negSucc 8343940701, Int.negSucc 13929297646, Int.negSucc 11799370295, Int.negSucc 6932320005, Int.negSucc 3216852077, Int.negSucc 1194261247, Int.negSucc 344742658, Int.negSucc 88938695,
    Int.negSucc 13667866, Int.negSucc 2698420, Int.ofNat 1226, Int.negSucc 22195, Int.ofNat 7339, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10764192643861, Int.negSucc 22282094102100, Int.ofNat 24547388551634, Int.negSucc 28035727569576, Int.ofNat 32424537724722, Int.negSucc 37028674690249, Int.ofNat 41078448475485, Int.negSucc 43458422642858,
    Int.ofNat 43135856196374, Int.negSucc 39092940050805, Int.ofNat 30967374815752, Int.negSucc 19089252554929, Int.ofNat 5012243544918, Int.ofNat 8876976094354, Int.negSucc 19555014429859, Int.ofNat 24540500296307,
    Int.negSucc 22612544303225, Int.ofNat 14755019973553, Int.negSucc 3847426230683, Int.negSucc 6103964875984, Int.ofNat 11705696725175, Int.negSucc 11517164317916, Int.ofNat 6685002136529, Int.negSucc 251887976028,
    Int.negSucc 4529728135736, Int.ofNat 5730061446424, Int.negSucc 3704419811052, Int.ofNat 317295187170, Int.ofNat 2140450647624, Int.negSucc 2603275097538, Int.ofNat 1338534950508, Int.ofNat 301748362170,
    Int.negSucc 1197799537336, Int.ofNat 987660004822, Int.negSucc 176356928753, Int.negSucc 455381690659, Int.ofNat 552173246799, Int.negSucc 176613419722, Int.negSucc 170574741996, Int.ofNat 289792680525,
    Int.negSucc 110555340213, Int.negSucc 81867419538, Int.ofNat 142846037676, Int.negSucc 73866630871, Int.negSucc 57371071598, Int.ofNat 61927972017, Int.negSucc 44130237896, Int.negSucc 32461642775,
    Int.ofNat 35939800296, Int.negSucc 4371384073, Int.ofNat 1408316861, Int.ofNat 32955971127, Int.ofNat 15555253021, Int.ofNat 4514729127, Int.ofNat 124603931, Int.negSucc 14417006859,
    Int.negSucc 18298925834, Int.negSucc 17500411924, Int.negSucc 17041545479, Int.negSucc 1048450688, Int.ofNat 23750083856, Int.ofNat 32373462114, Int.ofNat 19281986167, Int.ofNat 33879827,
    Int.negSucc 12278160786, Int.negSucc 14151930005, Int.negSucc 9855635892, Int.negSucc 5222306652, Int.negSucc 2139161587, Int.negSucc 687476022, Int.negSucc 189546411, Int.negSucc 32973758,
    Int.negSucc 6672028, Int.negSucc 91789, Int.negSucc 63132, Int.ofNat 19921, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17755474715409, Int.ofNat 35366172452149, Int.negSucc 34791924205310, Int.ofNat 33693916880144, Int.negSucc 31725643349658, Int.ofNat 28651514574703, Int.negSucc 24095707832648, Int.ofNat 17966153285324,
    Int.negSucc 10254510517340, Int.ofNat 1480298073731, Int.ofNat 7561633818801, Int.negSucc 15522925442791, Int.ofNat 21019655309407, Int.negSucc 22703903493521, Int.ofNat 20026652975027, Int.negSucc 13370971413192,
    Int.ofNat 4418812394298, Int.ofNat 4392699986291, Int.negSucc 10467242303597, Int.ofNat 12147552432147, Int.negSucc 9369324096047, Int.ofNat 3765623998901, Int.ofNat 1997518168087, Int.negSucc 5538358725080,
    Int.ofNat 5706512414208, Int.negSucc 3210443280563, Int.negSucc 180323619882, Int.ofNat 2463483558658, Int.negSucc 2778300468164, Int.ofNat 1427715558338, Int.ofNat 298412517135, Int.negSucc 1302184375198,
    Int.ofNat 1161481174800, Int.negSucc 320898047898, Int.negSucc 434933238489, Int.ofNat 654502555882, Int.negSucc 309890267749, Int.negSucc 109752572632, Int.ofNat 334501217581, Int.negSucc 201347610002,
    Int.negSucc 25618197428, Int.ofNat 161198064593, Int.negSucc 129672932640, Int.negSucc 15492452143, Int.ofNat 69331002809, Int.negSucc 80896671095, Int.negSucc 9267609508, Int.ofNat 36764827063,
    Int.negSucc 30131764691, Int.ofNat 13904791570, Int.ofNat 37837615216, Int.ofNat 1524959080, Int.ofNat 12854898277, Int.ofNat 14533338818, Int.negSucc 15689264265, Int.negSucc 20026396585,
    Int.negSucc 13203227620, Int.negSucc 18421209974, Int.negSucc 12775930396, Int.ofNat 11058968033, Int.ofNat 30344879079, Int.ofNat 28737319841, Int.ofNat 11355646773, Int.negSucc 6973300584,
    Int.negSucc 14718899868, Int.negSucc 12793411355, Int.negSucc 7876849065, Int.negSucc 3597609506, Int.negSucc 1291597069, Int.negSucc 382544828, Int.negSucc 75061228, Int.negSucc 15662096,
    Int.negSucc 448917, Int.negSucc 169859, Int.ofNat 51520, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2218006489405, Int.negSucc 3989786640558, Int.ofNat 2735877402947, Int.negSucc 614729100739, Int.negSucc 2236203214104, Int.ofNat 5769602868638, Int.negSucc 9675023834291, Int.ofNat 13661349827611,
    Int.negSucc 17140676787337, Int.ofNat 19563265720623, Int.negSucc 20219490284361, Int.ofNat 18675512631513, Int.negSucc 14706805424132, Int.ofNat 8721872554309, Int.negSucc 1619388349064, Int.negSucc 5132697854710,
    Int.ofNat 9993144674995, Int.negSucc 11732865452090, Int.ofNat 10008964880387, Int.negSucc 5590169092856, Int.ofNat 158153382527, Int.ofNat 4236797953835, Int.negSucc 6134268611128, Int.ofNat 5133421839690,
    Int.negSucc 2232225194408, Int.negSucc 965169387872, Int.ofNat 2835370781997, Int.negSucc 2826142059983, Int.ofNat 1334757732005, Int.ofNat 414635268352, Int.negSucc 1419796131199, Int.ofNat 1280481935584,
    Int.negSucc 408827634746, Int.negSucc 426343378692, Int.ofNat 734699876013, Int.negSucc 421819797685, Int.negSucc 48517839679, Int.ofNat 361019229233, Int.negSucc 280876112392, Int.ofNat 36445209108,
    Int.ofNat 165935455837, Int.negSucc 177855246647, Int.ofNat 30730712730, Int.ofNat 66386983344, Int.negSucc 112544957508, Int.ofNat 17373531816, Int.ofNat 33215008518, Int.negSucc 51191599538,
    Int.ofNat 25603845094, Int.ofNat 37611007858, Int.negSucc 8866879016, Int.ofNat 19852560212, Int.ofNat 23595829692, Int.negSucc 12893302843, Int.negSucc 18677698548, Int.negSucc 12601031772,
    Int.negSucc 17756678587, Int.negSucc 17217514906, Int.negSucc 1566389209, Int.ofNat 20790493852, Int.ofNat 32429990062, Int.ofNat 22969239145, Int.ofNat 1965073739, Int.negSucc 12323280853,
    Int.negSucc 14928609576, Int.negSucc 10981135188, Int.negSucc 5670591800, Int.negSucc 2285314280, Int.negSucc 731442144, Int.negSucc 161484673, Int.negSucc 34950297, Int.negSucc 1553676,
    Int.negSucc 433276, Int.ofNat 127084, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 8197223940087, Int.negSucc 16478741897265, Int.ofNat 16772801786408, Int.negSucc 17121893232616, Int.ofNat 17452336629742, Int.negSucc 17501588954719, Int.ofNat 17101168692990, Int.negSucc 15940215235649,
    Int.ofNat 13868460896394, Int.negSucc 10715223937324, Int.ofNat 6598340835846, Int.negSucc 1770550742424, Int.negSucc 3158366216686, Int.ofNat 7451221485378, Int.negSucc 10244060445701, Int.ofNat 10900472066412,
    Int.negSucc 9190557367115, Int.ofNat 5516506608026, Int.negSucc 909355391040, Int.negSucc 3281313872694, Int.ofNat 5747570293098, Int.negSucc 5879722946043, Int.ofNat 3856628249923, Int.negSucc 818180607209,
    Int.negSucc 1909547668413, Int.ofNat 3142580603987, Int.negSucc 2681931411781, Int.ofNat 1037996872481, Int.ofNat 658378250935, Int.negSucc 1552989533376, Int.ofNat 1341410108137, Int.negSucc 429950756393,
    Int.negSucc 445025307949, Int.ofNat 799070861641, Int.negSucc 509773216730, Int.ofNat 8462927174, Int.ofNat 371007766908, Int.negSucc 343280131107, Int.ofNat 101575621457, Int.ofNat 150833378033,
    Int.negSucc 210703744002, Int.ofNat 78060547785, Int.ofNat 46531115505, Int.negSucc 128157864490, Int.ofNat 45751416026, Int.ofNat 16656861452, Int.negSucc 60132437593, Int.ofNat 37439087446,
    Int.ofNat 25594657331, Int.negSucc 10362317794, Int.ofNat 29567101756, Int.ofNat 20791269748, Int.negSucc 8082305420, Int.negSucc 9200772935, Int.negSucc 15273622014, Int.negSucc 19995686191,
    Int.negSucc 15552207877, Int.negSucc 9397424895, Int.ofNat 7458938203, Int.ofNat 28853711822, Int.ofNat 31371507071, Int.ofNat 13132279544, Int.negSucc 6246289708, Int.negSucc 15199627502,
    Int.negSucc 14034615939, Int.negSucc 8353805523, Int.negSucc 3805157963, Int.negSucc 1325272074, Int.negSucc 328736761, Int.negSucc 74227793, Int.negSucc 4551754, Int.negSucc 1049760,
    Int.ofNat 299263, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4743647475262, Int.ofNat 9336739338647, Int.negSucc 8814982524764, Int.ofNat 7955158118166, Int.negSucc 6664183130519, Int.ofNat 4972074294377, Int.negSucc 2825610110179, Int.ofNat 332154651579,
    Int.ofNat 2421625503311, Int.negSucc 5161030813744, Int.ofNat 7597964974434, Int.negSucc 9312388153095, Int.ofNat 9946989535409, Int.negSucc 9218282986553, Int.ofNat 7093336279057, Int.negSucc 3861368513305,
    Int.ofNat 122771433402, Int.ofNat 3246520359836, Int.negSucc 5440432314767, Int.ofNat 5846813140449, Int.negSucc 4505665407608, Int.ofNat 1921490268567, Int.ofNat 821603750544, Int.negSucc 2770343356593,
    Int.ofNat 3206642519154, Int.negSucc 2256624641982, Int.ofNat 518499985321, Int.ofNat 1014597491745, Int.negSucc 1683322113637, Int.ofNat 1323045028741, Int.negSucc 361604400289, Int.negSucc 515084387648,
    Int.ofNat 864958659469, Int.negSucc 571489732686, Int.ofNat 46176489334, Int.ofNat 383341002146, Int.negSucc 399481155330, Int.ofNat 165843842268, Int.ofNat 124905409991, Int.negSucc 236270958754,
    Int.ofNat 130258075640, Int.ofNat 13394662124, Int.negSucc 133043352208, Int.ofNat 78494251738, Int.negSucc 13772588674, Int.negSucc 60654849367, Int.ofNat 54272434801, Int.ofNat 3467315180,
    Int.negSucc 7484413408, Int.ofNat 43448911971, Int.ofNat 9309933634, Int.negSucc 4679420565, Int.ofNat 6607777615, Int.negSucc 17565215520, Int.negSucc 25527859416, Int.negSucc 12296519158,
    Int.negSucc 11635410316, Int.negSucc 4397852581, Int.ofNat 19621634853, Int.ofNat 33656871262, Int.ofNat 23845946964, Int.ofNat 3240922337, Int.negSucc 12589901593, Int.negSucc 16221164493,
    Int.negSucc 11453885766, Int.negSucc 5954392613, Int.negSucc 2275370310, Int.negSucc 633825004, Int.negSucc 150194371, Int.negSucc 11934163, Int.negSucc 2419699, Int.ofNat 673343,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2325487838244, Int.ofNat 4782325692553, Int.negSucc 5132064731990, Int.ofNat 5705806064370, Int.negSucc 6418537802344, Int.ofNat 7220994949992, Int.negSucc 7974025458451, Int.ofNat 8559275535270,
    Int.negSucc 8793038340872, Int.ofNat 8522608168284, Int.negSucc 7605242472556, Int.ofNat 5981796991702, Int.negSucc 3722618282532, Int.ofNat 1031320732744, Int.ofNat 1690490647780, Int.negSucc 3993564562733,
    Int.ofNat 5352646654280, Int.negSucc 5488271332104, Int.ofNat 4299904006253, Int.negSucc 2184255524328, Int.negSucc 289193862656, Int.ofNat 2269296550592, Int.negSucc 3218086418641, Int.ofNat 2839491748392,
    Int.negSucc 1504663971816, Int.negSucc 179593829693, Int.ofNat 1403380033745, Int.negSucc 1740237191113, Int.ofNat 1182409442159, Int.negSucc 181661713518, Int.negSucc 639521558466, Int.ofNat 924442861455,
    Int.negSucc 588127588796, Int.ofNat 39799671491, Int.ofNat 412732493942, Int.negSucc 449502141966, Int.ofNat 213667242487, Int.ofNat 108023545370, Int.negSucc 260900228595, Int.ofNat 179993912635,
    Int.negSucc 19209529500, Int.negSucc 137042236647, Int.ofNat 110796020119, Int.negSucc 46520126457, Int.negSucc 58516701293, Int.ofNat 73154827879, Int.negSucc 19789807344, Int.negSucc 5351591027,
    Int.ofNat 56131472677, Int.negSucc 2033822384, Int.negSucc 2021752742, Int.ofNat 20636879406, Int.negSucc 17399452414, Int.negSucc 29350416362, Int.negSucc 11303213640, Int.negSucc 11869160483,
    Int.negSucc 11010962509, Int.ofNat 8942299873, Int.ofNat 29023428778, Int.ofNat 30985914864, Int.ofNat 14597105768, Int.negSucc 6565150386, Int.negSucc 16530025192, Int.negSucc 14521006959,
    Int.negSucc 8739172167, Int.negSucc 3700813902, Int.negSucc 1158200127, Int.negSucc 289820466, Int.negSucc 28710103, Int.negSucc 5313461, Int.ofNat 1448708, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3641712795439, Int.negSucc 7248447569395, Int.ofNat 7145490972747, Int.negSucc 6939533461001, Int.ofNat 6599923460446, Int.negSucc 6072055872905, Int.ofNat 5309982693792, Int.negSucc 4275037726920,
    Int.ofNat 2949963148720, Int.negSucc 1374894200794, Int.negSucc 375634321126, Int.ofNat 2122594349326, Int.negSucc 3676700376591, Int.ofNat 4750995332058, Int.negSucc 5159052114267, Int.ofNat 4707160460275,
    Int.negSucc 3474325899708, Int.ofNat 1611974028060, Int.ofNat 397526190815, Int.negSucc 2129502280691, Int.ofNat 3044298284246, Int.negSucc 2991273342288, Int.ofNat 1978961869920, Int.negSucc 502318919394,
    Int.negSucc 916116026004, Int.ofNat 1695988956176, Int.negSucc 1641557974450, Int.ofNat 896821263777, Int.ofNat 93377512983, Int.negSucc 788717901279, Int.ofNat 949111226301, Int.negSucc 545322945797,
    Int.negSucc 15922893744, Int.ofNat 455329137813, Int.negSucc 481358043584, Int.ofNat 234782401853, Int.ofNat 106567422997, Int.negSucc 280851493603, Int.ofNat 215046765874, Int.negSucc 44137653123,
    Int.negSucc 138910272781, Int.ofNat 133974240350, Int.negSucc 72273477671, Int.negSucc 52196528535, Int.ofNat 84492168792, Int.negSucc 38644326030, Int.negSucc 1196617104, Int.ofNat 60747901272,
    Int.negSucc 8947624591, Int.ofNat 4550135249, Int.ofNat 25966146563, Int.negSucc 16773823970, Int.negSucc 25650090592, Int.negSucc 12792402809, Int.negSucc 15045633728, Int.negSucc 12154187396,
    Int.ofNat 1344030795, Int.ofNat 19392758447, Int.ofNat 32355035446, Int.ofNat 25257832326, Int.ofNat 2493720777, Int.negSucc 14035364738, Int.negSucc 16842323506, Int.negSucc 11994509443,
    Int.negSucc 5698650521, Int.negSucc 2006668603, Int.negSucc 533798847, Int.negSucc 64235106, Int.negSucc 11129087, Int.ofNat 2982634, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 304053705799, Int.ofNat 525927516331, Int.negSucc 294658143432, Int.negSucc 97516277966, Int.ofNat 624962205933, Int.negSucc 1288666932937, Int.ofNat 2033033832518, Int.negSucc 2831836192305,
    Int.ofNat 3578016992466, Int.negSucc 4210666806889, Int.ofNat 4574638720719, Int.negSucc 4608801849443, Int.ofNat 4172464865531, Int.negSucc 3301962805558, Int.ofNat 1985788317179, Int.negSucc 462007407074,
    Int.negSucc 1097258196917, Int.ofNat 2301931933434, Int.negSucc 2963644802576, Int.ofNat 2836458090997, Int.negSucc 2041984541766, Int.ofNat 753223720339, Int.ofNat 552682768872, Int.negSucc 1501570232635,
    Int.ofNat 1764313716830, Int.negSucc 1338225746274, Int.ofNat 476081537623, Int.ofNat 420711185939, Int.negSucc 924519440941, Int.ofNat 919159515081, Int.negSucc 441448206006, Int.negSucc 111293655317,
    Int.ofNat 506199268829, Int.negSucc 493906552458, Int.ofNat 231836369841, Int.ofNat 116089701154, Int.negSucc 296950017905, Int.ofNat 237003470372, Int.negSucc 64285785082, Int.negSucc 134361452521,
    Int.ofNat 148704699888, Int.negSucc 94472845084, Int.negSucc 38424284027, Int.ofNat 85478641399, Int.negSucc 55937077320, Int.ofNat 10992998054, Int.ofNat 57144643668, Int.negSucc 15262688370,
    Int.ofNat 17727325284, Int.ofNat 23351471126, Int.negSucc 19068553127, Int.negSucc 13653984380, Int.negSucc 14107922641, Int.negSucc 23124430458, Int.negSucc 10676972683, Int.negSucc 1108361150,
    Int.ofNat 8553672132, Int.ofNat 27915391999, Int.ofNat 32472475674, Int.ofNat 13095530285, Int.negSucc 8279672170, Int.negSucc 17539566850, Int.negSucc 15327159348, Int.negSucc 8298925861,
    Int.negSucc 3297084895, Int.negSucc 939203488, Int.negSucc 134765691, Int.negSucc 22256899, Int.ofNat 5880051, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1955427149339, Int.ofNat 3915796512468, Int.negSucc 3974085967632, Int.ofNat 4022674717444, Int.negSucc 4088160607503, Int.ofNat 4085738833504, Int.negSucc 4030184202692, Int.ofNat 3819461484315,
    Int.negSucc 3472573791039, Int.ofNat 2892235215554, Int.negSucc 2137154101437, Int.ofNat 1157131506128, Int.negSucc 95227021601, Int.negSucc 1016258927329, Int.ofNat 1944790509423, Int.negSucc 2610532010489,
    Int.ofNat 2789917507961, Int.negSucc 2496660609923, Int.ofNat 1692590184772, Int.negSucc 619074799878, Int.negSucc 521905427074, Int.ofNat 1371525793038, Int.negSucc 1737394857669, Int.ofNat 1508208131763,
    Int.negSucc 819001474453, Int.negSucc 38563802356, Int.ofNat 743777635145, Int.negSucc 998735618243, Int.ofNat 812244130596, Int.negSucc 269932855901, Int.negSucc 244006753436, Int.ofNat 563052167342,
    Int.negSucc 489453074854, Int.ofNat 201877108517, Int.ofNat 142810797017, Int.negSucc 318684597921, Int.ofNat 254469600489, Int.negSucc 77483465301, Int.negSucc 131363245288, Int.ofNat 163707676896,
    Int.negSucc 118532430839, Int.negSucc 22207867582, Int.ofNat 84765846897, Int.negSucc 75310212021, Int.ofNat 29749046670, Int.ofNat 51753169487, Int.negSucc 25785952235, Int.ofNat 34021231918,
    Int.ofNat 19414853147, Int.negSucc 24393919120, Int.ofNat 1128617603, Int.negSucc 13294896169, Int.negSucc 33076970085, Int.negSucc 9820338113, Int.negSucc 184950826, Int.ofNat 153785124,
    Int.ofNat 20109307320, Int.ofNat 34443699464, Int.ofNat 22890085592, Int.ofNat 383569972, Int.negSucc 15787289520, Int.negSucc 18113120917, Int.negSucc 11411434566, Int.negSucc 5137262981,
    Int.negSucc 1579857850, Int.negSucc 266574903, Int.negSucc 42539909, Int.ofNat 11106763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1044940703313, Int.negSucc 2070395599936, Int.ofNat 1945338291273, Int.negSucc 1775765818840, Int.ofNat 1489587145447, Int.negSucc 1149339576689, Int.ofNat 684956837834, Int.negSucc 174391654830,
    Int.negSucc 436154783197, Int.ofNat 1036393631621, Int.negSucc 1650708243723, Int.ofNat 2130946821222, Int.negSucc 2479797650745, Int.ofNat 2541213529728, Int.negSucc 2345478464595, Int.ofNat 1802898260427,
    Int.negSucc 1044939720878, Int.ofNat 115156602049, Int.ofNat 744439886600, Int.negSucc 1405165396227, Int.ofNat 1660700147446, Int.negSucc 1484586962140, Int.ofNat 917954974528, Int.negSucc 150965468977,
    Int.negSucc 543645687801, Int.ofNat 968226207958, Int.negSucc 944782394135, Int.ofNat 597034459714, Int.negSucc 31236183945, Int.negSucc 400661405143, Int.ofNat 604588771041, Int.negSucc 450613884411,
    Int.ofNat 132351211336, Int.ofNat 196615951580, Int.negSucc 346199411001, Int.ofNat 261999871236, Int.negSucc 72695946448, Int.negSucc 142537530652, Int.ofNat 181268728771, Int.negSucc 138559656306,
    Int.negSucc 13390377801, Int.ofNat 90387802287, Int.negSucc 93549014829, Int.ofNat 45718227817, Int.ofNat 49292657989, Int.negSucc 38348269102, Int.ofNat 47108703745, Int.ofNat 18655990794,
    Int.negSucc 28724322393, Int.ofNat 11831592942, Int.negSucc 11699585581, Int.negSucc 39215074242, Int.negSucc 10516281737, Int.negSucc 247816279, Int.negSucc 4249153570, Int.ofNat 12842836839,
    Int.ofNat 31196397485, Int.ofNat 29405287795, Int.ofNat 10679148274, Int.negSucc 11116062086, Int.negSucc 19583706100, Int.negSucc 14779508425, Int.negSucc 7588612221, Int.negSucc 2542640242,
    Int.negSucc 499058347, Int.negSucc 77770205, Int.ofNat 20112248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 677911704522, Int.negSucc 1401401952370, Int.ofNat 1455006018602, Int.negSucc 1592736315869, Int.ofNat 1722447358487, Int.negSucc 1912274807490, Int.ofNat 2057390188947, Int.negSucc 2216465681837,
    Int.ofNat 2271658046652, Int.negSucc 2276211460159, Int.ofNat 2110576948516, Int.negSucc 1839445528153, Int.ofNat 1370230996944, Int.negSucc 807198387479, Int.ofNat 119762541446, Int.ofNat 534267852164,
    Int.negSucc 1120060609097, Int.ofNat 1471410077745, Int.negSucc 1554353880583, Int.ofNat 1307407010847, Int.negSucc 796381102566, Int.ofNat 146256416223, Int.ofNat 485142137922, Int.negSucc 883277676896,
    Int.ofNat 987486504019, Int.negSucc 720387100648, Int.ofNat 278385276386, Int.ofNat 235796516633, Int.negSucc 533654815153, Int.ofNat 593755009817, Int.negSucc 355399925640, Int.ofNat 23232641612,
    Int.ofNat 266884404076, Int.negSucc 364462816242, Int.ofNat 244662796531, Int.negSucc 44984709644, Int.negSucc 166832190395, Int.ofNat 194345100198, Int.negSucc 144338332337, Int.negSucc 14909397167,
    Int.ofNat 99462428949, Int.negSucc 104811169723, Int.ofNat 52895391887, Int.ofNat 47943699971, Int.negSucc 46033226039, Int.ofNat 54773677175, Int.ofNat 18702517763, Int.negSucc 28200830770,
    Int.ofNat 16510314291, Int.negSucc 12758525505, Int.negSucc 38065453823, Int.negSucc 10974047618, Int.negSucc 5037704247, Int.negSucc 5743543012, Int.ofNat 9491006138, Int.ofNat 24620219579,
    Int.ofNat 31044662386, Int.ofNat 20671966801, Int.negSucc 3704471612, Int.negSucc 19008851631, Int.negSucc 17962510244, Int.negSucc 10621713120, Int.negSucc 3918227744, Int.negSucc 886733317,
    Int.negSucc 136092175, Int.ofNat 34931799, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 948673241727, Int.ofNat 1866011979096, Int.negSucc 1859790014652, Int.ofNat 1784598947754, Int.negSucc 1721962996863, Int.ofNat 1573952431644, Int.negSucc 1418377864651, Int.ofNat 1160047558466,
    Int.negSucc 879233562658, Int.ofNat 495760089012, Int.negSucc 101528764129, Int.negSucc 353398519284, Int.ofNat 760557150848, Int.negSucc 1133149189534, Int.ofNat 1361048404924, Int.negSucc 1440101102508,
    Int.ofNat 1304991375135, Int.negSucc 980248519899, Int.ofNat 501826362389, Int.ofNat 48381254730, Int.negSucc 534055263248, Int.ofNat 873032806178, Int.negSucc 933553315506, Int.ofNat 762892084800,
    Int.negSucc 353228870585, Int.negSucc 78194783338, Int.ofNat 463427272556, Int.negSucc 588623374591, Int.ofNat 507648216360, Int.negSucc 207255515171, Int.negSucc 106322605457, Int.ofNat 328514785821,
    Int.negSucc 360246092048, Int.ofNat 199463836089, Int.negSucc 1041725479, Int.negSucc 192847768142, Int.ofNat 198753303430, Int.negSucc 136083736546, Int.negSucc 22150882702, Int.ofNat 105432892328,
    Int.negSucc 109510610945, Int.ofNat 55221566561, Int.ofNat 44450500477, Int.negSucc 46652028892, Int.ofNat 60591719382, Int.ofNat 14378410878, Int.negSucc 23680259767, Int.ofNat 19314008675,
    Int.negSucc 18211669160, Int.negSucc 31500034601, Int.negSucc 8852465561, Int.negSucc 14773330141, Int.negSucc 6805379712, Int.ofNat 11015618009, Int.ofNat 17536087040, Int.ofNat 27896977639,
    Int.ofNat 28383909816, Int.ofNat 5473448865, Int.negSucc 15942202847, Int.negSucc 20368507552, Int.negSucc 14076184942, Int.negSucc 5785837968, Int.negSucc 1498539770, Int.negSucc 228107746,
    Int.ofNat 58219666, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14888201823, Int.negSucc 29055147313, Int.negSucc 44185724466, Int.ofNat 118125132530, Int.negSucc 260744959729, Int.ofNat 399396779809, Int.negSucc 594167279474, Int.ofNat 770108672651,
    Int.negSucc 973528901869, Int.ofNat 1127179305835, Int.negSucc 1260442283472, Int.ofNat 1300570390026, Int.negSucc 1265489315867, Int.ofNat 1105805878567, Int.negSucc 844572279892, Int.ofNat 483159352299,
    Int.negSucc 65906676421, Int.negSucc 341003026135, Int.ofNat 685020989055, Int.negSucc 865517592032, Int.ofNat 882723858810, Int.negSucc 672388923715, Int.ofNat 353102013638, Int.ofNat 67316428173,
    Int.negSucc 381876967208, Int.ofNat 587516099397, Int.negSucc 537231882023, Int.ofNat 345733433067, Int.negSucc 28306894844, Int.negSucc 234103221295, Int.ofNat 365069195822, Int.negSucc 328930171231,
    Int.ofNat 133746821913, Int.ofNat 53384994478, Int.negSucc 216512763190, Int.ofNat 197142549225, Int.negSucc 121007605011, Int.negSucc 33792613509, Int.ofNat 110410512924, Int.negSucc 113192200394,
    Int.ofNat 58709369255, Int.ofNat 41156484537, Int.negSucc 46345370209, Int.ofNat 68279130958, Int.ofNat 5435602666, Int.negSucc 20068400152, Int.ofNat 25346442313, Int.negSucc 25860795822,
    Int.negSucc 25180842570, Int.negSucc 3919792672, Int.negSucc 25840472990, Int.negSucc 9161183804, Int.ofNat 15407279287, Int.ofNat 12240025180, Int.ofNat 21890186330, Int.ofNat 32544254620,
    Int.ofNat 14760752104, Int.negSucc 10445978675, Int.negSucc 21348487967, Int.negSucc 17642825385, Int.negSucc 8193352795, Int.negSucc 2412659199, Int.negSucc 366426459, Int.ofNat 93151466,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 565581847028, Int.negSucc 1148041923451, Int.ofNat 1142633493970, Int.negSucc 1166340563071, Int.ofNat 1160778085716, Int.negSucc 1170502610258, Int.ofNat 1137781178011, Int.negSucc 1098892562141,
    Int.ofNat 1002172796491, Int.negSucc 876505664177, Int.ofNat 686014449099, Int.negSucc 456198498952, Int.ofNat 180411995243, Int.ofNat 115206115179, Int.negSucc 397636681537, Int.ofNat 645522809624,
    Int.negSucc 791698130822, Int.ofNat 844842610622, Int.negSucc 732717982643, Int.ofNat 532049917073, Int.negSucc 199519495838, Int.negSucc 109490498418, Int.ofNat 415402110850, Int.negSucc 545809143904,
    Int.ofNat 559717864559, Int.negSucc 373110656972, Int.ofNat 122829544630, Int.ofNat 156975496746, Int.negSucc 336263738441, Int.ofNat 364634914462, Int.negSucc 263048065540, Int.ofNat 47820963787,
    Int.ofNat 117399300123, Int.negSucc 239654649728, Int.ofNat 187712208779, Int.negSucc 97740090696, Int.negSucc 55001270914, Int.ofNat 121899860785, Int.negSucc 116784836465, Int.ofNat 60677812592,
    Int.ofNat 44352525305, Int.negSucc 51912324579, Int.ofNat 76216998929, Int.negSucc 1770985504, Int.negSucc 21113681040, Int.ofNat 34768223281, Int.negSucc 31428364840, Int.negSucc 23640301411,
    Int.ofNat 1391455297, Int.negSucc 33455002889, Int.negSucc 12433385465, Int.ofNat 18947961806, Int.ofNat 9376939736, Int.ofNat 16081093195, Int.ofNat 33121178368, Int.ofNat 22220739884,
    Int.negSucc 3191240983, Int.negSucc 20343807006, Int.negSucc 20886184115, Int.negSucc 11136391841, Int.negSucc 3705490832, Int.negSucc 564415368, Int.ofNat 143135179, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 267667697023, Int.ofNat 519715026909, Int.negSucc 496424388023, Int.ofNat 441680654867, Int.negSucc 375511576783, Int.ofNat 278699857492, Int.negSucc 165708358348, Int.ofNat 28245178816,
    Int.ofNat 125747481460, Int.negSucc 286259852308, Int.ofNat 452899650522, Int.negSucc 591428431356, Int.ofNat 712974002182, Int.negSucc 759427246345, Int.ofNat 763952578746, Int.negSucc 655665771864,
    Int.ofNat 506048848630, Int.negSucc 250020451317, Int.ofNat 6750419729, Int.ofNat 273742678403, Int.negSucc 444866465276, Int.ofNat 560456060919, Int.negSucc 503739216370, Int.ofNat 367601055818,
    Int.negSucc 118406127893, Int.negSucc 117583800950, Int.ofNat 308073459623, Int.negSucc 377051056232, Int.ofNat 306172516646, Int.negSucc 154844769500, Int.negSucc 58741273310, Int.ofNat 181000482002,
    Int.negSucc 252299968783, Int.ofNat 159566258115, Int.negSucc 56659984853, Int.negSucc 87007222497, Int.ofNat 138500063899, Int.negSucc 113396983850, Int.ofNat 52188373326, Int.ofNat 56200335993,
    Int.negSucc 61839479521, Int.ofNat 79216785123, Int.negSucc 945596352, Int.negSucc 25764245539, Int.ofNat 42533837939, Int.negSucc 32615941833, Int.negSucc 26541591495, Int.ofNat 4118213636,
    Int.negSucc 35292134477, Int.negSucc 14635301313, Int.ofNat 18613883645, Int.ofNat 7857800226, Int.ofNat 13316748475, Int.ofNat 31331503633, Int.ofNat 26234242877, Int.ofNat 4645739625,
    Int.negSucc 17054897955, Int.negSucc 23317357146, Int.negSucc 14541662152, Int.negSucc 5434683163, Int.negSucc 834019642, Int.ofNat 211294789, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 236779256366, Int.ofNat 485533963736, Int.negSucc 497006139616, Int.ofNat 531467899970, Int.negSucc 559905052028, Int.ofNat 607887991108, Int.negSucc 638010057934, Int.ofNat 680701404457,
    Int.negSucc 687148405959, Int.ofNat 696067182368, Int.negSucc 646809855287, Int.ofNat 591579491969, Int.negSucc 461747879478, Int.ofNat 329905518616, Int.negSucc 126983729499, Int.negSucc 49270969266,
    Int.ofNat 262627965682, Int.negSucc 396195540450, Int.ofNat 513390212919, Int.negSucc 502473773426, Int.ofNat 443682418021, Int.negSucc 265126681808, Int.ofNat 73394036797, Int.ofNat 148323697800,
    Int.negSucc 298231963657, Int.ofNat 366096472720, Int.negSucc 325669140475, Int.ofNat 179520500973, Int.negSucc 17489123412, Int.negSucc 164774025922, Int.ofNat 220356373206, Int.negSucc 233665838110,
    Int.ofNat 105645903158, Int.ofNat 2375860808, Int.negSucc 120103399752, Int.ofNat 147432237531, Int.negSucc 96617592290, Int.ofNat 30400431861, Int.ofNat 71757779374, Int.negSucc 67960715915,
    Int.ofNat 74814577524, Int.ofNat 7241381616, Int.negSucc 30215404620, Int.ofNat 43959303319, Int.negSucc 31015713511, Int.negSucc 29622477947, Int.ofNat 3536915234, Int.negSucc 33181252691,
    Int.negSucc 14071365680, Int.ofNat 14098185878, Int.ofNat 5876618303, Int.ofNat 14892691223, Int.ofNat 29069419333, Int.ofNat 26081756961, Int.ofNat 11694749561, Int.negSucc 11581315850,
    Int.negSucc 24509924504, Int.negSucc 18260328413, Int.negSucc 7618153430, Int.negSucc 1182759571, Int.ofNat 299743771, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 275461970760, Int.negSucc 534741817075, Int.ofNat 538006997932, Int.negSucc 506832136991, Int.ofNat 493599213828, Int.negSucc 440288762174, Int.ofNat 403000726981, Int.negSucc 318503129084,
    Int.ofNat 250349771253, Int.negSucc 130429823210, Int.ofNat 33821316113, Int.ofNat 110876457821, Int.negSucc 214139375625, Int.ofNat 349372347506, Int.negSucc 414197518042, Int.ofNat 485832648248,
    Int.negSucc 459183637897, Int.ofNat 421239294566, Int.negSucc 282939388923, Int.ofNat 144857950976, Int.ofNat 48060680284, Int.negSucc 195128360501, Int.ofNat 315785078965, Int.negSucc 349974407817,
    Int.ofNat 298794153951, Int.negSucc 189692141888, Int.ofNat 14512781249, Int.ofNat 111080278901, Int.negSucc 232623157940, Int.ofNat 215138935357, Int.negSucc 175300078234, Int.ofNat 33731272221,
    Int.ofNat 63254648434, Int.negSucc 141307867754, Int.ofNat 138551234465, Int.negSucc 67791454055, Int.ofNat 3038573274, Int.ofNat 84907869962, Int.negSucc 65384879790, Int.ofNat 65566713148,
    Int.ofNat 16468099568, Int.negSucc 32834630912, Int.ofNat 39846406930, Int.negSucc 29863782266, Int.negSucc 29358479620, Int.ofNat 1856987336, Int.negSucc 31448400566, Int.negSucc 11019461603,
    Int.ofNat 8085834577, Int.ofNat 2336245438, Int.ofNat 19913139981, Int.ofNat 28014960401, Int.ofNat 22266643902, Int.ofNat 16815266755, Int.negSucc 4480816552, Int.negSucc 24231372784,
    Int.negSucc 22075600681, Int.negSucc 10213369035, Int.negSucc 1610332403, Int.ofNat 408741506, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38767449490, Int.negSucc 62436553317, Int.ofNat 98064745405, Int.negSucc 102489742323, Int.ofNat 157748947479, Int.negSucc 178332519010, Int.ofNat 248800172759, Int.negSucc 277534991726,
    Int.ofNat 352261869296, Int.negSucc 373735208679, Int.ofNat 432980303154, Int.negSucc 424227839047, Int.ofNat 441934670942, Int.negSucc 379495313854, Int.ofNat 334922428373, Int.negSucc 211839964079,
    Int.ofNat 109794775314, Int.ofNat 43721895076, Int.negSucc 157114746377, Int.ofNat 270019796263, Int.negSucc 320916996960, Int.ofNat 318692118024, Int.negSucc 261791706417, Int.ofNat 137138267081,
    Int.negSucc 18048347406, Int.negSucc 132064856239, Int.ofNat 191459406023, Int.negSucc 238852036718, Int.ofNat 163522034759, Int.negSucc 91164005916, Int.negSucc 39988169478, Int.ofNat 108473281823,
    Int.negSucc 144346444853, Int.ofNat 114050681594, Int.negSucc 32397582919, Int.negSucc 21031893593, Int.ofNat 94171711139, Int.negSucc 57291931664, Int.ofNat 54614649125, Int.ofNat 22587762597,
    Int.negSucc 35812292387, Int.ofNat 35368722198, Int.negSucc 30161463356, Int.negSucc 26774603295, Int.ofNat 2129758759, Int.negSucc 33214814392, Int.negSucc 7759405374, Int.ofNat 4539799936,
    Int.negSucc 2295618435, Int.ofNat 25735197490, Int.ofNat 28885054332, Int.ofNat 16413013885, Int.ofNat 19464599272, Int.ofNat 3286786646, Int.negSucc 22546812299, Int.negSucc 25725313527,
    Int.negSucc 13102960489, Int.negSucc 2105570963, Int.ofNat 535905530, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 191627996096, Int.ofNat 409785964107, Int.negSucc 384300866882, Int.ofNat 410863837601, Int.negSucc 383230288778, Int.ofNat 404546581328, Int.negSucc 367800897322, Int.ofNat 374884364975,
    Int.negSucc 319833596295, Int.ofNat 302318608414, Int.negSucc 221536568510, Int.ofNat 173100593339, Int.negSucc 68134606863, Int.negSucc 5237102103, Int.ofNat 115614514946, Int.negSucc 188957621429,
    Int.ofNat 266730791113, Int.negSucc 300442880061, Int.ofNat 302855694697, Int.negSucc 266304183565, Int.ofNat 179070166154, Int.negSucc 85672769978, Int.negSucc 46586317650, Int.ofNat 126790899983,
    Int.negSucc 214728091265, Int.ofNat 202008547565, Int.negSucc 186654648623, Int.ofNat 78081047193, Int.negSucc 2208661406, Int.negSucc 101325018861, Int.ofNat 131744975978, Int.negSucc 128034653167,
    Int.ofNat 80759984892, Int.ofNat 6855078012, Int.negSucc 40747489164, Int.ofNat 100278383592, Int.negSucc 48457717171, Int.ofNat 40983642962, Int.ofNat 28161795996, Int.negSucc 41610872014,
    Int.ofNat 33871118546, Int.negSucc 29395276656, Int.negSucc 26636557136, Int.ofNat 5350878561, Int.negSucc 37662498687, Int.negSucc 6922837015, Int.ofNat 6106683522, Int.negSucc 6265953966,
    Int.ofNat 29306645559, Int.ofNat 31227663576, Int.ofNat 10739120531, Int.ofNat 19843515872, Int.ofNat 10530710105, Int.negSucc 19850604513, Int.negSucc 28935937060, Int.negSucc 16093001773,
    Int.negSucc 2644706385, Int.ofNat 675706973, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 78966863680, Int.negSucc 133275230396, Int.ofNat 145044821416, Int.negSucc 107793436146, Int.ofNat 105540137075, Int.negSucc 55584677011, Int.ofNat 38285520880, Int.ofNat 23107056130,
    Int.negSucc 54075522885, Int.ofNat 121359343834, Int.negSucc 159125121233, Int.ofNat 219569908123, Int.negSucc 249673910118, Int.ofNat 283145438159, Int.negSucc 285896332314, Int.ofNat 271139430159,
    Int.negSucc 231807700716, Int.ofNat 160878592989, Int.negSucc 86128553041, Int.negSucc 19492103206, Int.ofNat 91101633740, Int.negSucc 179852670031, Int.ofNat 192776638640, Int.negSucc 213642431070,
    Int.ofNat 141153336748, Int.negSucc 92750579647, Int.negSucc 20986361772, Int.ofNat 75488886822, Int.negSucc 137089954079, Int.ofNat 131224617397, Int.negSucc 90312706971, Int.ofNat 39806885795,
    Int.ofNat 48326033887, Int.negSucc 58192869255, Int.ofNat 100007104958, Int.negSucc 36943808719, Int.ofNat 21283299820, Int.ofNat 37920642402, Int.negSucc 48667565532, Int.ofNat 32453427612,
    Int.negSucc 24178017384, Int.negSucc 32706757091, Int.ofNat 9449257930, Int.negSucc 40504152477, Int.negSucc 9542309607, Int.ofNat 12362973517, Int.negSucc 7695184439, Int.ofNat 28711155916,
    Int.ofNat 33847873334, Int.ofNat 7290495131, Int.ofNat 18740326741, Int.ofNat 16076141196, Int.negSucc 16799428550, Int.negSucc 31460787079, Int.negSucc 18928350612, Int.negSucc 3191822649,
    Int.ofNat 819474414, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105512983698, Int.negSucc 198995985688, Int.ofNat 217814106579, Int.negSucc 212660115218, Int.ofNat 235887373889, Int.negSucc 235346097988, Int.ofNat 257952583181, Int.negSucc 257071296775,
    Int.ofNat 271045957850, Int.negSucc 262305615325, Int.ofNat 257397751546, Int.negSucc 232551737425, Int.ofNat 199446222643, Int.negSucc 154219322147, Int.ofNat 90759112706, Int.negSucc 31824238866,
    Int.negSucc 49860665256, Int.ofNat 100048880903, Int.negSucc 171896280569, Int.ofNat 180583760081, Int.negSucc 210379602016, Int.ofNat 155818541176, Int.negSucc 132171456918, Int.ofNat 31307972959,
    Int.ofNat 17058245767, Int.negSucc 103444403667, Int.ofNat 123601459169, Int.negSucc 132725084163, Int.ofNat 101202318846, Int.negSucc 32198041210, Int.negSucc 8200887414, Int.ofNat 84115249703,
    Int.negSucc 68070630197, Int.ofNat 86463134190, Int.negSucc 16132294014, Int.negSucc 4156470996, Int.ofNat 50564028479, Int.negSucc 51609871553, Int.ofNat 24411347137, Int.negSucc 13973544811,
    Int.negSucc 43536448057, Int.ofNat 10982237000, Int.negSucc 37288926849, Int.negSucc 14356319249, Int.ofNat 20052711889, Int.negSucc 5747480148, Int.ofNat 24113713843, Int.ofNat 35579883340,
    Int.ofNat 7227612718, Int.ofNat 17134081561, Int.ofNat 19020365378, Int.negSucc 14153628867, Int.negSucc 33113704826, Int.negSucc 21325350611, Int.negSucc 3702010171, Int.ofNat 956053483,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 102351745129, Int.ofNat 209135099216, Int.negSucc 199851225433, Int.ofNat 198044917152, Int.negSucc 183699390375, Int.ofNat 172766702991, Int.negSucc 152092706574, Int.ofNat 128448385948,
    Int.negSucc 100437377700, Int.ofNat 61567852284, Int.negSucc 27700399638, Int.negSucc 25084081358, Int.ofNat 58134483340, Int.negSucc 116857675648, Int.ofNat 135778483358, Int.negSucc 185248833271,
    Int.ofNat 172996045747, Int.negSucc 195781451797, Int.ofNat 141363490987, Int.negSucc 129240430727, Int.ofNat 41791022611, Int.negSucc 7575767605, Int.negSucc 76804002983, Int.ofNat 100761797927,
    Int.negSucc 134620575889, Int.ofNat 120966165169, Int.negSucc 83426281131, Int.ofNat 42708875419, Int.ofNat 32568047263, Int.negSucc 50717177460, Int.ofNat 100267528435, Int.negSucc 58712898327,
    Int.ofNat 56888078257, Int.ofNat 14499897278, Int.negSucc 28498514138, Int.ofNat 57056682535, Int.negSucc 45906246525, Int.ofNat 6316191006, Int.negSucc 2157715570, Int.negSucc 52783412329,
    Int.ofNat 7861059456, Int.negSucc 26917002450, Int.negSucc 18788977013, Int.ofNat 25121144464, Int.negSucc 1003045710, Int.ofNat 17629060666, Int.ofNat 35922410180, Int.ofNat 10444439014,
    Int.ofNat 15738132302, Int.ofNat 18926586191, Int.negSucc 12570121234, Int.negSucc 33790871101, Int.negSucc 23016969698, Int.negSucc 4127071249, Int.ofNat 1073121257, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20337553081, Int.ofNat 31889871508, Int.negSucc 48028597940, Int.ofNat 45255004440, Int.negSucc 69402122448, Int.ofNat 70516705980, Int.negSucc 102176474523, Int.ofNat 103716481504,
    Int.negSucc 140361500740, Int.ofNat 136871651617, Int.negSucc 173133217713, Int.ofNat 157184583383, Int.negSucc 185070285432, Int.ofNat 149080924269, Int.negSucc 160414634484, Int.ofNat 101120447205,
    Int.negSucc 92617773962, Int.ofNat 17240112290, Int.ofNat 3904246241, Int.negSucc 74162402746, Int.ofNat 89739374701, Int.negSucc 125713377470, Int.ofNat 116895937787, Int.negSucc 99862320785,
    Int.ofNat 66261685537, Int.negSucc 8161817448, Int.negSucc 21519946125, Int.ofNat 79334631411, Int.negSucc 66292490893, Int.ofNat 87720292931, Int.negSucc 26272582831, Int.ofNat 18567304386,
    Int.ofNat 43572045158, Int.negSucc 42644058871, Int.ofNat 48274942703, Int.negSucc 32053272879, Int.negSucc 17399988913, Int.ofNat 6368806176, Int.negSucc 53875768260, Int.ofNat 736714540,
    Int.negSucc 12648914130, Int.negSucc 20643391836, Int.ofNat 25180136492, Int.ofNat 5122596736, Int.ofNat 12220902608, Int.ofNat 35167018131, Int.ofNat 15654765817, Int.ofNat 14699131610,
    Int.ofNat 15903833345, Int.negSucc 12413617715, Int.negSucc 33477195096, Int.negSucc 23800825226, Int.negSucc 4422872356, Int.ofNat 1158970957, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 70916435432, Int.negSucc 166371354027, Int.ofNat 141775474741, Int.negSucc 166531321351, Int.ofNat 140334102504, Int.negSucc 164203861313, Int.ofNat 133834816493, Int.negSucc 154412284961,
    Int.ofNat 116835417933, Int.negSucc 130944676615, Int.ofNat 83863339953, Int.negSucc 88894789021, Int.ofNat 32792958573, Int.negSucc 28877164363, Int.negSucc 30555735937, Int.ofNat 38412967605,
    Int.negSucc 89114078259, Int.ofNat 91094956072, Int.negSucc 117349299682, Int.ofNat 103630770495, Int.negSucc 94282063741, Int.ofNat 64479247533, Int.negSucc 23471595018, Int.negSucc 5719786124,
    Int.ofNat 56110991355, Int.negSucc 56561397185, Int.ofNat 89203129664, Int.negSucc 45071219287, Int.ofNat 52140635855, Int.ofNat 15513102073, Int.negSucc 14585633705, Int.ofNat 55426259791,
    Int.negSucc 42115969123, Int.ofNat 24231564427, Int.negSucc 15376240587, Int.negSucc 36991525038, Int.ofNat 8492882700, Int.negSucc 44988500484, Int.negSucc 7785056185, Int.ofNat 63158859,
    Int.negSucc 19134260660, Int.ofNat 20836890904, Int.ofNat 11353878802, Int.ofNat 10238285964, Int.ofNat 33992350078, Int.ofNat 20890300730, Int.ofNat 13590563423, Int.ofNat 10557571499,
    Int.negSucc 13651374850, Int.negSucc 32238324781, Int.negSucc 23578364717, Int.negSucc 4556827531, Int.ofNat 1204420799, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32005604275, Int.ofNat 36679741304, Int.negSucc 59766108909, Int.ofNat 28141591630, Int.negSucc 46825500579, Int.ofNat 10851317804, Int.negSucc 24946943775, Int.negSucc 14882766796,
    Int.ofNat 5058422126, Int.negSucc 46849817444, Int.ofNat 39732105773, Int.negSucc 79330490683, Int.ofNat 71583835262, Int.negSucc 102337914839, Int.ofNat 89373380610, Int.negSucc 103457961467,
    Int.ofNat 81875390228, Int.negSucc 73775455889, Int.ofNat 45632170946, Int.negSucc 16806239341, Int.negSucc 6816511607, Int.ofNat 45602226276, Int.negSucc 46799922432, Int.ofNat 79930761760,
    Int.negSucc 45702390848, Int.ofNat 63957814793, Int.negSucc 2464669551, Int.ofNat 11450303517, Int.ofNat 43786781517, Int.negSucc 31458155006, Int.ofNat 43838843702, Int.negSucc 29987220749,
    Int.negSucc 4732876747, Int.negSucc 2304499062, Int.negSucc 44708637970, Int.ofNat 4318276221, Int.negSucc 30208444412, Int.negSucc 14935143638, Int.ofNat 7176134551, Int.negSucc 14678193331,
    Int.ofNat 15146467975, Int.ofNat 17147200725, Int.ofNat 12336646552, Int.ofNat 32839810665, Int.ofNat 24197730735, Int.ofNat 11692410681, Int.ofNat 3833808762, Int.negSucc 15868667942,
    Int.negSucc 30202908859, Int.negSucc 22374867660, Int.negSucc 4513772039, Int.ofNat 1204420799, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 39619250123, Int.ofNat 55146954552, Int.negSucc 81096222265, Int.ofNat 59009713377, Int.negSucc 85986100535, Int.ofNat 65457223017, Int.negSucc 91773076662, Int.ofNat 71804167935,
    Int.negSucc 94756093604, Int.ofNat 73977119104, Int.negSucc 89943192293, Int.ofNat 67202461597, Int.negSucc 72319666027, Int.ofNat 47914907724, Int.negSucc 39535592997, Int.ofNat 16900247007,
    Int.ofNat 4495052111, Int.negSucc 17720660090, Int.ofNat 47348566121, Int.negSucc 40872752112, Int.ofNat 70940296183, Int.negSucc 37682560008, Int.ofNat 61751092456, Int.negSucc 6470320382,
    Int.ofNat 24097513560, Int.ofNat 32220410723, Int.negSucc 16367782913, Int.ofNat 45309077995, Int.negSucc 30340649801, Int.ofNat 17442295195, Int.negSucc 14197010459, Int.negSucc 25919860575,
    Int.ofNat 3186999895, Int.negSucc 40197842372, Int.negSucc 3708768662, Int.negSucc 16210624431, Int.negSucc 18907840138, Int.ofNat 8439567731, Int.negSucc 8007749966, Int.ofNat 11672645620,
    Int.ofNat 22521147568, Int.ofNat 17269828970, Int.ofNat 31503846951, Int.ofNat 24266666942, Int.ofNat 8408548177, Int.negSucc 3193823063, Int.negSucc 18398641185, Int.negSucc 27541046046,
    Int.negSucc 20334747128, Int.negSucc 4298770650, Int.ofNat 1158970957, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29963840448, Int.negSucc 77801498372, Int.ofNat 57459766653, Int.negSucc 72285833053, Int.ofNat 49718156124, Int.negSucc 60506030150, Int.ofNat 35936608576, Int.negSucc 41466815614,
    Int.ofNat 15683687520, Int.negSucc 14963981327, Int.negSucc 9885336783, Int.ofNat 16946676175, Int.negSucc 36615263497, Int.ofNat 48594885977, Int.negSucc 56699045003, Int.ofNat 70664053965,
    Int.negSucc 60291263949, Int.ofNat 73030445243, Int.negSucc 40576603205, Int.ofNat 50970410050, Int.negSucc 1133037939, Int.ofNat 11992790039, Int.ofNat 39823881894, Int.negSucc 23415437377,
    Int.ofNat 56226390776, Int.negSucc 33352413230, Int.ofNat 33915001643, Int.negSucc 14249218059, Int.negSucc 10807081518, Int.ofNat 10563336878, Int.negSucc 39029002026, Int.ofNat 11752609738,
    Int.negSucc 28355979542, Int.negSucc 10305645050, Int.negSucc 1153628089, Int.negSucc 22428633378, Int.ofNat 6656886324, Int.negSucc 3778834254, Int.ofNat 1023401607, Int.ofNat 23168551149,
    Int.ofNat 11370941391, Int.ofNat 27419608386, Int.ofNat 20768537407, Int.ofNat 8605974937, Int.negSucc 2454765151, Int.negSucc 15164326772, Int.negSucc 20160143425, Int.negSucc 18512825731,
    Int.negSucc 3936145718, Int.ofNat 1073121257, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_7_r3_e0_M : List (List Int) := c2_HH_7_r3_e0_p0 ++ c2_HH_7_r3_e0_p1 ++ c2_HH_7_r3_e0_p2 ++ c2_HH_7_r3_e0_p3 ++ c2_HH_7_r3_e0_p4 ++ c2_HH_7_r3_e0_p5 ++ c2_HH_7_r3_e0_p6
private def c2_HH_7_r3_e0 : List (List Int) × Nat := (c2_HH_7_r3_e0_M, 319711077011284511)
private def c2_HH_7_r3 : List (List (List Int) × Nat) := [c2_HH_7_r3_e0]

private def c2_HH_7_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0xe06f3b84dce32f12e4e 0x1bc6612ffc08ebf32e0a true 0x1b2248caf0a41529517fd7b89585cf75e91412a90ebf13ab4dd907cd0225bd3a3880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f4cb50b04efa5fc311b3d1323d11e5fb478d282f02c07527a4d27d4d922863bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119638a9760b88f99861154cf89dd70ecb37ad47a600963ae1dd42af8adf9259e240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020abbf64524adf4eef6d9bed2c275c05a578af3ae549823861d92fd165dcb7dfa10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349a0d0cdc1b5328cd5dbc0d7ed7aeafcb744db9fd50fac1197c54026d3c07b55600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064af3a404f50824639705a71dc317ca8e9b2dbc85ca6eaa18b01318e93d4ddd428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047db5170267a28e4e62d2e1e81f4adbc8d25e8e18e97a542039fb4aa93a2c46b380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dd29ee0e04db20dcfe665425281fca3f1b192c1bf99ff4b2eabee2fff552ebe88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036c6f687f462d00684a62ff16b294a4d83e81d772e66fa3767e8907ed4481c0b720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f918e0819ed8fdd3584a1829cf8cbd758a9ef0d5f3f4cb00bb90c5207f303e04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1291e10974d98b38766a93f671238d0d99f452a2f67afe46f7939e3949737fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036d8eba1605217b8be6b134bccab91e4a68fe682b0ec342795a1d74cadd20fe50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852317fc107103942a278cae90d068cd4261fa46a5f70a097d7116613609f5d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012186ace13f95a26f4c22a13a9027036c3fd206c8b5282781d1e3d50bf8f385000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de92a099c4b92ebcdf3e30a49c5cb2a3423b64e93aa4323073ce67ba05c26e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000434db5bc50cc42de2b2c4a0faa230e551c50898ab1fc5122d29dd4eb803a4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e5ad9934e1233783dda0c953830e4460a192977cf889d62990c07f7540b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b69bb3f07691b1729782921784e16203e672d574dae47954b5cf9ce7dfb180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000996cae7f9c9ad355013df10bb8605eb8859a7cb7350390ad5bd4ff13d51c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172b54d76a6451c595c32700ba0520b520c6e4f764182b61518ba94728d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4c8004872d2d9c9ee45d81d37ee8d037d7db062216debb6ed3e41abe7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023db5f116268269b4186a5ef7f100c8e07405d5ffae537e076c62352cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001075d26f9fbce4043064803d841d7b08775590917413a02ffe24a23738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae28977ffc3c097c94227c315177e1dee82445575ad58e04bb1e9686000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec4c09ddc5858411679a732c0b3d3af4f740123f9cfcb3b6f8b2a6060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002804d44590766603cc03a36ebfa2740d4ed7ac8697669f2741b3df900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a642f1dd2007e526cc33ee39e518efe799e7be46655ae6546db96d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d50fd6115bca214a0e1af43eb3238fe3ca7389e8c39feea0d12560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c04ef2e1844800d6131fffba4f2e9670159be4cbf0489b398a0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e8e60d404bfba9e76d88484006f75e08267e2d110a8afeb8e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002810691c38bcf80bfea35af6ab6be7768945a83f75922fb47cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007adef8ba2dcc02fa2599617ed51c129e220666d41c46d1dc460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dae91ab4edc542a2c3f91b79fb6fe29127d8d2a40ac93bda400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcba571744f8d79148c6f3c3289f2d0da2f351bd1cb4c170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4668c986c8b38140f7fceb1714410b75b68b74bc079fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2bb5ac89a7bf523d74ebaf31eff6004b2c0244bc3c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf94306a29f6a981e6215e35c8e93e32e7de98f0c17480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029bdeb2caf6f80111cfb57e3730c51835c0bf58c2a9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df416454141019cc754741f5f161742e4315b640f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006caf5275b9df57ed40224ccd0e8d38d754504472c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037ee5546c31a2c38e288fd7b61d9f9321c0de6d740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1fc07f026e3fac56fd846f52bc59deea7630b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0eaaed80f58f83a972786da6809bcde5b21c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123542a36facbc921befc94319210f38a2c394000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004939063b3bc26d7687a79de1a11b31683ef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001149bc5c00dc1bc0fc57db5daea513a92420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030bd497095aa9efda1a79a788ff29ce88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6f3d92c553264b06d9bf7bb2396e8ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165a35f83b8980e3bbef4d90dd92ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b086cdef6aa61c21b02dbbc2cee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f9010abdff3282687909386908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000897205b22158fb7f4805de2f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001261dd7abac8a68e823f7c1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005386076fff337502741c2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134448ded42eb6634635 0x36449195e1482a52a2ffaf712b0b9eebd22825521d7e27569bb20f9a044b7a74710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006084a5550d01a58de50dd18c251cb088a1be1b5e016645655b665659f1ab7f58400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b87de1ac321f50c0a1714862aa08202aea4e1a773540b93e8a7ef81c623c7f9b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4d8f20b60f20d75cc647254495ff9fdfd1042b0aac5995f3531da555a47f8e970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222d99969cf49b1a31cb296548982e04996c33c5341e1f205182866d4cada87e60c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040717060f8eaee4fbe8dad6156eec06bf809014e7c826f11737c471972e6793e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042c386b7b4e79ac77acf961120fe0ef2d0ffec7fc18451f51680433e282ea7527700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081c0e52620b0fe5c43d0ffdde85ca801b20f6f4a7b717180e2af4819afbc5a8f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ece4f27e308575d15c468fdd6ded1b887b26b3f5bf6f3ffe5b05216158da138c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000862b99cf9d589d8b20ba62d2546c9a1763321140e67b0273c4b1f326838cc83ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e0b7921444951b817a2c64a6bb79c726ca91ce689cb16a6b196f78936578081c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052891d356701c9290ba087da6ebb1e99cf93d16761d37d5c5b0004534ea590a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6e41704a0b84f3ab81a9d7905ef565a43ed1c06f917429a8d9fb2f139913682000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000b74844715e0a2e7a8bd247654f91b145e2acc710921673476f4018ad43c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041c6abd995f8afdea9393c98c8ed2ed7b48d7bd610d17a9d67be94ce2021474000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000917beb150e5e4f155e814ac2849442fd2ba517522540636a5cc6e0e938d670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c91a35e0e2798f65b59aa06a320c4e0c2e31c98d1b19e7c0c50ae2eb2533360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc76b747a722f24210277403df53dd8dae0b7c272a39ca3cf1d0c4a2d9a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c63b30345d694a2db1472e3860aa52e96da8168216e2b440886d08f003a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000435bf5af7c673afedccaa72e87e9e32030379e4993fd5e9da468ec865fee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003069f9ae6f5cd8298db9b6ae2aba15948ac4d6cde4d420ac5125d1f3cb3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077281d269e563967b9a2127f7f6f5737e18d64632ee1ee557eb0b7959380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f571be378553a7a793a34dad672edfe63ce602e7e0771fa0ee89ad3d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1e134bd25c8bdc864987910d4f1b1717bd7d7aad0a8ed24b738b162400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404f4f1fa65b8436958453a76f954e9f4748ccebfe6f0aa661e6c04c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aad9cd349d319193a3a2714633b7c1affda00d7683ea2f25753e4a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000331162099de9e50b24dd2dc268d31f35589d297375d34cf080ecfdd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d2e38315cd4e7bfa0216522a2e7b06e1bac9dbe43505a08591289000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fdcaf8a897e4bdb053ec67359d88ad3d55aca5cbb66dd04baabca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc15c9ad20d6bcec6bec875c69979dda6d36ea3a0d0be59fc4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa4b6db22f4d53c8d2584b193ccf673a4171411f6564cf9c225800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef8773ec6b46e4871cc55e8794b47911f566a0faa9b68b93f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000609137f9a00fac49669da03556ae082f4f8e39ef3e99a23c6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e8c15a01c07e4e13d11a5a8714db66c7a8fd415d7ff6376800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d252106f4847e90af741af4c17f01a6423dcd6df81075b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f52416ce65b21626ce7647a362d7ed5f7d1f548a52ff2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d38f52f66ddaea445607ae11f8ca319599ad296b529f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174d8c2a9e609bfc037d10ca37063af1e7fcb0ff31e8d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139dfe6a69d17c7a9dc5bb6ece1966bd80c32aa99170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045cd3360415f210826f7a560499557c8e2d3d311760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a83d7d1aab5884871fecde40918dfc31432ef7a1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d169b268239eee7313d213d6c6d9eacb22cfe3e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043fa259a11b69497e10a72d1264e851123624418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010272ff7d9f7859e5c338dfadc084d3d777bee600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0e2ee165a9487935d4727b3cca1e8e5d06e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012acc6977410fb8dabd90e55abeddbc12cb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e9d205de695de209c91be62e9fffc122e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4ce5aaac98d61404a8eeacdc4241ce7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228e3d3813925e811f7121ca685a8652000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a9355c644b7d4c8aed32d6a97faf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2c38a8ff5690b7992eef3a031f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f652db2ebdf8a82d975bf6ecd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e81ec0169c6edfa78fdd490400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002217cde2542e660395b77c64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046d0e959c73ca1def5c7d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118ecd294e773217aa6b 0x1c7200529aba96f0845e29b9585b700352e12a083aeceaf8553d414550b586723fc513f3a13faf2ddff7edcb1d106bde8114028107 0x3d8c933fed2b835cfdf2310fcfffd378832b540bb453a6a9d17c8c7169105769347011616fff729f282ce3c449999d97e4b026f8bd,
  BSMonomPM.mk 56 0xbdb5024cea274194307 0x16f222e21294606ceaa3 true 0x882d30719e21865ca8e5f6f33181f239acc63a02e24e6d304d01caad0cd0c859e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112acd64cd7720084840ad20492e7a74a6700ef79dd636bab56f52cbb843a32dd8fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058f3c898b3c5bf27b7586b848a87f9b1529ef2565a73f2f74405c037b57f4dcfbcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1372b6dbcf6899be7979da79753553b07d7501e69156c31a78d6314661ff80e42800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8a0fdc702a204568ed86a7c65d812a97027ba79c21c786ca5da009600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b55f8674588604b12be4f7de962e50be7aa74f9c6bc680d97add1dafea872f3b8380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c4c3d237900bb7cc82601d2181c4dee41564f71d5cc148b43a86e9468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e789fc173d31dcb866095e84fcc6a0ab624e6b02d18e453e7176ab98bc8fb9d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a23be140775a901d8871ff4360db599e64eb2c794eac5932e23ea54980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc0ab7143dfd127cc2397c2d1daf5d7cc666c910ea0c60ab0929aa5bee86ebb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005759fa78b5adeb8a2098b202b0622fed1d0c078454ecf4070afaccebb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf2a97855caba2b4fb4393c3bb241c6d6cab28c35c9a0cb7270600a3d351fbe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c6494daf24235d340e10630952b9d7a14124bd6c8e148098fe6fb89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258090ff1c6003ab06e271769a8b06fd196d3a9ad5d6ac43ebb4740dd183a390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b8f4c4c6ecc78b322804613f435a7636e74899a10979ace8d2c824c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000571ddf4027edd6aeaf847288390cea99cec8b599f088b1be77a43809ae9268000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001740cdb67228b112bdc7cbc7d4aae3d3ff620e02e24fc19d975f582200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991812af665633cd89ac5df5de4d1c3477dcfab849710f1448f1dde99a460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000665ee495ffe2548550d37dc92ee5df35d45234d87f824cd9ab8fd70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cedbcc3d1289aea059abef0fbeb234c3aa99be61c07235992fd1fd28650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014056827872806d1a6230ee94a066fd9e56aa4b5bc4d06e60ce1e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d973698bf890d93be60894f1c7b890561d6aa0b3a1d7f5d27f36987560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dcf62977bde0691bd1f29181c6750c1a0080129f8e94bc7f7822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3496334afe7d27681f03d83aa409ebc5820ea1fcebbd251ea2cb81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e35f9b0e72312f1144a47b77a6cff8c56cfe1fd8bcfe899ed2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007483c3c73c990d9f4f0ab192ca72d67ce843e2012ee670e39c2194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000650dfe911cc977b3d9845caebc8cc3cb5c865d5497419afca40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bcdc078b071b81a2dbbde1312b51a9b3a4f0a18da94dbfb87758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063bc04b942e310467292f35a647ffad859472db1edf849ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001838ac2f91949aae2b5451261b713cbd3a646b22af583e5ac950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b8f3ac8a496873b7614e0574f366e6359930952234b92c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b5d8c9a598baa7461d0b0ccd9ef5f38ece65e52f39ee270800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bfba37b3fd97db2384ebe921d6e032db7779b9fe68b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea35577e9aa477794abfda5d923870233bb757e8e4c758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139b686c57a04fe4140681171d80f9433a294152a328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005de53ae788b7e43eba8af17f75805740355658352cad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a3fc2485be49f8366267d2cefb5fb1bbe009c8dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da41087f09a2fc6d60bf536ee6b84054e016b14c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af6eb4666578afefe09300c3976689a5e5665dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177c050368dc080be9d242dafc827bc5458416a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504bec5612a52a1f2d09575d263db1d7c1dc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf35a1bffb2b7dcb4309f904fc806fbecb7c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9b273e1cef2dc304631153313e67d93960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001853cccd670a003d70eb2f1ef011be3dc5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1f5550c7d0ae01c1476c96bfb620938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ced81640db7d1c61f04bc6750cace06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6649e827f82a508fcf37da087e568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d702764ac0373bc1fc74bf10a45a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065de5f2ea8ad635ce15645d7710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000813aa1e30bea7b1f60914d5d04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c9a959f80f6674a04e7418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042db13a848e8c7df79247a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffc8a8c89014e18df41 0x44b06f3dec1ab49fdb9ef41633ce71d78490020e2d4d3590a8ca511997f7623725a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d5715ee94acfd4b17a3a30253f278f5bb1b7d11df0e83208754d885ad0c0fd1bb50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a3d0f00d10fe49996a33f2ba9839d76f886b86c4e3d05c244db5db1632296910f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0b2b9520dcf2779082911c336b3425f4288ace91ae3711bd872e7d975b82c958800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e50de5ca1050155481bffc4785f887f48378bb0fa0697fc2aa7887035000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009610ea5226e079d8155f60cbbc8a5a6e13f5e27111d18004405cb43cf8254f044e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150215bdd88ed003c51c19e67c1929a41f53852c99dce86f44e27e308c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490f440e501ccb1b794985717235b6142962fd2180b9554b7bd20cfcc04541615000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042daac209fd7b271de47426c2289e3fd312614bd4e14d2392bf6a57d3b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e1e635d820f293cdeeeb6455c6a9e29f3402c07afec8735e99c7fd58334ad50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a53998a5f792cecced934b9d6d0e9e4d1c00adb5b40ba19a262c8c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580fe0debdde87c4c52abbb279cf7d0a8b9cd66e4677c6ebf580d6adc7f32c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d7fa7f807a02b0d772f389c1e4e42d0e4eac77dd804dd19f048a2728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed098c3d11029c1e57cbe659980739839085ff0768a5cf0bd0eb12a7448c6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000268b08694af84fe326c359f2ec949baa510aed75c1415418493705b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ddcd23a06bfba918a2c2637a5e2292ac3c8e8f28f815dff5d1341785bf9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc1bda68426e444559d772d53d3a62b71622dcea017e36895485364000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002defe5cd621a6ef9eaf2994ef9b05caab0f3d543b358c6f2b9ad8f7cfae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f26e930264b5cc4f42b77599999407907b01de4a9a6399f9f316c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ae2a1fd1de9d43e1e59d4414584890b949d8586a1c6c27fbd4b0d0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dcb4bbf85a344fb409732634e65bd001f9b8db0c1514eef0137e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032dd62e5b8076993bd56136f8e8b2fab172e26ca639d1deb54edfa8160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f81a34d8c87ce8f31e4341a2d2202de59d6ea178368adafd1a98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000253785b80ac8f9cb35ae3d8dae7ffc0c48f4297890ffdb512cc4b8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ff60661ee1db93b3cb441cca0c267ba69bf7914c5c6f3aac900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157e3de2fb2612feb3f935e17d1f1cd9251308477398d24a00c44c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f277c392c8d5a936d9d6897c67e461f67bc1d51d943d69e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cd7269f3d1a24579052e7bcd656b503e9af921f2e11916286800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166da6af380756f0423a61a68a90cb942a50a67727557f0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385aebd1b6d79c4d7f3804e31a9d2e4bd7f12eeb2cee9f67600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee5712185844dcc6e14ee234b8e651a6e1ff568cee3c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fdd261c17410e3e3c41e885a5f28343c0e29346248dd2de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000797e95a2ccec1d34a8db66a5f1d1adc18fdbeb382d4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003774ab434340bb6ac8d292be33405ef49b15620fa8e45800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f45560cc30eb0a2ca7c0b9fa53955479818fc42a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094610afe5f2326eab667acfc774cc8828ca5ef8a0440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de378562c33b346812a84c23adc2638da0d853b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129de21a3916c1f6ef00e75919e11606353aa6590c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003074482783bfa3597d74c9051275bd76772790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b42086b0cd604f8b18804510f410ec31124af4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a2a35f7681ff5fc33233cbeb1734b73040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf322fde272c27e1deae62badf08a705f3d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5bc14e92d89ff31a2c42a22d3198780c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e54d48d4fef28520485dd02d9f5872700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f36b6dc4c82df6896c988fa6b61666200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8b92d2e0ad02c48057fb7f4f1ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1f34f070724c85b72ffbb751c140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193a8cc429bed3a90ea819fc0a2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032fc32d9e89eb0fb92ea760ef400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db5b6578a60e7bc93276b9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000458f91476d15f850e262be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da1681e9162905af0d1 0x99b1a38bfde50a1788bd4361dfdd36ea85003f7a1969bd0dc3f4e0c99d6ccce1e44ba1149696a896a812f0c681f31509d5dc46457b 0x478e908256a8ce494377dd2a6fa7a8b0a31f1c279a66d206f656361f7254fe88116e29a5acc805fd00ca77482dedc876bbb91a648f,
  BSMonomPM.mk 56 0xa398f7c050c63d7aaba 0x12a1bee962f572c48576 true 0x2cf3e19dd18d56b9d6fe936d34bcc843c4a3dd0ffb017a3cc38c8240c3911e0ffd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b3b7e8bd62ab82a6e47188c31124cf970f1101c48145aedbe1d673aaee007014f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dbdc4c29fe236450a88dfd20e5413136900dc3bb4cb2c833af6ca14ac5cdd6aae100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bc1ebd0947a2d2471a2be4178d6d700be7b60c54e42c8c2b249dbf4f29d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bac05faa41b55f635eedcb70264089ddab8e7e7460f29d7539b2797f8e7f8699c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6c1a5b687544dc2cd87c7ed541fc79448c38839423cfa18e632e8fbf451c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d87f2f973dafbe47f92cac37d3947923c3d6d13ffdd3c71d08cf8ba1057938dce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f45ac862a7a35644236b8308de3dc9be6d417137e75079c1e86626e79ef60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c64a0bbe753426b491c6e19e436aa2bc71156cdd13abb53723a77d9eb263db4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a47c6a290709d6d01edadcfbef1851b5b4d00337ac549592451feb3035e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f15c19a376691be0046b15f359ee520002f8f816a44555e128d735fee3e1fee1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029572d722f4c66a1fe5038e6212fc495f83084a288a492b8748cab6683e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000427a90ecf19be7cf6469c6f6430010a548e6720143633cddf4723d8312796480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a0f22ca220a2e9189950e4dee09b4190a9d334598064a7cfefa44a384a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d284d3e9643b107982e05dd9b36c127696cc4954de6e6ba50be21f85000b810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e32e094f5c200df0271b09e1293d7ac2a3e25c5a7033b1545d31ef16c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed761b06fc65d06f37fbacd362a5c8846348665b2db11692a8424c34da92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d4c2e4fb83cbe2ae4c09e210546a82e477e5f1ddf70be29c261dc3680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036b184ee300c523285f137d4ff6f17dd26df051ceb970c6f1eea33eacbe200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000465f5984ca68281d4edcf755168022d4700961f7f1734884e7baece880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a91da98fce19401b0eb8f4051a92891dcdd59ffebc6c97ad447f7d32800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ebc59b9542b602129be6147161c0e6f0e2673d6803247616165bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f13ddb2b2683064006ba588ebfbab8e667ffbff1e79d512695c59e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db6c8e2cb4de2aaababa91defecc0ff540c26b667885ee02933a4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041bddba81916a5a031d8ac1ed1c0140df2ec554cf7b1ebffa5c9778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102e9c3a40b9c8a6099f98162c2f6592836d1e3f8d4152e07da86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0c4c8d5d182ed6a35270d440f9ef0fc7ec78ee1a5dac2586848f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec7c3ffdc05d8982c46f58bb0deec856216a01d146bb7da587c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163d38f69ddf7eab75f1b8cc32212f5dc7b9362b3531b150d6668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7ff6fa60ba5a96f71d338bded6e1030f75e9c69e0743fcee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090d71b6792b57d8356b55ae47fa5fd710daf5a316c2cd4fa3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cf2ab76c3bc0ae8c289b738692d12da13eb2d837814d64800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e3f9b730b1078e11b665d2e997a83d93e9b540b646f671b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027f7ee23055b83d8360c941ce1f10b5188df6a7b6457e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7df984a8695b2d5312d4f913c6dbe663d3ebeb9d41fea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d480264b43f0e9089352ba3ec06a1b435d6fbe672f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023200dfa6ecc5aef38338b3c593eb3446d8f96e8b43b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360548c7ca0ce186fb3d1e5546c54f09bb74173254000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005119be8cec897133a82e18a2658d4c0f6e653d9ebd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5834261f662736970ec40614ee7d2293ef77ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a0121f7b04299900467f8bef305f7c8336d08b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001755b9873db7d33c0f0a17274d4f85bef63c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a723ea8b2f8b292c738ea7678c52d3a9fe70e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025783eaca4c22ef1e001f759bcb6d42736f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088fdac8828391d50126ba8c33ed17710300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028b1e8af25c8081aec1cfc319bdbe159c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000466784e884946421077b5bac370b2a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8904844fbcab30e8c3a8c3dd08dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001407c96fd49185dd8951e545cd26600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a056387ac1913df4632ea9a91e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280b1f7782dc013e6e56f663b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c30b1c3373e8f2d54f52a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c8885f30f375414130b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3d4b3954e8e400b1c9 0x16be4f065e0bb24ff74fcb18da878b7d8b783511ec7454c48db6ceb48eeed6cb86a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1bcefa0f5f619a09e71d6766c233d27522c1d34bfd53ca0ef82ee7465e93f31f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209c4da23939f3e3230c338ec8e37213ee6396b7fa2d2cf25df94c2d75c6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e618e67d26d067d6888b9a3298cab74e045adbed863b5a5276e07725f0b1ab9da4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440f889ff96ddd2574bbb1d86f59aa02014e44acd3dc908f802e5dfa3d6430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041201374309eb0ce60f44b36af9aa9630434192bff7449d32560a10c7ab41471a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c64681766ff4a87a0d7da10f98a7619e6635e24ecf01d88f8903cbd88f9a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000331be613b85100943814d09585e74c8fa93880ee42aa169ce15acca0d938fb8be80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eccd0e4f00afa926ea46c6b316236ed78bd0264eade27fd3d17476aed84200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019159ce79374f6f021b0f8f18c9acdf37f12052f49cc371080de611ffa0f321860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314c40bd1758937c1e9485e8e65cee705fd44f56f59ebc82f717ae591dbea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844f09796c38adf747c0e1e143b8e7e709f3f7712d412cd8f6523e9569c34f5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed286108b9765fc501d3a49f6b18db7bc1f4b4b69c743c0212f6c27cb3c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec2418d0506503a4d1a7a8544062e1d8b2f19a6ba000ea38006430dc82acc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7db21c6230b646a98324ec5478f97ea9fd467e8687854abdcada1dd4f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005389ac87821ddf887243e5310edb0fd2574c4a345bfa6755599b37a4c9621c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a1c2469dd4954d550c53a52827f40870cddd73e9e556b898b865ae4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9ec3e88d8cec0e3f3665c96a47ac43433a47ead402b2bd7323accb06c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1308209bb316507c58e73c37c9cc2b011d7cd7b60deb70b235fd5d3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107c51029153f713ec55ea0ee10a808d75f483182c6693588aa2380781880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f6ea896fc5025e9496b5804e541d66bd8f293e902ece5eb8bb9aae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cc84456ae10763673d95b72e1e3faaa749ab4d1bfa7c161a2f39e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dc314e3e104cd59e22eb81be36f82ff46278a8c2a22c6b1901084e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129357b2362957ba86eae80094c4507087dc94e74097055a1d8d1c8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d8da24097652360a7a5b2726c5f6cf84373783a5cf7e0c08acf740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db333c30d57f5def416c245112eefbd8e177f682116e9f90c3b2ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd972d6c5ea26d59f5d3c3d1ea61ded66281646c06f408347840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7ce7092dcd0b636612b5e9e330e3d4e0a6e91780ec66e7d42b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033698b21c2fb52aee75268b36d7b07f47d00639e23c55c670f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7baa0a30aaf5c6521f5d7f49cea511b11b05beeb039edb6680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203bae61372498892b33047fead16f32bb4509b1d1140d77b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001519b6434940ed4598400c9d84832a0eb5706410047a1cc260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbac5db0bf1a8114f1502fb77627ad502f9ff085bf008f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f37031b442483164e171d685d124a5060c282c9b8b6d4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f39fec84ed67e56ff394b674c34fc5a4d5f49a213360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c853834a8e2c7447e0e2fb7779c43bce2fbe7edd59680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb8649914399530c0f889e23dd0ad6a45b7581b2e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000375a1dcc658defba0ef7ed1eb32e6cf705a95dddd8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062161cd340b395af5690c34b2ea7de30f0bb3fde40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e1d848b12d5330fa80e10ec96e2d838079884cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102c015ac871561153e08b90706014764a18bf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ee605862f72d1f6dca31440a82fb308e82f7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eef7f6ed33017a70167316cd51311df003b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f851680a113e9201cab3478e4f147261800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292d1d7d2bd067c06017a58854643ef2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068c2a441a94dd92bd7e5029360aaecf5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c3b2c87fa564e68c26e7eb633e2ed6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028df99189cfaa7f2d7b7c11baa9cee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012320dcb3e262f808abe99306ddaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008059da2a8b3482a919d21dd23a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046582c41a0b081c1c1132a9a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906c453bebc3f9bd348409d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a3e6c851f5eaae264c1e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090470525ddc93b0c7c2 0x32c5933516c808dd1317d98a0a8dc724369db2a25e8080c6417578d629c8e31de1650688778248ae61f5fa48bead9755dae6318bbd 0x17b2f6243efa8d2cb0593849872244f33359efac5a79ac5e2a51a6c42f83c87b58183a3477f93605b98ed039262ae0b67f79c5fdf6,
  BSMonomPM.mk 56 0x355c1c71a01d1e99a5e 0x6e7e153740d829eae90 true 0x188763b088535bff381ac192756118287b9705d23aba3b265badabce542ec107074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001025f38e9b28688e431e91749e261b0d966c8472a5f30c211191ccc8d6783d6989c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003116419ca22afcb75b88deff1295d49563ce1b421dfd091036f1514f0d5ddbce6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004431bbd2be2598a5a3a44ca301e0f4efa80490dd9c2b84ccaac8599805c049bb76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069528fc1576ee5e20c45a77239acf4864043170094ac3e3cde1881c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e883de7e41531fd18759dd18f6ef15b67549685c67d287d40e343d1ea9562714000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d09791fe2cad9dc4138be992ade69b72cfff1fa74e5b767de7fdae440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a6fc2e054a829eee4c3276a1fcba74317fc207861ba0bb8aed933e955bbebfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000422a0c258c84a20fa18ff596c6e9a45f320dd840edc04e6dec673bda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008590b09023d1c90c38fe340c9c77bbd7adbb476d25a8e0450b317667ebf37a3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080e5297ccacddff45279df8323b81ce55fac83f0afe906034d7b850800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea1c058ba33bd6686dc544c5bf398891413ec37a5d901d8208e0e6dd20835c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080e568cfef15aa5b2fbcc65e768e4e0c78cddfcc38cc9616372a9f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520622f3bf9966942da07f88c2d4cea3f232e3e7cfc2c0c0b48d631a8e818800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cb71ec20efa77b9a3a5a2d12dc82093d5c5bbf17dc729882bd2ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a46d3ee547711dc90c5b96202fb915c27f75492a2219eb5b8ba8ab27a4b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db646847069ccac9054fbe666b7bcfe435b538f2334ddac497946000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb78706254f3fb4136fb574804ab84990c00b980aa2c6a6035d4b88f5900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f15fef5de9ff600fda86286e6c939d20e03dbf98ba90cb75480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012987ff383bb76ab84faa0749d084d93b9f6059a12615531b1817b8be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186cddd08bfce1a43c2b5e27bd3a0f5ab9e781b787651ab3a435000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001130f4fec3c7e010c4fb917a7cbc75dfc26e7f494966dc8c21f922624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003791db29aaaa9e491da0c288f8b04b3449deb36015456e0b3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8000f19a2b29179c2441588cfa92f15c8df6154e13b6186e133d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f68c86040665bb9f7f65c583e8fe977bf840017ca68fa36c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c9eedcb503420a8681bdcc7226b95aca208c0f4f86e4ee43004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3c68d5f08ad4f98f952ef4a48faee8c927779045b8f9b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340ab6880a71e10cb9bb44e709e232c1706efc45f14f254946800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e98f3f58801e647f95d0f8c4d29cc3d2638452d62cad50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001298f24e021f648c436d8f394a384246689fb00b339abd39f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c9ced17d1cc9c8e45876afcbc24ade4cd47fbed338800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000535f9174a85ba607d6bc6d1a02515242f96c68341dfa57200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b601724a58e063e1c2782ca532dd98d92a2871d9dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001227725a91939a8ce917b955c8803166526877ab81e478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4ca869bead6d3dee2a02a020ac15d19ae14bb78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030806adfba29e10980cbbb6f43a18733e0148cb6cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097cb65ccf28172966b483f7fb55ae596d0909fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000617e1c4648b98eddbf5f794b3f9605aae4e9b663c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027254f70e12b93c4274a3d6c4fac7bb77ea250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f819e84bb8c5472280cc6eb8c3f284e6f2c8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074a5f2e5bdc205964ae4650156b65d026340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094c93e8dbe7c29d22b372ea8676dc7cd9e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f11298e2d869d5a528c9d6decf387c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000668b02e768f5bede71ad19ec8da075c4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001448a1100efc39b768c5347b8e8826800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ade10edc16e54f46028194b352aba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100481ebea94d588a4c36b02e66b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000941e9d40f9c9cb25903dbe91c180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000612c9a43ef14a36ae01b8cc9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc77161d8a76b651f3fa82200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab68e61217c9ba9d6104600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051352cd1303c6e474fe 0x30afae8571cf7c85a496d94a5287f8cf829912cb7260615c57ef918241ef76e3b480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061f617d4cb47a47475c1fbc3cf7814a9714683e76c5aba8f1364ee2b46f95e1e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa28993f96b3af21269256a654c3265e20d5817b7ddc955b445ecdd74ee74b67260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ed2f246a92ec791977c1c8a8d749f06c9b29f9930e308544053d705e623e78b0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004011b4ccd33740a6e62d85a5f6f02bd73a31aaab3aa82ad8766747e68afab6c8d780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a947e0abb772f10622d3b91cd67a4320218b804a561f1e6f0c40e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026deb5cd18b991f9280d475efcfa0f76389cf312a916ea792b2516b73ec4ea2690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002215ddbc9f575b8f3a486d9504cfd036d98fc6919100599d1ffe790a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f540f9381ab09c0ceb7342d575a0086b44d84aa43377d9d9da59de12d4c612e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065b1b39b307b855c46455c8f59443d80c7ef47cd7d240c4403f93548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a929b7be58bc16c37dd67cc4260d20e46b974426af09a00810b6b9782700c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a8bf925d15298af3f69c8f705eec3650f419805fce82a47f0fd436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d02f570542ec2af80362983772793d322118513c427232d8f84a8de3f5fd910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000696a8842c26d3aa5edf2001833acea083eca968a6f0e0b7c1a5229c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e104e9c15f57ad7154717f9bc7df0063f980ceeea7ab3f70cb4f3e67e34b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000322a530c15e965d3ad36303505c027ae914ca5a1fa75204c65873800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348895d5631ac1590af379effb38f0906538b4c72075d18268cef2a5f35a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100b68b961a4f14c84dfeecac58ef997d09a90fe1c88ed853fd75000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046901e9523789724317126c222ca80e6619e6fa22c019c390934a74cf7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f1694b9fe8ec61cdce5f6f6c538c8ec21671cf2c4a3c9cc8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b91808af08d83bfb25fb1ec815edff6ea4796d8ec66c5626f3087560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098ce55500e4a708419c7712c85f136e38ba0f311e762edd33820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c67e1aeb0dbeabfc9d526e6770eec658890ffb53c96f8e0d10002c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d65f5c6e0137ab897f0ea1d82413da255de40bd29196f10600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270311973390337cbe42f80d1452e86f556c1cc4740d0314d2796c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3e72ffd228cf4dc09a652812ce607712743a2ce8f1230e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e6e8bafdec26b12f944b487585efdf4197db4f5dca238100ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002083df9351543b016f160879751e015d0a6bf9323ba16f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803b0b4c560c4f151b6777525d146d033d6b0e5ceeafbcbace00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce0d7e024ab214361c2834fed5311b19b8927dd38d7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289c80a6383634581b16a452bf9286677fb6a22ea298ae3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c9c57b7b9fd4d4439ea178f250892078ff59d3800e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0b75c8a2c59153c1f47d2b9c465940c6a067f4743912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6a141604896fdf9c3104757ff852a7069cf060d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb4c99d910e2f5ccfb49086c9a83808df2788534128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042bb106ae044a5c3ab18a106eed3ff5f096f2ec400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475bde0b33a7180a22c867cb56ec39b2c8a4c5d9850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014085415ba307e4ba7cff44b134248aaf94fe8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b3ce8f02de675b618e5bf1a481ec2f181b1780800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004687fcff76d80722b47d6d37d06e724eb2f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009922117cfdcf32032ab2a8106405de29241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b01c7c648cfe05501e4f0e090ab1f606700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008298d793e89d7b721d2db0c98c389ec95e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a4c8fc749e07186357fd715d9e08c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471ffab3f9c791a89a174b6c64660ace0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013722c0edeb63241a596b97abba2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f46ee9ed73ce0b895950f3ba9ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b05b2d6073e0263c1d888cd8740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003107427797d492583124c24d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027f66e5720b38140dd1e2fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c53a5778a9b0eb97956cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000489cae7cb9ff0b758f1 0x198cd893f7b0647464920616676a5cc4e9891057e08e9c0193761c1331057d61bf157fed81f4591cdc2c5e81c321ba860c69269924 0x36eef19f7d66e611ef68d4abd8127d06f9dbb130157e76ee776f6fbdc27ad20e72a5be14cf0bd96962a7ea90fa7fdbc4cbb6a7169d
]

private theorem c2_HH_7_hne :
    (bsSlice 28 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_HH_7_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 28 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_7_r0) = true := by decide +kernel

private theorem c2_HH_7_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (28 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_7_r1) = true := by decide +kernel

private theorem c2_HH_7_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (28 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_7_r2) = true := by decide +kernel

private theorem c2_HH_7_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((28 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_7_r3) = true := by decide +kernel

private theorem c2_HH_7_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 28 4 raw_sep_bpH_cH_2a_uvs) c2_HH_7_pms = true := by decide +kernel

private theorem c2_HH_7_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 17340275539623737 = true := by decide +kernel

private theorem c2_HH_7_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 1869229705675359 = true := by decide +kernel

private theorem c2_HH_7_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 58560289171273 = true := by decide +kernel

private theorem c2_HH_7_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 786592821070 = true := by decide +kernel

private theorem c2_HH_7_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 75949744353 = true := by decide +kernel

private theorem c2_HH_7_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 13703108133 = true := by decide +kernel

private theorem c2_HH_7_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 4535905756 = true := by decide +kernel

private theorem c2_HH_7_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 2589002587 = true := by decide +kernel

private theorem c2_HH_7_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 1241949237 = true := by decide +kernel

private theorem c2_HH_7_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7.1 209699587 = true := by decide +kernel

private theorem c2_HH_7_hj :
    bsCheckConv80JoinFast c2_HH_7_pms ((c2_HH_7_r0 ++ c2_HH_7_r1) ++ (c2_HH_7_r2 ++ c2_HH_7_r3)) st_HH_ccc7 (17340275539623737 + 1869229705675359) (58560289171273 + 786592821070) (75949744353 + 13703108133) (4535905756 + 2589002587) (1241949237 + 209699587) = true := by decide +kernel

theorem cert_HH_ccc7 :
    bTube2DEq (fStageC2Chunk false 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc7 = true :=
  cert_fStageC2Chunk_v10 false 28 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_HH_7_r0 c2_HH_7_r1 c2_HH_7_r2 c2_HH_7_r3 c2_HH_7_pms st_HH_ccc7 17340275539623737 1869229705675359 58560289171273 786592821070 75949744353 13703108133 4535905756 2589002587 1241949237 209699587
    eq_pURev_bpH_cH_2a c2_HH_7_hne c2_HH_7_hp0 c2_HH_7_hp1 c2_HH_7_hp2 c2_HH_7_hp3 c2_HH_7_hpm c2_HH_7_hs0 c2_HH_7_hs1 c2_HH_7_hs2 c2_HH_7_hs3 c2_HH_7_hs4 c2_HH_7_hs5 c2_HH_7_hs6 c2_HH_7_hs7 c2_HH_7_hs8 c2_HH_7_hs9 c2_HH_7_hj

end TruthMines.UnconditionalPrimeGaps
