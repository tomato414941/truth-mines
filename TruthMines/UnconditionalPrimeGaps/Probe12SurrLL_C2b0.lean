import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc4_p0 : List (List Int) := [
  [
    Int.negSucc 174878875821869, Int.ofNat 302281903731862, Int.negSucc 185981259818133, Int.ofNat 60121778476828, Int.ofNat 23555513965861, Int.negSucc 49512884735187, Int.ofNat 36254561354922, Int.negSucc 12923224247687,
    Int.negSucc 1939059025704, Int.ofNat 5530201569159, Int.negSucc 3406651687403, Int.ofNat 875703011492, Int.ofNat 223606671563, Int.negSucc 316849801691, Int.ofNat 156218307174, Int.negSucc 54873262928,
    Int.ofNat 20377599884, Int.negSucc 7841906908, Int.ofNat 1052658507, Int.ofNat 1484554319, Int.negSucc 1249161205, Int.ofNat 318428475, Int.ofNat 266681449, Int.negSucc 440021523,
    Int.ofNat 355712967, Int.negSucc 135126091, Int.negSucc 94378128, Int.ofNat 224192309, Int.negSucc 162181097, Int.negSucc 5770539, Int.ofNat 107763516, Int.negSucc 94984871,
    Int.ofNat 5188650, Int.ofNat 58100675, Int.negSucc 35478381, Int.negSucc 5951687, Int.ofNat 18265633, Int.negSucc 13094281, Int.negSucc 2148619, Int.ofNat 10699307,
    Int.negSucc 2533602, Int.negSucc 4414415, Int.ofNat 1886555, Int.ofNat 787090, Int.negSucc 705085, Int.ofNat 350406, Int.ofNat 164399, Int.negSucc 428532,
    Int.negSucc 48255, Int.ofNat 266825, Int.ofNat 60927, Int.negSucc 118939, Int.negSucc 69013, Int.ofNat 25428, Int.ofNat 41603, Int.ofNat 10189,
    Int.negSucc 5006, Int.negSucc 4703, Int.negSucc 6397, Int.negSucc 3657, Int.ofNat 523, Int.ofNat 1109, Int.ofNat 1181, Int.ofNat 766,
    Int.ofNat 129, Int.negSucc 24, Int.negSucc 82, Int.negSucc 62, Int.negSucc 27, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 307918203262141, Int.ofNat 555899817484360, Int.negSucc 403549808646681, Int.ofNat 223370361135018, Int.negSucc 77903981954969, Int.negSucc 3371456234787, Int.ofNat 28000495118140, Int.negSucc 22286522892553,
    Int.ofNat 9915604927083, Int.negSucc 2017971174890, Int.negSucc 559369934021, Int.ofNat 609950714709, Int.negSucc 230838949522, Int.ofNat 43885872707, Int.ofNat 7134978266, Int.negSucc 22909674295,
    Int.ofNat 24338269711, Int.negSucc 13910203711, Int.ofNat 2291033326, Int.ofNat 2880499237, Int.negSucc 2546913095, Int.ofNat 667400152, Int.ofNat 518896669, Int.negSucc 868584233,
    Int.ofNat 718408593, Int.negSucc 285510224, Int.negSucc 182122861, Int.ofNat 446868179, Int.negSucc 324878726, Int.negSucc 3885853, Int.ofNat 206637030, Int.negSucc 193177697,
    Int.ofNat 20735093, Int.ofNat 115289875, Int.negSucc 77821849, Int.negSucc 10376233, Int.ofNat 39881159, Int.negSucc 26848398, Int.negSucc 5680970, Int.ofNat 21381874,
    Int.negSucc 4513625, Int.negSucc 8605824, Int.ofNat 3536634, Int.ofNat 1377177, Int.negSucc 1302583, Int.ofNat 828022, Int.ofNat 277756, Int.negSucc 932349,
    Int.negSucc 68942, Int.ofNat 577631, Int.ofNat 102477, Int.negSucc 261777, Int.negSucc 122032, Int.ofNat 59722, Int.ofNat 72007, Int.ofNat 21248,
    Int.negSucc 5517, Int.negSucc 12717, Int.negSucc 12669, Int.negSucc 6037, Int.ofNat 207, Int.ofNat 2434, Int.ofNat 2485, Int.ofNat 1372,
    Int.ofNat 333, Int.negSucc 72, Int.negSucc 166, Int.negSucc 118, Int.negSucc 58, Int.negSucc 24, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 181732685744727, Int.ofNat 370201865050273, Int.negSucc 374313307419391, Int.ofNat 344219902661345, Int.negSucc 265685871252973, Int.ofNat 157834851447306, Int.negSucc 58628620600458, Int.negSucc 3334572283312,
    Int.ofNat 24522018283979, Int.negSucc 20464367474829, Int.ofNat 9504748394250, Int.negSucc 1862037836670, Int.negSucc 895316901638, Int.ofNat 989578487452, Int.negSucc 468434705091, Int.ofNat 125577540002,
    Int.negSucc 6520823093, Int.negSucc 10362230632, Int.ofNat 2733348861, Int.ofNat 2632858590, Int.negSucc 2642930978, Int.ofNat 773545363, Int.ofNat 468052131, Int.negSucc 849131270,
    Int.ofNat 735663379, Int.negSucc 320460557, Int.negSucc 160063328, Int.ofNat 442140329, Int.negSucc 332277206, Int.ofNat 13272334, Int.ofNat 192094001, Int.negSucc 198582381,
    Int.ofNat 38100703, Int.ofNat 111649453, Int.negSucc 87873443, Int.negSucc 6244803, Int.ofNat 43697308, Int.negSucc 28570313, Int.negSucc 6783811, Int.ofNat 21518140,
    Int.negSucc 4147672, Int.negSucc 8296570, Int.ofNat 3319454, Int.ofNat 1105073, Int.negSucc 1150219, Int.ofNat 990861, Int.ofNat 181917, Int.negSucc 1023019,
    Int.negSucc 11968, Int.ofNat 629557, Int.ofNat 66532, Int.negSucc 290115, Int.negSucc 97875, Int.ofNat 70105, Int.ofNat 57915, Int.ofNat 22687,
    Int.negSucc 796, Int.negSucc 16943, Int.negSucc 12177, Int.negSucc 4519, Int.negSucc 760, Int.ofNat 2760, Int.ofNat 2593, Int.ofNat 1171,
    Int.ofNat 413, Int.negSucc 107, Int.negSucc 167, Int.negSucc 110, Int.negSucc 61, Int.negSucc 21, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3735279557032, Int.ofNat 39945880452645, Int.negSucc 148155974577827, Int.ofNat 242252917539083, Int.negSucc 263529388441124, Int.ofNat 207278787284285, Int.negSucc 114618580221599, Int.ofNat 34373922926742,
    Int.ofNat 8698250273529, Int.negSucc 18551274859453, Int.ofNat 12409717580673, Int.negSucc 4510139430855, Int.ofNat 301210356394, Int.ofNat 723617813197, Int.negSucc 499960528618, Int.ofNat 174297657244,
    Int.negSucc 24797126257, Int.negSucc 7545604463, Int.ofNat 3324844738, Int.ofNat 2233060958, Int.negSucc 2721655347, Int.ofNat 964036468, Int.ofNat 367799135, Int.negSucc 831975713,
    Int.ofNat 759652532, Int.negSucc 363170869, Int.negSucc 121883930, Int.ofNat 432555824, Int.negSucc 351138915, Int.ofNat 34651925, Int.ofNat 184527612, Int.negSucc 203168093,
    Int.ofNat 47708895, Int.ofNat 106394684, Int.negSucc 90054860, Int.negSucc 1839431, Int.ofNat 41719757, Int.negSucc 29895451, Int.negSucc 4631962, Int.ofNat 21397006,
    Int.negSucc 5254772, Int.negSucc 8007036, Int.ofNat 3656113, Int.ofNat 974605, Int.negSucc 1172985, Int.ofNat 1014268, Int.ofNat 135028, Int.negSucc 1016270,
    Int.ofNat 26988, Int.ofNat 623990, Int.ofNat 46473, Int.negSucc 290215, Int.negSucc 91698, Int.ofNat 72516, Int.ofNat 58581, Int.ofNat 21080,
    Int.negSucc 2377, Int.negSucc 16656, Int.negSucc 11938, Int.negSucc 4450, Int.negSucc 485, Int.ofNat 2796, Int.ofNat 2545, Int.ofNat 1146,
    Int.ofNat 380, Int.negSucc 115, Int.negSucc 167, Int.negSucc 109, Int.negSucc 59, Int.negSucc 21, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 169788271668892, Int.negSucc 292875462334359, Int.ofNat 174317221899284, Int.negSucc 35922720887754, Int.negSucc 69126890721663, Int.ofNat 113194032131338, Int.negSucc 102250837255102, Int.ofNat 63605651632135,
    Int.negSucc 25330692021243, Int.ofNat 2196699873477, Int.ofNat 5543862263742, Int.negSucc 4819050175964, Int.ofNat 2123239992778, Int.negSucc 405490377466, Int.negSucc 120202445035, Int.ofNat 109846724067,
    Int.negSucc 25720545549, Int.negSucc 5790214791, Int.ofNat 4065063923, Int.ofNat 1640681275, Int.negSucc 2752052057, Int.ofNat 1224738308, Int.ofNat 205582388, Int.negSucc 802349066,
    Int.ofNat 789097325, Int.negSucc 416998758, Int.negSucc 65647853, Int.ofNat 413958868, Int.negSucc 378205168, Int.ofNat 64747345, Int.ofNat 177431652, Int.negSucc 208601961,
    Int.ofNat 55737377, Int.ofNat 99131401, Int.negSucc 88546430, Int.ofNat 3666992, Int.ofNat 36241576, Int.negSucc 31306771, Int.negSucc 324908, Int.ofNat 21146530,
    Int.negSucc 7350434, Int.negSucc 7708085, Int.ofNat 4345159, Int.ofNat 928359, Int.negSucc 1290777, Int.ofNat 942319, Int.ofNat 105005, Int.negSucc 939590,
    Int.ofNat 63150, Int.ofNat 576524, Int.ofNat 32413, Int.negSucc 269667, Int.negSucc 95932, Int.ofNat 68977, Int.ofNat 69156, Int.ofNat 17475,
    Int.negSucc 8601, Int.negSucc 13194, Int.negSucc 11755, Int.negSucc 5454, Int.ofNat 714, Int.ofNat 2632, Int.ofNat 2363, Int.ofNat 1256,
    Int.ofNat 255, Int.negSucc 104, Int.negSucc 165, Int.negSucc 112, Int.negSucc 52, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 231351691374487, Int.negSucc 445904427370883, Int.ofNat 391116344084032, Int.negSucc 294836821112038, Int.ofNat 171046407629097, Int.negSucc 52690640902203, Int.negSucc 26985156755984, Int.ofNat 55727620210257,
    Int.negSucc 46574713194898, Int.ofNat 23850153529796, Int.negSucc 5890401047560, Int.negSucc 1860732719350, Int.ofNat 2676897853366, Int.negSucc 1334688814568, Int.ofNat 327440412439, Int.negSucc 2615482396,
    Int.negSucc 16333814951, Int.negSucc 4180726421, Int.ofNat 4863054034, Int.ofNat 777452394, Int.negSucc 2698419272, Int.ofNat 1527038594, Int.negSucc 25815714, Int.negSucc 733026044,
    Int.ofNat 818391081, Int.negSucc 487812089, Int.ofNat 9046955, Int.ofNat 381342169, Int.negSucc 404861399, Int.ofNat 107832924, Int.ofNat 158908035, Int.negSucc 215657837,
    Int.ofNat 72448587, Int.ofNat 89048662, Int.negSucc 90406440, Int.ofNat 10913668, Int.ofNat 31432576, Int.negSucc 32854985, Int.ofNat 3982049, Int.ofNat 20488788,
    Int.negSucc 9460726, Int.negSucc 7079010, Int.ofNat 5004820, Int.ofNat 723957, Int.negSucc 1375179, Int.ofNat 930449, Int.ofNat 53320, Int.negSucc 887231,
    Int.ofNat 111799, Int.ofNat 543589, Int.ofNat 9978, Int.negSucc 259967, Int.negSucc 93530, Int.ofNat 71870, Int.ofNat 75019, Int.ofNat 12331,
    Int.negSucc 12674, Int.negSucc 10700, Int.negSucc 11830, Int.negSucc 5746, Int.ofNat 1678, Int.ofNat 2476, Int.ofNat 2250, Int.ofNat 1287,
    Int.ofNat 146, Int.negSucc 98, Int.negSucc 165, Int.negSucc 112, Int.negSucc 47, Int.negSucc 21, Int.negSucc 5, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 127498569741189, Int.negSucc 271067013269908, Int.ofNat 300127524496062, Int.negSucc 302174387554015, Int.ofNat 252083133652092, Int.negSucc 160770845214469, Int.ofNat 64987881945338, Int.ofNat 1251413302929,
    Int.negSucc 27291221680901, Int.ofNat 24804473721336, Int.negSucc 12571993214121, Int.ofNat 3063692208301, Int.ofNat 724618445236, Int.negSucc 1018066589569, Int.ofNat 426136426211, Int.negSucc 68256038099,
    Int.negSucc 7807461020, Int.negSucc 1701244895, Int.ofNat 5403551759, Int.negSucc 401174073, Int.negSucc 2483104097, Int.ofNat 1832775100, Int.negSucc 327416502, Int.negSucc 597548766,
    Int.ofNat 834565593, Int.negSucc 578986586, Int.ofNat 103851946, Int.ofNat 330771056, Int.negSucc 422605945, Int.ofNat 165305174, Int.ofNat 118236075, Int.negSucc 222765706,
    Int.ofNat 106655963, Int.ofNat 73942929, Int.negSucc 101732637, Int.ofNat 21294965, Int.ofNat 31049908, Int.negSucc 34969947, Int.ofNat 6213668, Int.ofNat 19312616,
    Int.negSucc 10556434, Int.negSucc 5863581, Int.ofNat 5172906, Int.ofNat 144008, Int.negSucc 1233544, Int.ofNat 1121400, Int.negSucc 100565, Int.negSucc 943829,
    Int.ofNat 213237, Int.ofNat 572311, Int.negSucc 48449, Int.negSucc 283676, Int.negSucc 62703, Int.ofNat 86849, Int.ofNat 62070, Int.ofNat 9104,
    Int.negSucc 9737, Int.negSucc 13416, Int.negSucc 11491, Int.negSucc 4097, Int.ofNat 1319, Int.ofNat 2660, Int.ofNat 2296, Int.ofNat 1074,
    Int.ofNat 150, Int.negSucc 126, Int.negSucc 167, Int.negSucc 103, Int.negSucc 46, Int.negSucc 19, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 47733997877513, Int.ofNat 70855318844931, Int.negSucc 8593374791049, Int.negSucc 62448466835105, Int.ofNat 111035420848385, Int.negSucc 119841231886407, Int.ofNat 93196709730870, Int.negSucc 51239986059748,
    Int.ofNat 15366351051512, Int.ofNat 3764486840387, Int.negSucc 8012993732166, Int.ofNat 5203314110148, Int.negSucc 1806308874223, Int.ofNat 164966140701, Int.ofNat 140155108304, Int.negSucc 48399137976,
    Int.negSucc 6582091530, Int.ofNat 1951184075, Int.ofNat 5033111993, Int.negSucc 1782746101, Int.negSucc 1953775013, Int.ofNat 2091784428, Int.negSucc 694181091, Int.negSucc 391439347,
    Int.ofNat 811619956, Int.negSucc 671213186, Int.ofNat 220672065, Int.ofNat 258214405, Int.negSucc 428634649, Int.ofNat 224707070, Int.ofNat 64500274, Int.negSucc 217999136,
    Int.ofNat 142815004, Int.ofNat 49112428, Int.negSucc 109856449, Int.ofNat 35210818, Int.ofNat 28054590, Int.negSucc 37262467, Int.ofNat 9405186, Int.ofNat 17609619,
    Int.negSucc 11748103, Int.negSucc 4328609, Int.ofNat 5224793, Int.negSucc 526976, Int.negSucc 991573, Int.ofNat 1311990, Int.negSucc 311665, Int.negSucc 984613,
    Int.ofNat 345499, Int.ofNat 590625, Int.negSucc 124427, Int.negSucc 302756, Int.negSucc 22301, Int.ofNat 99759, Int.ofNat 45409, Int.ofNat 7304,
    Int.negSucc 6530, Int.negSucc 17091, Int.negSucc 10554, Int.negSucc 2211, Int.ofNat 709, Int.ofNat 2971, Int.ofNat 2318, Int.ofNat 803,
    Int.ofNat 181, Int.negSucc 168, Int.negSucc 166, Int.negSucc 91, Int.negSucc 46, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 131508597763682, Int.ofNat 251939290448090, Int.negSucc 215640784447173, Int.ofNat 151992022385712, Int.negSucc 71672467462419, Int.negSucc 1484525969917, Int.ofNat 44863903216900, Int.negSucc 52408630244330,
    Int.ofNat 36350976457886, Int.negSucc 15408089229123, Int.ofNat 1796500860064, Int.ofNat 2710730090188, Int.negSucc 2236281035208, Int.ofNat 848223305221, Int.negSucc 137707926349, Int.negSucc 3486606082,
    Int.negSucc 7037881108, Int.ofNat 5323034129, Int.ofNat 3337231176, Int.negSucc 2927000364, Int.negSucc 1007794718, Int.ofNat 2185427484, Int.negSucc 1114201630, Int.negSucc 110170930,
    Int.ofNat 733253203, Int.negSucc 742160526, Int.ofNat 355262901, Int.ofNat 157294850, Int.negSucc 421636992, Int.ofNat 282771773, Int.ofNat 7019672, Int.negSucc 201339219,
    Int.ofNat 169546742, Int.ofNat 18262493, Int.negSucc 107394788, Int.ofNat 49132624, Int.ofNat 19033483, Int.negSucc 37966586, Int.ofNat 14892394, Int.ofNat 14914979,
    Int.negSucc 13571350, Int.negSucc 2535649, Int.ofNat 5407680, Int.negSucc 1125661, Int.negSucc 772958, Int.ofNat 1370979, Int.negSucc 517252, Int.negSucc 925265,
    Int.ofNat 474304, Int.ofNat 548730, Int.negSucc 194751, Int.negSucc 291219, Int.ofNat 9109, Int.ofNat 102118, Int.ofNat 37935, Int.ofNat 4870,
    Int.negSucc 8196, Int.negSucc 17610, Int.negSucc 9294, Int.negSucc 1548, Int.ofNat 935, Int.ofNat 3122, Int.ofNat 2161, Int.ofNat 672,
    Int.ofNat 138, Int.negSucc 192, Int.negSucc 159, Int.negSucc 84, Int.negSucc 43, Int.negSucc 12, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 93269590006431, Int.ofNat 191460219951383, Int.negSucc 196881416407836, Int.ofNat 183854332914052, Int.negSucc 142316403344908, Int.ofNat 81572321852503, Int.negSucc 23767816006999, Int.negSucc 12428420162946,
    Int.ofNat 23089431805009, Int.negSucc 17390786526024, Int.ofNat 7703633483100, Int.negSucc 1359004418338, Int.negSucc 708625137155, Int.ofNat 608469286547, Int.negSucc 181428374947, Int.ofNat 13031816535,
    Int.negSucc 2922310870, Int.ofNat 6495132214, Int.ofNat 741443767, Int.negSucc 3331075092, Int.ofNat 223597125, Int.ofNat 1957380091, Int.negSucc 1516586007, Int.ofNat 261364291,
    Int.ofNat 575635653, Int.negSucc 772291938, Int.ofNat 497586473, Int.ofNat 22148840, Int.negSucc 389294989, Int.ofNat 334520093, Int.negSucc 57295684, Int.negSucc 168511562,
    Int.ofNat 185279674, Int.negSucc 19764015, Int.negSucc 92879960, Int.ofNat 63005152, Int.ofNat 3579035, Int.negSucc 37060074, Int.ofNat 22607164, Int.ofNat 11386827,
    Int.negSucc 15935963, Int.negSucc 670843, Int.ofNat 5708361, Int.negSucc 1520786, Int.negSucc 604316, Int.ofNat 1224481, Int.negSucc 687296, Int.negSucc 728157,
    Int.ofNat 577854, Int.ofNat 428647, Int.negSucc 245552, Int.negSucc 242118, Int.ofNat 23566, Int.ofNat 93248, Int.ofNat 43078, Int.ofNat 114,
    Int.negSucc 15209, Int.negSucc 13759, Int.negSucc 8212, Int.negSucc 2247, Int.ofNat 2249, Int.ofNat 2951, Int.ofNat 1844, Int.ofNat 711,
    Int.negSucc 4, Int.negSucc 185, Int.negSucc 149, Int.negSucc 83, Int.negSucc 34, Int.negSucc 12, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6904610407287, Int.negSucc 2840735017979, Int.negSucc 25295253521150, Int.ofNat 57834394247660, Int.negSucc 79242220037248, Int.ofNat 79349813641291, Int.negSucc 59500515478516, Int.ofNat 31198463149135,
    Int.negSucc 7741863431330, Int.negSucc 4119351618018, Int.ofNat 6013319450585, Int.negSucc 3555335660488, Int.ofNat 1144543979594, Int.negSucc 117252232479, Int.negSucc 38248343985, Int.negSucc 917490297,
    Int.ofNat 4890114346, Int.ofNat 4468859193, Int.negSucc 1703889898, Int.negSucc 2710516978, Int.ofNat 1403198738, Int.ofNat 1313373495, Int.negSucc 1772072368, Int.ofNat 711153930,
    Int.ofNat 321214723, Int.negSucc 743167853, Int.ofNat 626111401, Int.negSucc 145583924, Int.negSucc 317888745, Int.ofNat 378425855, Int.negSucc 134053196, Int.negSucc 125639910,
    Int.ofNat 196859660, Int.negSucc 57360862, Int.negSucc 74648729, Int.ofNat 71975913, Int.negSucc 11702917, Int.negSucc 32200957, Int.ofNat 28817328, Int.ofNat 5883623,
    Int.negSucc 17235123, Int.ofNat 1929661, Int.ofNat 5593479, Int.negSucc 2132747, Int.negSucc 361114, Int.ofNat 1131956, Int.negSucc 832482, Int.negSucc 547313,
    Int.ofNat 653780, Int.ofNat 319737, Int.negSucc 286092, Int.negSucc 203803, Int.ofNat 40716, Int.ofNat 92240, Int.ofNat 41633, Int.negSucc 7317,
    Int.negSucc 18180, Int.negSucc 10687, Int.negSucc 7849, Int.negSucc 2013, Int.ofNat 3247, Int.ofNat 2666, Int.ofNat 1632, Int.ofNat 672,
    Int.negSucc 128, Int.negSucc 171, Int.negSucc 143, Int.negSucc 79, Int.negSucc 26, Int.negSucc 11, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 70684330182155, Int.negSucc 135703280635552, Int.ofNat 116100668821200, Int.negSucc 79796229769068, Int.ofNat 32530125943531, Int.ofNat 10676795776956, Int.negSucc 35105386490748, Int.ofNat 36882125359747,
    Int.negSucc 24276467381813, Int.ofNat 9665431736470, Int.negSucc 744590865136, Int.negSucc 1899994098452, Int.ofNat 1397927585638, Int.negSucc 489185197155, Int.ofNat 84825622080, Int.negSucc 14508700096,
    Int.ofNat 9474368097, Int.ofNat 332480168, Int.negSucc 2640741285, Int.negSucc 1294827747, Int.ofNat 2063374513, Int.ofNat 320551662, Int.negSucc 1709029315, Int.ofNat 1175860223,
    Int.negSucc 52355330, Int.negSucc 630059124, Int.ofNat 716202826, Int.negSucc 332971949, Int.negSucc 190711234, Int.ofNat 395039655, Int.negSucc 228454767, Int.negSucc 60570394,
    Int.ofNat 206722230, Int.negSucc 100921381, Int.negSucc 55451348, Int.ofNat 79735732, Int.negSucc 24246144, Int.negSucc 25529852, Int.ofNat 31729779, Int.negSucc 542181,
    Int.negSucc 16450809, Int.ofNat 4870279, Int.ofNat 4564789, Int.negSucc 2868654, Int.ofNat 179186, Int.ofNat 1100207, Int.negSucc 1051572, Int.negSucc 404893,
    Int.ofNat 750720, Int.ofNat 235529, Int.negSucc 344623, Int.negSucc 179063, Int.ofNat 78005, Int.ofNat 95063, Int.ofNat 24938, Int.negSucc 11895,
    Int.negSucc 15308, Int.negSucc 11618, Int.negSucc 7084, Int.negSucc 281, Int.ofNat 3107, Int.ofNat 2595, Int.ofNat 1551, Int.ofNat 441,
    Int.negSucc 150, Int.negSucc 178, Int.negSucc 137, Int.negSucc 66, Int.negSucc 23, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52030063848920, Int.negSucc 106498789087207, Int.ofNat 109055230273860, Int.negSucc 101888650980046, Int.ofNat 79387610175244, Int.negSucc 46000203084501, Int.ofNat 13529697989846, Int.ofNat 7353553965057,
    Int.negSucc 13798547666863, Int.ofNat 10609351387604, Int.negSucc 4893366612058, Int.ofNat 1067091776252, Int.ofNat 236556831507, Int.negSucc 255903704829, Int.ofNat 72291222110, Int.negSucc 9605812184,
    Int.ofNat 7345744646, Int.negSucc 2976116529, Int.negSucc 1766877901, Int.ofNat 69058885, Int.ofNat 1972869931, Int.negSucc 700498086, Int.negSucc 1221403599, Int.ofNat 1485968468,
    Int.negSucc 526573603, Int.negSucc 388344158, Int.ofNat 733384750, Int.negSucc 513314097, Int.negSucc 15484518, Int.ofNat 358810267, Int.negSucc 310825997, Int.ofNat 29857938,
    Int.ofNat 191325483, Int.negSucc 143611831, Int.negSucc 24014887, Int.ofNat 80739564, Int.negSucc 38017554, Int.negSucc 14946621, Int.ofNat 32615279, Int.negSucc 8142815,
    Int.negSucc 14102001, Int.ofNat 7931586, Int.ofNat 2903803, Int.negSucc 3534463, Int.ofNat 861419, Int.ofNat 1022332, Int.negSucc 1266114, Int.negSucc 246012,
    Int.ofNat 830060, Int.ofNat 145784, Int.negSucc 400138, Int.negSucc 151133, Int.ofNat 122017, Int.ofNat 94914, Int.ofNat 1362, Int.negSucc 13609,
    Int.negSucc 10112, Int.negSucc 14486, Int.negSucc 5666, Int.ofNat 1963, Int.ofNat 2328, Int.ofNat 2694, Int.ofNat 1473, Int.ofNat 123,
    Int.negSucc 105, Int.negSucc 202, Int.negSucc 128, Int.negSucc 50, Int.negSucc 23, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6933530850086, Int.ofNat 8642715943720, Int.ofNat 5746286146977, Int.negSucc 24721292430273, Int.ofNat 40409194165453, Int.negSucc 45232541232947, Int.ofNat 37216839735987, Int.negSucc 21658502888570,
    Int.ofNat 6963026758467, Int.ofNat 1411349867130, Int.negSucc 3432677639952, Int.ofNat 2288760398319, Int.negSucc 862996376074, Int.ofNat 180241938907, Int.negSucc 22795258432, Int.ofNat 7539211556,
    Int.ofNat 1387612492, Int.negSucc 3910560770, Int.negSucc 56602386, Int.ofNat 754762302, Int.ofNat 1337303545, Int.negSucc 1403082925, Int.negSucc 405487534, Int.ofNat 1470139277,
    Int.negSucc 996737647, Int.negSucc 1526461, Int.ofNat 634927299, Int.negSucc 655158473, Int.ofNat 194124525, Int.ofNat 259286145, Int.negSucc 360291175, Int.ofNat 138453109,
    Int.ofNat 141973172, Int.negSucc 178906608, Int.ofNat 20925983, Int.ofNat 74034592, Int.negSucc 52861891, Int.negSucc 2211829, Int.ofNat 31574386, Int.negSucc 15084133,
    Int.negSucc 10411258, Int.ofNat 9983642, Int.ofNat 757288, Int.negSucc 3569507, Int.ofNat 1627135, Int.ofNat 637382, Int.negSucc 1460082, Int.ofNat 59649,
    Int.ofNat 884209, Int.negSucc 23767, Int.negSucc 439633, Int.negSucc 76681, Int.ofNat 153909, Int.ofNat 72764, Int.negSucc 11868, Int.negSucc 11071,
    Int.negSucc 10984, Int.negSucc 14728, Int.negSucc 3074, Int.ofNat 2553, Int.ofNat 2183, Int.ofNat 2752, Int.ofNat 1156, Int.negSucc 32,
    Int.negSucc 107, Int.negSucc 214, Int.negSucc 110, Int.negSucc 41, Int.negSucc 21, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38872898817561, Int.ofNat 75452809348860, Int.negSucc 66452321184695, Int.ofNat 47725655309051, Int.negSucc 21343786506068, Int.negSucc 4264693818379, Int.ofNat 19828005886473, Int.negSucc 22062622487331,
    Int.ofNat 15210076137487, Int.negSucc 6566902389026, Int.ofNat 1008110657475, Int.ofNat 838829933137, Int.negSucc 724647245625, Int.ofNat 276260211611, Int.negSucc 62602479036, Int.ofNat 15347781720,
    Int.negSucc 3807376852, Int.negSucc 2526101622, Int.ofNat 1442885867, Int.ofNat 581291866, Int.ofNat 525618841, Int.negSucc 1576980068, Int.ofNat 508938215, Int.ofNat 1037954324,
    Int.negSucc 1298882940, Int.ofNat 490476827, Int.ofNat 378932612, Int.negSucc 707196753, Int.ofNat 406808762, Int.ofNat 90658040, Int.negSucc 344548470, Int.ofNat 246197552,
    Int.ofNat 46127235, Int.negSucc 189811084, Int.ofNat 81359990, Int.ofNat 51634425, Int.negSucc 69007716, Int.ofNat 14950757, Int.ofNat 29384495, Int.negSucc 21622414,
    Int.negSucc 6345746, Int.ofNat 10923869, Int.negSucc 1148940, Int.negSucc 2913173, Int.ofNat 2050573, Int.negSucc 64732, Int.negSucc 1409613, Int.ofNat 504908,
    Int.ofNat 797585, Int.negSucc 261394, Int.negSucc 403512, Int.ofNat 30519, Int.ofNat 146591, Int.ofNat 41608, Int.negSucc 7448, Int.negSucc 12501,
    Int.negSucc 16582, Int.negSucc 9756, Int.negSucc 1302, Int.ofNat 1688, Int.ofNat 3147, Int.ofNat 2391, Int.ofNat 712, Int.ofNat 13,
    Int.negSucc 204, Int.negSucc 191, Int.negSucc 88, Int.negSucc 39, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26398183214609, Int.ofNat 54433910562998, Int.negSucc 56936954684991, Int.ofNat 55053229188663, Int.negSucc 45112477068227, Int.ofNat 28402061984248, Int.negSucc 10656292479934, Int.negSucc 1958822531989,
    Int.ofNat 6899180902452, Int.negSucc 6031730873969, Int.ofNat 3135345146567, Int.negSucc 926833089325, Int.ofNat 43305792883, Int.ofNat 78660612359, Int.negSucc 28968561967, Int.ofNat 8390050142,
    Int.negSucc 5276752498, Int.ofNat 247238200, Int.ofNat 1716225900, Int.negSucc 165894817, Int.ofNat 7224578, Int.negSucc 1234256139, Int.ofNat 1176888111, Int.ofNat 268698785,
    Int.negSucc 1243575970, Int.ofNat 949064948, Int.negSucc 39839419, Int.negSucc 617337710, Int.ofNat 580449277, Int.negSucc 114729000, Int.negSucc 264350675, Int.ofNat 311243805,
    Int.negSucc 64526771, Int.negSucc 157778724, Int.ofNat 127804152, Int.ofNat 11154002, Int.negSucc 70359219, Int.ofNat 34889323, Int.ofNat 19651031, Int.negSucc 26868454,
    Int.ofNat 161391, Int.ofNat 10850477, Int.negSucc 3434890, Int.negSucc 1971014, Int.ofNat 2336576, Int.negSucc 737523, Int.negSucc 1198885, Int.ofNat 873307,
    Int.ofNat 615856, Int.negSucc 450561, Int.negSucc 325592, Int.ofNat 116747, Int.ofNat 128807, Int.ofNat 17585, Int.negSucc 5617, Int.negSucc 15611,
    Int.negSucc 18603, Int.negSucc 5088, Int.negSucc 499, Int.ofNat 1413, Int.ofNat 3902, Int.ofNat 1826, Int.ofNat 392, Int.ofNat 40,
    Int.negSucc 294, Int.negSucc 151, Int.negSucc 73, Int.negSucc 36, Int.negSucc 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 10742827403093, Int.negSucc 18708030805769, Int.ofNat 10080831087871, Int.ofNat 3564427457357, Int.negSucc 17909865128210, Int.ofNat 26528362609085, Int.negSucc 25643194800041, Int.ofNat 17253484988333,
    Int.negSucc 7211835143245, Int.ofNat 447759661566, Int.ofNat 1904867166620, Int.negSucc 1601251014484, Int.ofNat 721269882564, Int.negSucc 203395569478, Int.ofNat 40624279752, Int.negSucc 6596988576,
    Int.negSucc 2515232362, Int.ofNat 2368937118, Int.ofNat 541622853, Int.negSucc 650731549, Int.negSucc 40462219, Int.negSucc 702436776, Int.ofNat 1384936474, Int.negSucc 558315395,
    Int.negSucc 775461262, Int.ofNat 1176813270, Int.negSucc 548072568, Int.negSucc 332404822, Int.ofNat 660023092, Int.negSucc 346249725, Int.negSucc 118510883, Int.ofNat 330196733,
    Int.negSucc 174750278, Int.negSucc 93492335, Int.ofNat 152418894, Int.negSucc 35938902, Int.negSucc 56577006, Int.ofNat 51083356, Int.ofNat 4139291, Int.negSucc 28256466,
    Int.ofNat 7829688, Int.ofNat 9048232, Int.negSucc 5562655, Int.negSucc 644759, Int.ofNat 2335846, Int.negSucc 1340165, Int.negSucc 806272, Int.ofNat 1118447,
    Int.ofNat 342255, Int.negSucc 561422, Int.negSucc 210445, Int.ofNat 166675, Int.ofNat 105625, Int.ofNat 5573, Int.negSucc 11516, Int.negSucc 19147,
    Int.negSucc 14441, Int.negSucc 3208, Int.negSucc 401, Int.ofNat 2575, Int.ofNat 3676, Int.ofNat 1306, Int.ofNat 296, Int.negSucc 90,
    Int.negSucc 294, Int.negSucc 120, Int.negSucc 66, Int.negSucc 26, Int.negSucc 4, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23183105618526, Int.negSucc 45805014820239, Int.ofNat 42566250667277, Int.negSucc 33926906176042, Int.ofNat 19758357920651, Int.negSucc 4068109569246, Int.negSucc 7460994162283, Int.ofNat 11611853369094,
    Int.negSucc 9552735565526, Int.ofNat 5116043391665, Int.negSucc 1591593346317, Int.ofNat 16310556566, Int.ofNat 253274254749, Int.negSucc 127905128947, Int.ofNat 34348252037, Int.negSucc 7945798091,
    Int.ofNat 319930402, Int.ofNat 2452498793, Int.negSucc 972678177, Int.negSucc 322620023, Int.ofNat 46639538, Int.negSucc 250478227, Int.ofNat 1160935873, Int.negSucc 1150961958,
    Int.negSucc 13427409, Int.ofNat 1009423359, Int.negSucc 964886256, Int.ofNat 131223364, Int.ofNat 551461724, Int.negSucc 532416815, Int.ofNat 94883516, Int.ofNat 264031187,
    Int.negSucc 259141831, Int.ofNat 8649230, Int.ofNat 138613710, Int.negSucc 84748515, Int.negSucc 22380507, Int.ofNat 59807161, Int.negSucc 17667486, Int.negSucc 24630601,
    Int.ofNat 16389950, Int.ofNat 5564205, Int.negSucc 7487586, Int.ofNat 780393, Int.ofNat 2166254, Int.negSucc 1660468, Int.negSucc 360875, Int.ofNat 1127722,
    Int.ofNat 65440, Int.negSucc 547604, Int.negSucc 108085, Int.ofNat 170904, Int.ofNat 100038, Int.negSucc 816, Int.negSucc 31173, Int.negSucc 15971,
    Int.negSucc 5540, Int.negSucc 6316, Int.ofNat 782, Int.ofNat 4694, Int.ofNat 2177, Int.ofNat 1182, Int.ofNat 284, Int.negSucc 358,
    Int.negSucc 183, Int.negSucc 121, Int.negSucc 57, Int.negSucc 12, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10277154670437, Int.negSucc 21759226926466, Int.ofNat 24448614349853, Int.negSucc 26272205303659, Int.ofNat 24759325651498, Int.negSucc 19061830810003, Int.ofNat 10837090308008, Int.negSucc 3238158197922,
    Int.negSucc 1297430727316, Int.ofNat 2493102754342, Int.negSucc 1780134886760, Int.ofNat 762654808909, Int.negSucc 187323047947, Int.ofNat 16478788359, Int.ofNat 2652973060, Int.negSucc 2030569123,
    Int.ofNat 1075572366, Int.ofNat 1344041741, Int.negSucc 1688425745, Int.ofNat 466025123, Int.negSucc 84308196, Int.ofNat 79424292, Int.ofNat 666821153, Int.negSucc 1301469033,
    Int.ofNat 749636348, Int.ofNat 439973220, Int.negSucc 1076015819, Int.ofNat 643344314, Int.ofNat 226696194, Int.negSucc 601478972, Int.ofNat 331998692, Int.ofNat 126871185,
    Int.negSucc 297607160, Int.ofNat 110795028, Int.ofNat 95856666, Int.negSucc 110201337, Int.ofNat 16139111, Int.ofNat 50397861, Int.negSucc 35038334, Int.negSucc 12236060,
    Int.ofNat 21002860, Int.negSucc 1088853, Int.negSucc 7591006, Int.ofNat 3093745, Int.ofNat 1442695, Int.negSucc 2176603, Int.ofNat 186341, Int.ofNat 1187154,
    Int.negSucc 221917, Int.negSucc 571903, Int.ofNat 10024, Int.ofNat 212612, Int.ofNat 69011, Int.negSucc 30868, Int.negSucc 29080, Int.negSucc 7769,
    Int.negSucc 7009, Int.negSucc 5517, Int.ofNat 3477, Int.ofNat 4215, Int.ofNat 1568, Int.ofNat 1126, Int.negSucc 13, Int.negSucc 401,
    Int.negSucc 122, Int.negSucc 122, Int.negSucc 38, Int.negSucc 6, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10057110507241, Int.ofNat 18636884456444, Int.negSucc 13552792020522, Int.ofNat 4451218144693, Int.ofNat 6411994919485, Int.negSucc 14481174075800, Int.ofNat 16284134956936, Int.negSucc 12249870370027,
    Int.ofNat 6011162610721, Int.negSucc 1215213067461, Int.negSucc 830533673075, Int.ofNat 953438560983, Int.negSucc 488630425813, Int.ofNat 154729407007, Int.negSucc 33373637375, Int.ofNat 5126016173,
    Int.ofNat 510890459, Int.ofNat 110132780, Int.negSucc 1505684315, Int.ofNat 1144365024, Int.negSucc 452412766, Int.ofNat 361287759, Int.ofNat 85056189, Int.negSucc 1000529453,
    Int.ofNat 1212603427, Int.negSucc 347654811, Int.negSucc 741847964, Int.ofNat 984289257, Int.negSucc 286338449, Int.negSucc 442522544, Int.ofNat 535117129, Int.negSucc 109361120,
    Int.negSucc 264421067, Int.ofNat 219594045, Int.ofNat 21736306, Int.negSucc 120397911, Int.ofNat 55244382, Int.ofNat 31560408, Int.negSucc 44878867, Int.ofNat 2771351,
    Int.ofNat 20032921, Int.negSucc 7600003, Int.negSucc 5137271, Int.ofNat 4802602, Int.negSucc 156193, Int.negSucc 2270025, Int.ofNat 985913, Int.ofNat 1028636,
    Int.negSucc 594088, Int.negSucc 497793, Int.ofNat 175191, Int.ofNat 213896, Int.ofNat 9270, Int.negSucc 45072, Int.negSucc 15454, Int.negSucc 6757,
    Int.negSucc 9539, Int.negSucc 1195, Int.ofNat 4593, Int.ofNat 2900, Int.ofNat 1764, Int.ofNat 749, Int.negSucc 332, Int.negSucc 271,
    Int.negSucc 143, Int.negSucc 97, Int.negSucc 18, Int.negSucc 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 17157620487661, Int.ofNat 34378144695021, Int.negSucc 33190874135398, Int.ofNat 28138344173857, Int.negSucc 18411841324010, Int.ofNat 6554079724660, Int.ofNat 3081792733839, Int.negSucc 7515734154662,
    Int.ofNat 7005140069135, Int.negSucc 4148144611822, Int.ofNat 1529041185473, Int.negSucc 200223056097, Int.negSucc 126851432122, Int.ofNat 85789006293, Int.negSucc 25488040652, Int.ofNat 5084060940,
    Int.ofNat 7569270, Int.negSucc 831746809, Int.negSucc 541455579, Int.ofNat 1288647476, Int.negSucc 885395349, Int.ofNat 627279095, Int.negSucc 442644146, Int.negSucc 358803540,
    Int.ofNat 1156236288, Int.negSucc 1009256162, Int.negSucc 27301005, Int.ofNat 901087390, Int.negSucc 755285793, Int.negSucc 28475565, Int.ofNat 534384879, Int.negSucc 366718629,
    Int.negSucc 100573921, Int.ofNat 268606754, Int.negSucc 87665480, Int.negSucc 86488287, Int.ofNat 88785734, Int.negSucc 3625169, Int.negSucc 44395972, Int.ofNat 20500234,
    Int.ofNat 13563834, Int.negSucc 13323508, Int.negSucc 954039, Int.ofNat 5646322, Int.negSucc 1971458, Int.negSucc 1918612, Int.ofNat 1666129, Int.ofNat 687244,
    Int.negSucc 872670, Int.negSucc 355888, Int.ofNat 312903, Int.ofNat 194276, Int.negSucc 55390, Int.negSucc 54635, Int.ofNat 6468, Int.negSucc 8289,
    Int.negSucc 14220, Int.ofNat 5548, Int.ofNat 4653, Int.ofNat 927, Int.ofNat 2545, Int.ofNat 106, Int.negSucc 572, Int.negSucc 55,
    Int.negSucc 216, Int.negSucc 47, Int.negSucc 8, Int.negSucc 12, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2055133156204, Int.negSucc 2877158119962, Int.negSucc 1175196766353, Int.ofNat 7867573072361, Int.negSucc 14770040943983, Int.ofNat 18089307105214, Int.negSucc 15810559324096, Int.ofNat 9572469108119,
    Int.negSucc 3147780814275, Int.negSucc 680692985250, Int.ofNat 1664004760840, Int.negSucc 1171637937334, Int.ofNat 505320574980, Int.negSucc 147178572084, Int.ofNat 31014888562, Int.negSucc 4982508642,
    Int.ofNat 783386988, Int.negSucc 1057169437, Int.ofNat 636977695, Int.ofNat 586550566, Int.negSucc 1014325620, Int.ofNat 859662888, Int.negSucc 793437180, Int.ofNat 341158567,
    Int.ofNat 601756364, Int.negSucc 1200215739, Int.ofNat 744279638, Int.ofNat 361101170, Int.negSucc 918279533, Int.ofNat 480521031, Int.ofNat 278333832, Int.negSucc 520676250,
    Int.ofNat 144273656, Int.ofNat 223322609, Int.negSucc 186418162, Int.negSucc 18700148, Int.ofNat 97642307, Int.negSucc 39149521, Int.negSucc 29460439, Int.ofNat 31121037,
    Int.ofNat 1701427, Int.negSucc 13883434, Int.ofNat 4518931, Int.ofNat 3991943, Int.negSucc 3849717, Int.negSucc 541991, Int.ofNat 2227347, Int.negSucc 81978,
    Int.negSucc 1081617, Int.negSucc 4136, Int.ofNat 424721, Int.ofNat 61747, Int.negSucc 102294, Int.negSucc 13622, Int.ofNat 7493, Int.negSucc 20383,
    Int.negSucc 4477, Int.ofNat 7997, Int.ofNat 1506, Int.ofNat 2048, Int.ofNat 2112, Int.negSucc 628, Int.negSucc 338, Int.negSucc 79,
    Int.negSucc 209, Int.negSucc 4, Int.negSucc 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6998126177052, Int.negSucc 13720247683823, Int.ofNat 12467490256737, Int.negSucc 9465362463588, Int.ofNat 4656239851556, Int.ofNat 704092420677, Int.negSucc 4652739371056, Int.ofNat 5919879585416,
    Int.negSucc 4811515079977, Int.ofNat 2753719119222, Int.negSucc 1073640682145, Int.ofNat 233397413082, Int.ofNat 6603861118, Int.negSucc 22487553971, Int.ofNat 8558671382, Int.negSucc 2781673140,
    Int.ofNat 985104865, Int.negSucc 977490151, Int.ofNat 1238202727, Int.negSucc 506353648, Int.negSucc 446946462, Int.ofNat 817557432, Int.negSucc 968275230, Int.ofNat 878435746,
    Int.negSucc 186597125, Int.negSucc 800100500, Int.ofNat 1170439532, Int.negSucc 447955453, Int.negSucc 580915479, Int.ofNat 840382853, Int.negSucc 225016602, Int.negSucc 439346805,
    Int.ofNat 415331331, Int.ofNat 44872173, Int.negSucc 248174033, Int.ofNat 88112916, Int.ofNat 81588532, Int.negSucc 75088115, Int.negSucc 7958948, Int.ofNat 35496911,
    Int.negSucc 8807320, Int.negSucc 10478717, Int.ofNat 7378997, Int.ofNat 735459, Int.negSucc 3877598, Int.ofNat 1349548, Int.ofNat 1774606, Int.negSucc 1015129,
    Int.negSucc 792824, Int.ofNat 409621, Int.ofNat 307536, Int.negSucc 84935, Int.negSucc 54158, Int.ofNat 12433, Int.negSucc 21289, Int.negSucc 12773,
    Int.ofNat 7983, Int.ofNat 1111, Int.ofNat 1816, Int.ofNat 4082, Int.negSucc 126, Int.negSucc 496, Int.negSucc 24, Int.negSucc 337,
    Int.negSucc 49, Int.negSucc 11, Int.negSucc 21, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9609604112229, Int.negSucc 19250417891449, Int.ofNat 18510608046602, Int.negSucc 15514228410819, Int.ofNat 10021366842166, Int.negSucc 3715419414542, Int.negSucc 1027392385433, Int.ofNat 2940443044680,
    Int.negSucc 2523785814013, Int.ofNat 1226973229431, Int.negSucc 218014734474, Int.negSucc 168068335461, Int.ofNat 164353632982, Int.negSucc 71838479610, Int.ofNat 18912865923, Int.negSucc 3763773749,
    Int.ofNat 894783865, Int.negSucc 637438180, Int.ofNat 1203901868, Int.negSucc 1239250470, Int.ofNat 497395447, Int.ofNat 208395364, Int.negSucc 717529843, Int.ofNat 1066097157,
    Int.negSucc 893235795, Int.ofNat 38953965, Int.ofNat 931380001, Int.negSucc 1034303950, Int.ofNat 173186864, Int.ofNat 677961811, Int.negSucc 675495261, Int.negSucc 13090034,
    Int.ofNat 462403136, Int.negSucc 239502232, Int.negSucc 144175065, Int.ofNat 190705089, Int.negSucc 8273346, Int.negSucc 89433799, Int.ofNat 35748852, Int.ofNat 27995667,
    Int.negSucc 23189268, Int.negSucc 3746781, Int.ofNat 9884041, Int.negSucc 2419761, Int.negSucc 3232935, Int.ofNat 2493814, Int.ofNat 942521, Int.negSucc 1400708,
    Int.negSucc 352818, Int.ofNat 543628, Int.ofNat 164428, Int.negSucc 117090, Int.negSucc 34128, Int.ofNat 4350, Int.negSucc 17821, Int.negSucc 4099,
    Int.ofNat 5688, Int.ofNat 892, Int.ofNat 3487, Int.ofNat 2635, Int.negSucc 775, Int.negSucc 194, Int.negSucc 169, Int.negSucc 288,
    Int.ofNat 21, Int.negSucc 33, Int.negSucc 6, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2426458822571, Int.ofNat 3842989011705, Int.negSucc 457287202720, Int.negSucc 5233041009078, Int.ofNat 11152238852910, Int.negSucc 14015351989827, Int.ofNat 12123056245050, Int.negSucc 6957565317666,
    Int.ofNat 1767057215915, Int.ofNat 1155712973682, Int.negSucc 1712396617588, Int.ofNat 1121890030047, Int.negSucc 473637106282, Int.ofNat 137439681804, Int.negSucc 28766693580, Int.ofNat 4536481393,
    Int.negSucc 338284015, Int.negSucc 67197796, Int.ofNat 542291403, Int.negSucc 1222069453, Int.ofNat 1151326907, Int.negSucc 582398224, Int.negSucc 28688945, Int.ofNat 676450619,
    Int.negSucc 1103079613, Int.ofNat 847041617, Int.ofNat 144453662, Int.negSucc 996575956, Int.ofNat 827544743, Int.ofNat 89008656, Int.negSucc 711947922, Int.ofNat 433603366,
    Int.ofNat 214916045, Int.negSucc 378183685, Int.ofNat 60516631, Int.ofNat 171657273, Int.negSucc 101991245, Int.negSucc 43950763, Int.ofNat 62960610, Int.negSucc 741796,
    Int.negSucc 26101543, Int.ofNat 8440694, Int.ofNat 7422460, Int.negSucc 6286107, Int.negSucc 952872, Int.ofNat 3422833, Int.negSucc 337599, Int.negSucc 1598736,
    Int.ofNat 212586, Int.ofNat 619405, Int.negSucc 27525, Int.negSucc 153094, Int.ofNat 9006, Int.ofNat 6719, Int.negSucc 24003, Int.ofNat 2317,
    Int.ofNat 6905, Int.negSucc 176, Int.ofNat 3911, Int.ofNat 1667, Int.negSucc 1182, Int.negSucc 48, Int.negSucc 213, Int.negSucc 216,
    Int.ofNat 43, Int.negSucc 34, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12180368279845, Int.ofNat 24220330840672, Int.negSucc 22672856710439, Int.ofNat 17714826340061, Int.negSucc 9127687421041, Int.negSucc 434352588965, Int.ofNat 7179357345090, Int.negSucc 9053614745284,
    Int.ofNat 6994846561505, Int.negSucc 3644342765732, Int.ofNat 1137278918431, Int.negSucc 39141835526, Int.negSucc 161339879987, Int.ofNat 88759763011, Int.negSucc 26754636776, Int.ofNat 6402100372,
    Int.negSucc 1590430211, Int.ofNat 557543026, Int.negSucc 310399696, Int.negSucc 458075925, Int.ofNat 1134322858, Int.negSucc 1114886270, Int.ofNat 706745429, Int.negSucc 78640383,
    Int.negSucc 682495707, Int.ofNat 1163972635, Int.negSucc 769752138, Int.negSucc 323526329, Int.ofNat 1029538954, Int.negSucc 648241002, Int.negSucc 312359197, Int.ofNat 705027863,
    Int.negSucc 204055228, Int.negSucc 335944793, Int.ofNat 270563363, Int.ofNat 67862028, Int.negSucc 161446038, Int.ofNat 21720970, Int.ofNat 65760557, Int.negSucc 27071977,
    Int.negSucc 18382271, Int.ofNat 15034363, Int.ofNat 1669546, Int.negSucc 6307924, Int.ofNat 1986166, Int.ofNat 2321129, Int.negSucc 1639260, Int.negSucc 839614,
    Int.ofNat 727867, Int.ofNat 276129, Int.negSucc 174727, Int.negSucc 25059, Int.ofNat 4163, Int.negSucc 37792, Int.ofNat 9218, Int.ofNat 8936,
    Int.negSucc 8491, Int.ofNat 7309, Int.ofNat 4814, Int.negSucc 2688, Int.ofNat 524, Int.negSucc 125, Int.negSucc 604, Int.ofNat 160,
    Int.negSucc 70, Int.negSucc 14, Int.ofNat 15, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2864264592227, Int.negSucc 4821753012191, Int.ofNat 1489569451490, Int.ofNat 4641421735930, Int.negSucc 11545382196946, Int.ofNat 15439852350092, Int.negSucc 14023755960864, Int.ofNat 8602320393486,
    Int.negSucc 2743926631925, Int.negSucc 802391931666, Int.ofNat 1700849162368, Int.negSucc 1202115818237, Int.ofNat 532893033278, Int.negSucc 161370521266, Int.ofNat 33866629973, Int.negSucc 3971388183,
    Int.negSucc 1040692999, Int.ofNat 1192493659, Int.negSucc 993223644, Int.ofNat 609214745, Int.ofNat 251738797, Int.negSucc 955456150, Int.ofNat 1141872613, Int.negSucc 865155211,
    Int.ofNat 212037409, Int.ofNat 680947244, Int.negSucc 1196364035, Int.ofNat 703758860, Int.ofNat 404421459, Int.negSucc 1011852985, Int.ofNat 497355139, Int.ofNat 438313475,
    Int.negSucc 619397826, Int.ofNat 39270170, Int.ofNat 351959534, Int.negSucc 164232796, Int.negSucc 125971772, Int.ofNat 119106950, Int.ofNat 26650617, Int.negSucc 57155678,
    Int.ofNat 1523378, Int.ofNat 21050841, Int.negSucc 5408854, Int.negSucc 6041385, Int.ofNat 3791217, Int.ofNat 1315891, Int.negSucc 1900755, Int.negSucc 282855,
    Int.ofNat 692663, Int.ofNat 135072, Int.negSucc 118785, Int.negSucc 63543, Int.negSucc 28999, Int.ofNat 18269, Int.ofNat 10337, Int.negSucc 15631,
    Int.ofNat 4974, Int.ofNat 10594, Int.negSucc 2678, Int.negSucc 719, Int.ofNat 1090, Int.negSucc 1097, Int.negSucc 87, Int.ofNat 164,
    Int.negSucc 150, Int.ofNat 45, Int.negSucc 1, Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2567779033702, Int.negSucc 5276094854487, Int.ofNat 5604742211574, Int.negSucc 5698227830495, Int.ofNat 4830005175170, Int.negSucc 2630605420870, Int.negSucc 258416144527, Int.ofNat 2513032386647,
    Int.negSucc 3232003949491, Int.ofNat 2601057145401, Int.negSucc 1490933200645, Int.ofNat 622744897004, Int.negSucc 187616662701, Int.ofNat 39453599045, Int.negSucc 4902649160, Int.negSucc 150387593,
    Int.negSucc 232951812, Int.ofNat 839305636, Int.negSucc 1116253929, Int.ofNat 1241458504, Int.negSucc 870825640, Int.ofNat 80901676, Int.ofNat 691103448, Int.negSucc 1082881354,
    Int.ofNat 987435654, Int.negSucc 339728286, Int.negSucc 634691625, Int.ofNat 1117667325, Int.negSucc 607909993, Int.negSucc 414391946, Int.ofNat 883404159, Int.negSucc 325949568,
    Int.negSucc 435561457, Int.ofNat 457357929, Int.ofNat 46791841, Int.negSucc 284298222, Int.ofNat 78554841, Int.ofNat 121249900, Int.negSucc 69458632, Int.negSucc 39284689,
    Int.ofNat 37566314, Int.ofNat 9031039, Int.negSucc 16655851, Int.negSucc 481564, Int.ofNat 6742175, Int.negSucc 836924, Int.negSucc 2638870, Int.ofNat 424494,
    Int.ofNat 988265, Int.negSucc 29891, Int.negSucc 312359, Int.negSucc 51264, Int.ofNat 84840, Int.ofNat 9098, Int.negSucc 39573, Int.ofNat 7486,
    Int.ofNat 18416, Int.negSucc 4980, Int.negSucc 1010, Int.ofNat 2806, Int.negSucc 1899, Int.negSucc 332, Int.ofNat 403, Int.negSucc 289,
    Int.ofNat 62, Int.ofNat 13, Int.negSucc 22, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4290530851705, Int.negSucc 8399421724170, Int.ofNat 7480576099469, Int.negSucc 5325711270732, Int.ofNat 2317344134826, Int.ofNat 285977990848, Int.negSucc 1422228713272, Int.ofNat 1102230163151,
    Int.negSucc 193338882176, Int.negSucc 458417897983, Int.ofNat 589312657966, Int.negSucc 406175153924, Int.ofNat 188738346869, Int.negSucc 61773839622, Int.ofNat 14898927725, Int.negSucc 3398736296,
    Int.ofNat 1062882918, Int.negSucc 275921266, Int.negSucc 277778388, Int.ofNat 898690520, Int.negSucc 1226691746, Int.ofNat 1012025221, Int.negSucc 352635427, Int.negSucc 428601622,
    Int.ofNat 980054634, Int.negSucc 1020734044, Int.ofNat 339400372, Int.ofNat 617175301, Int.negSucc 981365487, Int.ofNat 417903137, Int.ofNat 463983066, Int.negSucc 676157075,
    Int.ofNat 106153812, Int.ofNat 382945851, Int.negSucc 256500159, Int.negSucc 105376456, Int.ofNat 178588749, Int.negSucc 5069494, Int.negSucc 84473735, Int.ofNat 22936352,
    Int.ofNat 32293015, Int.negSucc 16495421, Int.negSucc 10814120, Int.ofNat 9107178, Int.ofNat 3391883, Int.negSucc 4389897, Int.negSucc 1152619, Int.ofNat 1800905,
    Int.ofNat 467781, Int.negSucc 578331, Int.negSucc 159843, Int.ofNat 150959, Int.ofNat 21015, Int.negSucc 53500, Int.ofNat 2149, Int.ofNat 20209,
    Int.negSucc 905, Int.negSucc 2063, Int.ofNat 2805, Int.negSucc 831, Int.negSucc 1201, Int.ofNat 402, Int.negSucc 106, Int.negSucc 103,
    Int.ofNat 77, Int.negSucc 30, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2837934622852, Int.negSucc 6101268902481, Int.ofNat 7187461161199, Int.negSucc 8268366524320, Int.ofNat 8306205848787, Int.negSucc 6604003443668, Int.ofNat 3561706744175, Int.negSucc 518382930718,
    Int.negSucc 1299817052799, Int.ofNat 1645896705354, Int.negSucc 1140580309015, Int.ofNat 531023414095, Int.negSucc 169160793347, Int.ofNat 35554847494, Int.negSucc 4122131643, Int.negSucc 933023001,
    Int.ofNat 1426259918, Int.negSucc 1091545002, Int.ofNat 766778689, Int.negSucc 173703466, Int.negSucc 631493338, Int.ofNat 1147728357, Int.negSucc 1120150751, Int.ofNat 575620421,
    Int.ofNat 240667454, Int.negSucc 984880025, Int.ofNat 1081636198, Int.negSucc 294390283, Int.negSucc 704106564, Int.ofNat 939021956, Int.negSucc 202213307, Int.negSucc 577087122,
    Int.ofNat 501275069, Int.ofNat 97428092, Int.negSucc 341511573, Int.ofNat 88767743, Int.ofNat 142389690, Int.negSucc 86807572, Int.negSucc 40742712, Int.ofNat 47176380,
    Int.ofNat 6515399, Int.negSucc 21095962, Int.ofNat 1611995, Int.ofNat 8959173, Int.negSucc 2193804, Int.negSucc 3737019, Int.ofNat 1209938, Int.ofNat 1432242,
    Int.negSucc 412992, Int.negSucc 418955, Int.ofNat 99043, Int.ofNat 68511, Int.negSucc 30157, Int.negSucc 11422, Int.ofNat 4883, Int.ofNat 8537,
    Int.ofNat 3079, Int.negSucc 2026, Int.ofNat 618, Int.negSucc 160, Int.negSucc 972, Int.ofNat 275, Int.negSucc 6, Int.negSucc 105,
    Int.ofNat 65, Int.negSucc 21, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11582330963342, Int.ofNat 22501322659535, Int.negSucc 19186023494645, Int.ofNat 11353022996678, Int.negSucc 189731168009, Int.negSucc 9693196093359, Int.ofNat 13869402177360, Int.negSucc 11728005473182,
    Int.ofNat 6422406426847, Int.negSucc 1754148676935, Int.negSucc 525430213713, Int.ofNat 880949131946, Int.negSucc 516023426605, Int.ofNat 185920582123, Int.negSucc 45090237559, Int.ofNat 7508224569,
    Int.negSucc 7263749, Int.negSucc 1132866940, Int.ofNat 1220967186, Int.negSucc 1225096821, Int.ofNat 705882602, Int.ofNat 223667029, Int.negSucc 1008075389, Int.ofNat 1267569516,
    Int.negSucc 936297937, Int.ofNat 27463446, Int.ofNat 1007969108, Int.negSucc 1260307559, Int.ofNat 387605463, Int.ofNat 793709911, Int.negSucc 1002292248, Int.ofNat 90404469,
    Int.ofNat 665502514, Int.negSucc 411508734, Int.negSucc 213568653, Int.ofNat 313006415, Int.ofNat 7272646, Int.negSucc 152600013, Int.ofNat 31408621, Int.ofNat 59132385,
    Int.negSucc 22480318, Int.negSucc 20624021, Int.ofNat 11762661, Int.ofNat 7035767, Int.negSucc 5546991, Int.negSucc 2518423, Int.ofNat 2269170, Int.ofNat 993789,
    Int.negSucc 701255, Int.negSucc 390804, Int.ofNat 153110, Int.ofNat 141988, Int.negSucc 54104, Int.negSucc 60724, Int.ofNat 38720, Int.ofNat 20595,
    Int.negSucc 18939, Int.ofNat 3096, Int.ofNat 4907, Int.negSucc 4696, Int.ofNat 639, Int.ofNat 725, Int.negSucc 664, Int.ofNat 232,
    Int.negSucc 7, Int.negSucc 39, Int.ofNat 25, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1507186289009, Int.ofNat 4044480393951, Int.negSucc 7413114102016, Int.ofNat 12704394747302, Int.negSucc 17273975992833, Int.ofNat 17613489424427, Int.negSucc 12681639869535, Int.ofNat 5177316344255,
    Int.ofNat 858792168567, Int.negSucc 3335860187134, Int.ofNat 2969424538980, Int.negSucc 1644204920936, Int.ofNat 629093047860, Int.negSucc 168785404289, Int.ofNat 30882660144, Int.negSucc 2408096733,
    Int.negSucc 1032032956, Int.ofNat 303989158, Int.ofNat 386325510, Int.negSucc 996321332, Int.ofNat 1460158192, Int.negSucc 1286690442, Int.ofNat 452152100, Int.ofNat 531356894,
    Int.negSucc 1253236679, Int.ofNat 1348567902, Int.negSucc 495199421, Int.negSucc 814181534, Int.ofNat 1425859526, Int.negSucc 644023577, Int.negSucc 729370322, Int.ofNat 1064758938,
    Int.negSucc 122825681, Int.negSucc 658735998, Int.ofNat 383394965, Int.ofNat 228257242, Int.negSucc 281632825, Int.negSucc 35683854, Int.ofNat 139302900, Int.negSucc 9155356,
    Int.negSucc 57776853, Int.ofNat 9690341, Int.ofNat 23052991, Int.negSucc 4969538, Int.negSucc 9420724, Int.ofNat 1957438, Int.ofNat 3840453, Int.negSucc 546320,
    Int.negSucc 1462564, Int.ofNat 102817, Int.ofNat 528498, Int.negSucc 54907, Int.negSucc 210551, Int.ofNat 57210, Int.ofNat 77955, Int.negSucc 41878,
    Int.negSucc 10577, Int.ofNat 20925, Int.negSucc 7401, Int.negSucc 3911, Int.ofNat 4137, Int.negSucc 1402, Int.negSucc 287, Int.ofNat 532,
    Int.negSucc 278, Int.ofNat 68, Int.ofNat 10, Int.negSucc 19, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 11890688383648, Int.negSucc 23366188677948, Int.ofNat 20793979445475, Int.negSucc 13925982416113, Int.ofNat 3185432287970, Int.ofNat 7517650537860, Int.negSucc 13567220483427, Int.ofNat 13289695730479,
    Int.negSucc 8846528166731, Int.ofNat 3907593313573, Int.negSucc 813641660552, Int.negSucc 272591752189, Int.ofNat 313622463570, Int.negSucc 136877968406, Int.ofNat 36137845355, Int.negSucc 5813558386,
    Int.negSucc 752041726, Int.ofNat 1545224664, Int.negSucc 1142892239, Int.ofNat 647285387, Int.ofNat 153609537, Int.negSucc 1080419266, Int.ofNat 1472031180, Int.negSucc 1112771262,
    Int.ofNat 264260396, Int.ofNat 817338741, Int.negSucc 1472746874, Int.ofNat 1008732468, Int.ofNat 351138956, Int.negSucc 1361004462, Int.ofNat 883178035, Int.ofNat 480645462,
    Int.negSucc 985209019, Int.ofNat 216867174, Int.ofNat 524311210, Int.negSucc 349339985, Int.negSucc 161831809, Int.ofNat 227727927, Int.ofNat 21510945, Int.negSucc 107263509,
    Int.ofNat 5495440, Int.ofNat 44444190, Int.negSucc 3821241, Int.negSucc 18329274, Int.ofNat 809112, Int.ofNat 7675818, Int.ofNat 174755, Int.negSucc 3092299,
    Int.negSucc 162444, Int.ofNat 1198224, Int.negSucc 15868, Int.negSucc 481700, Int.ofNat 86763, Int.ofNat 177831, Int.negSucc 80898, Int.negSucc 34986,
    Int.ofNat 46550, Int.negSucc 9514, Int.negSucc 11896, Int.ofNat 8730, Int.negSucc 1633, Int.negSucc 1428, Int.ofNat 1257, Int.negSucc 450,
    Int.ofNat 19, Int.ofNat 73, Int.negSucc 49, Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 260656951903, Int.negSucc 483170263182, Int.ofNat 4002507135467, Int.negSucc 10046743610094, Int.ofNat 16080579101337, Int.negSucc 18137514906647, Int.ofNat 14443726923142, Int.negSucc 7256034884133,
    Int.ofNat 756922700914, Int.ofNat 2453246787496, Int.negSucc 2652322229630, Int.ofNat 1595210413848, Int.negSucc 647159134394, Int.ofNat 183058995196, Int.negSucc 35668008896, Int.ofNat 3793442669,
    Int.ofNat 300513617, Int.ofNat 317159850, Int.negSucc 919422810, Int.ofNat 1220982741, Int.negSucc 1272712896, Int.ofNat 770721155, Int.ofNat 184230303, Int.negSucc 983815281,
    Int.ofNat 1297865175, Int.negSucc 939105679, Int.negSucc 106739908, Int.ofNat 1155470863, Int.negSucc 1262656398, Int.ofNat 172091142, Int.ofNat 1040513096, Int.negSucc 956679910,
    Int.negSucc 179114654, Int.ofNat 783967416, Int.negSucc 281152341, Int.negSucc 347615137, Int.ofNat 292943311, Int.ofNat 85604103, Int.negSucc 166994199, Int.negSucc 4203462,
    Int.ofNat 72707475, Int.negSucc 4327118, Int.negSucc 28487603, Int.ofNat 477019, Int.ofNat 11173210, Int.ofNat 1062961, Int.negSucc 4464749, Int.negSucc 730430,
    Int.ofNat 1810467, Int.ofNat 208283, Int.negSucc 763712, Int.ofNat 21624, Int.ofNat 305757, Int.negSucc 76670, Int.negSucc 91795, Int.ofNat 64091,
    Int.ofNat 9398, Int.negSucc 27969, Int.ofNat 9195, Int.ofNat 3904, Int.negSucc 4968, Int.ofNat 1745, Int.ofNat 265, Int.negSucc 601,
    Int.ofNat 326, Int.negSucc 84, Int.negSucc 9, Int.ofNat 22, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7756720084169, Int.ofNat 15385946343988, Int.negSucc 14157725995470, Int.ofNat 10314460585202, Int.negSucc 3700318531824, Int.negSucc 3583055117002, Int.ofNat 8486994902021, Int.negSucc 9350841319690,
    Int.ofNat 6998478606022, Int.negSucc 3696530428116, Int.ofNat 1267485399682, Int.negSucc 166040984913, Int.negSucc 86979884495, Int.ofNat 59924933685, Int.negSucc 18129142364, Int.ofNat 2889339406,
    Int.ofNat 784217679, Int.negSucc 1135798444, Int.ofNat 651256712, Int.negSucc 131090555, Int.negSucc 478945619, Int.ofNat 1051553243, Int.negSucc 1112328500, Int.ofNat 599385368,
    Int.ofNat 160515276, Int.negSucc 897472693, Int.ofNat 1128004974, Int.negSucc 503644430, Int.negSucc 582343946, Int.ofNat 1142937399, Int.negSucc 508074954, Int.negSucc 601995280,
    Int.ofNat 812979536, Int.negSucc 53652587, Int.negSucc 507171552, Int.ofNat 278071634, Int.ofNat 172724222, Int.negSucc 215579187, Int.negSucc 20745981, Int.ofNat 106664669,
    Int.negSucc 9890368, Int.negSucc 41232521, Int.ofNat 5234941, Int.ofNat 14261215, Int.negSucc 292601, Int.negSucc 5050454, Int.negSucc 704220, Int.ofNat 2040598,
    Int.ofNat 348080, Int.negSucc 936107, Int.negSucc 44249, Int.ofNat 412313, Int.negSucc 68961, Int.negSucc 145196, Int.ofNat 78413, Int.ofNat 29203,
    Int.negSucc 41664, Int.ofNat 7285, Int.ofNat 9549, Int.negSucc 7329, Int.ofNat 1302, Int.ofNat 1185, Int.negSucc 1027, Int.ofNat 358,
    Int.negSucc 8, Int.negSucc 63, Int.ofNat 40, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 61099702278, Int.ofNat 502331468539, Int.negSucc 2704692918606, Int.ofNat 6517107255785, Int.negSucc 10364614065584, Int.ofNat 11737364955951, Int.negSucc 9468664173053, Int.ofNat 4931227786789,
    Int.negSucc 756066771076, Int.negSucc 1376293664757, Int.ofNat 1592495047280, Int.negSucc 978088586379, Int.ofNat 401255061820, Int.negSucc 114369221700, Int.ofNat 22488077210, Int.negSucc 2550773291,
    Int.ofNat 15125531, Int.negSucc 412409709, Int.ofNat 751296677, Int.negSucc 837184615, Int.ofNat 736698611, Int.negSucc 308866226, Int.negSucc 334234534, Int.ofNat 774240625,
    Int.negSucc 825352869, Int.ofNat 445565630, Int.ofNat 283147828, Int.negSucc 858701713, Int.ofNat 743475979, Int.ofNat 67643457, Int.negSucc 797348146, Int.ofNat 585340849,
    Int.ofNat 239151722, Int.negSucc 574129218, Int.ofNat 160112847, Int.ofNat 279475738, Int.negSucc 225758089, Int.negSucc 66211329, Int.ofNat 141850123, Int.negSucc 6915095,
    Int.negSucc 60625890, Int.ofNat 12146297, Int.ofNat 19606905, Int.negSucc 4672155, Int.negSucc 5276515, Int.ofNat 727128, Int.ofNat 1551743, Int.ofNat 138732,
    Int.negSucc 690638, Int.negSucc 119430, Int.ofNat 353490, Int.ofNat 11497, Int.negSucc 159730, Int.ofNat 38810, Int.ofNat 60270, Int.negSucc 35874,
    Int.negSucc 11550, Int.ofNat 17411, Int.negSucc 4375, Int.negSucc 3578, Int.ofNat 3361, Int.negSucc 933, Int.negSucc 351, Int.ofNat 468,
    Int.negSucc 226, Int.ofNat 48, Int.ofNat 13, Int.negSucc 19, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3785738045417, Int.negSucc 7521070632312, Int.ofNat 6931083706257, Int.negSucc 4993770120991, Int.ofNat 1571851193793, Int.ofNat 2279298199159, Int.negSucc 4930205229761, Int.ofNat 5419485610105,
    Int.negSucc 4120522812913, Int.ofNat 2248075337986, Int.negSucc 830131710721, Int.ofNat 155144499236, Int.ofNat 24260210884, Int.negSucc 26330162930, Int.ofNat 8548005178, Int.negSucc 1322323169,
    Int.negSucc 485808525, Int.ofNat 599882946, Int.negSucc 277712908, Int.negSucc 40525071, Int.ofNat 371763300, Int.negSucc 635233502, Int.ofNat 591041783, Int.negSucc 234061223,
    Int.negSucc 204730718, Int.ofNat 566969107, Int.negSucc 602557713, Int.ofNat 170483688, Int.ofNat 425742908, Int.negSucc 650181802, Int.ofNat 207083573, Int.ofNat 423743269,
    Int.negSucc 466062578, Int.negSucc 16810887, Int.ofNat 327074986, Int.negSucc 172366861, Int.negSucc 117020428, Int.ofNat 157171683, Int.ofNat 5675885, Int.negSucc 82714908,
    Int.ofNat 19386251, Int.ofNat 29598946, Int.negSucc 13227425, Int.negSucc 7045547, Int.ofNat 5288717, Int.ofNat 916637, Int.negSucc 1477005, Int.negSucc 42560,
    Int.ofNat 256873, Int.ofNat 50072, Int.negSucc 13184, Int.negSucc 65450, Int.ofNat 7674, Int.ofNat 48927, Int.negSucc 16929, Int.negSucc 19434,
    Int.ofNat 14161, Int.ofNat 704, Int.negSucc 5518, Int.ofNat 2740, Int.ofNat 113, Int.negSucc 831, Int.ofNat 475, Int.negSucc 97,
    Int.negSucc 42, Int.ofNat 45, Int.negSucc 20, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 714953677716, Int.negSucc 1721416742008, Int.ofNat 2678165244141, Int.negSucc 4183087208897, Int.ofNat 5470737773959, Int.negSucc 5518267334621, Int.ofNat 4015579094310, Int.negSucc 1747067600603,
    Int.negSucc 98213844899, Int.ofNat 892138378391, Int.negSucc 831687956708, Int.ofNat 468090489258, Int.negSucc 180516171326, Int.ofNat 48648697454, Int.negSucc 9016176322, Int.ofNat 915460162,
    Int.negSucc 27043729, Int.ofNat 265144575, Int.negSucc 401982044, Int.ofNat 420173751, Int.negSucc 336088904, Int.ofNat 100564479, Int.ofNat 216645933, Int.negSucc 404467765,
    Int.ofNat 385143128, Int.negSucc 168811677, Int.negSucc 196101553, Int.ofNat 436376554, Int.negSucc 322270946, Int.negSucc 92071347, Int.ofNat 419660567, Int.negSucc 258505259,
    Int.negSucc 165976752, Int.ofNat 299826818, Int.negSucc 67916269, Int.negSucc 164765406, Int.ofNat 135280121, Int.ofNat 41324278, Int.negSucc 97662245, Int.ofNat 11574286,
    Int.ofNat 44486826, Int.negSucc 18241144, Int.negSucc 13074313, Int.ofNat 10961340, Int.ofNat 1698171, Int.negSucc 4453705, Int.ofNat 591831, Int.ofNat 1261080,
    Int.negSucc 504814, Int.negSucc 192931, Int.ofNat 191518, Int.negSucc 34116, Int.negSucc 21851, Int.ofNat 36963, Int.negSucc 21924, Int.negSucc 6506,
    Int.ofNat 14212, Int.negSucc 6171, Int.negSucc 1806, Int.ofNat 3396, Int.negSucc 1610, Int.ofNat 24, Int.ofNat 444, Int.negSucc 314,
    Int.ofNat 112, Int.negSucc 8, Int.negSucc 17, Int.ofNat 14, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1532814800604, Int.ofNat 2999340239963, Int.negSucc 2578400768888, Int.ofNat 1433983297474, Int.ofNat 383419938322, Int.negSucc 2209588065955, Int.ofNat 3210205705638, Int.negSucc 3042236546081,
    Int.ofNat 2075143148119, Int.negSucc 1002411033846, Int.ofNat 296695202905, Int.negSucc 11347227636, Int.negSucc 37067460707, Int.ofNat 19658447954, Int.negSucc 5441612640, Int.ofNat 792910311,
    Int.ofNat 226685596, Int.negSucc 261482900, Int.ofNat 108239149, Int.ofNat 34606102, Int.negSucc 182446742, Int.ofNat 286997432, Int.negSucc 253361791, Int.ofNat 82390921,
    Int.ofNat 103257985, Int.negSucc 250672314, Int.ofNat 248267782, Int.negSucc 43974101, Int.negSucc 198663160, Int.ofNat 268701141, Int.negSucc 57419985, Int.negSucc 205758317,
    Int.ofNat 190004654, Int.ofNat 30439075, Int.negSucc 157727802, Int.ofNat 79204170, Int.ofNat 68834918, Int.negSucc 91258936, Int.negSucc 4984507, Int.ofNat 56618959,
    Int.negSucc 17726013, Int.negSucc 22871588, Int.ofNat 16424180, Int.ofNat 5356912, Int.negSucc 8965946, Int.ofNat 252338, Int.ofNat 3441307, Int.negSucc 994002,
    Int.negSucc 907233, Int.ofNat 577661, Int.ofNat 97884, Int.negSucc 194927, Int.ofNat 56396, Int.ofNat 28433, Int.negSucc 35094, Int.ofNat 10304,
    Int.ofNat 5386, Int.negSucc 6738, Int.ofNat 2430, Int.ofNat 557, Int.negSucc 1060, Int.ofNat 521, Int.negSucc 60, Int.negSucc 88,
    Int.ofNat 72, Int.negSucc 28, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 979756393434, Int.ofNat 2074824425906, Int.negSucc 2376368566151, Int.ofNat 2674059953807, Int.negSucc 2631282104200, Int.ofNat 2008732029298, Int.negSucc 948632073734, Int.negSucc 75443785774,
    Int.ofNat 641431173952, Int.negSucc 686775733687, Int.ofNat 452432768238, Int.negSucc 207012432484, Int.ofNat 66470453087, Int.negSucc 14586628160, Int.ofNat 2016047951, Int.negSucc 35424530,
    Int.negSucc 15701765, Int.negSucc 125264704, Int.ofNat 166986638, Int.negSucc 178289199, Int.ofNat 140716596, Int.negSucc 42777669, Int.negSucc 86970899, Int.ofNat 156564478,
    Int.negSucc 147723134, Int.ofNat 67440672, Int.ofNat 76917892, Int.negSucc 159087537, Int.ofNat 108172338, Int.ofNat 44135448, Int.negSucc 155480724, Int.ofNat 76576976,
    Int.ofNat 79473436, Int.negSucc 112071236, Int.ofNat 14030239, Int.ofNat 81252932, Int.negSucc 60439511, Int.negSucc 30878069, Int.ofNat 56857453, Int.negSucc 4051241,
    Int.negSucc 32612343, Int.ofNat 15099519, Int.ofNat 12151362, Int.negSucc 11988715, Int.negSucc 2104330, Int.ofNat 5984461, Int.negSucc 837978, Int.negSucc 2069913,
    Int.ofNat 915342, Int.ofNat 422027, Int.negSucc 435998, Int.ofNat 36969, Int.ofNat 121920, Int.negSucc 71224, Int.negSucc 5013, Int.ofNat 25899,
    Int.negSucc 12994, Int.negSucc 695, Int.ofNat 4511, Int.negSucc 2656, Int.ofNat 432, Int.ofNat 441, Int.negSucc 415, Int.ofNat 182,
    Int.negSucc 34, Int.negSucc 14, Int.ofNat 16, Int.negSucc 9, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 549427480625, Int.negSucc 1027875074009, Int.ofNat 697512593103, Int.ofNat 50213913557, Int.negSucc 1079727457176, Int.ofNat 1927796593967, Int.negSucc 2156690804648, Int.ofNat 1723096403147,
    Int.negSucc 979617326956, Int.ofNat 347300293558, Int.negSucc 19023604060, Int.negSucc 63423619164, Int.ofNat 44181313904, Int.negSucc 16540626837, Int.ofNat 3959867932, Int.negSucc 551472442,
    Int.negSucc 92589040, Int.ofNat 106693397, Int.negSucc 48698634, Int.negSucc 5523648, Int.ofNat 66010951, Int.negSucc 109784561, Int.ofNat 100355859, Int.negSucc 38641625,
    Int.negSucc 22373638, Int.ofNat 81736998, Int.negSucc 85547904, Int.ofNat 17713036, Int.ofNat 56400124, Int.negSucc 78093216, Int.ofNat 8040688, Int.ofNat 67130913,
    Int.negSucc 47089616, Int.negSucc 23182759, Int.ofNat 58080389, Int.negSucc 21155094, Int.negSucc 40937836, Int.ofNat 41554452, Int.ofNat 11494708, Int.negSucc 35670488,
    Int.ofNat 8290622, Int.ofNat 19368641, Int.negSucc 12414326, Int.negSucc 6477330, Int.ofNat 8357550, Int.ofNat 519373, Int.negSucc 3738464, Int.ofNat 884775,
    Int.ofNat 1126908, Int.negSucc 657865, Int.negSucc 150690, Int.ofNat 269244, Int.negSucc 59057, Int.negSucc 62155, Int.ofNat 45753, Int.negSucc 2257,
    Int.negSucc 12826, Int.ofNat 7396, Int.negSucc 343, Int.negSucc 1887, Int.ofNat 1226, Int.negSucc 270, Int.negSucc 132, Int.ofNat 151,
    Int.negSucc 71, Int.ofNat 16, Int.ofNat 2, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 785792346040, Int.negSucc 1614964521617, Int.ofNat 1677797494072, Int.negSucc 1593628948219, Int.ofNat 1213407895105, Int.negSucc 557854696258, Int.negSucc 141032904445, Int.ofNat 595110082101,
    Int.negSucc 680092677620, Int.ofNat 501209454671, Int.negSucc 261368603183, Int.ofNat 95516042684, Int.negSucc 22564939779, Int.ofNat 2572519274, Int.ofNat 243905803, Int.negSucc 205229653,
    Int.ofNat 28809808, Int.ofNat 51369411, Int.negSucc 61877271, Int.ofNat 72891969, Int.negSucc 62390260, Int.ofNat 28217444, Int.ofNat 21727780, Int.negSucc 47104566,
    Int.ofNat 54151570, Int.negSucc 36265848, Int.negSucc 12210279, Int.ofNat 38297795, Int.negSucc 30533010, Int.negSucc 6727941, Int.ofNat 33274743, Int.negSucc 7579602,
    Int.negSucc 25811162, Int.ofNat 24747748, Int.ofNat 7466581, Int.negSucc 35915915, Int.ofNat 16871590, Int.ofNat 24944175, Int.negSucc 28409792, Int.negSucc 4541492,
    Int.ofNat 23046113, Int.negSucc 7368109, Int.negSucc 11530135, Int.ofNat 8395047, Int.ofNat 3195450, Int.negSucc 4999630, Int.ofNat 153935, Int.ofNat 1974330,
    Int.negSucc 680143, Int.negSucc 474020, Int.ofNat 403789, Int.ofNat 5082, Int.negSucc 137561, Int.ofNat 56660, Int.ofNat 18488, Int.negSucc 26944,
    Int.ofNat 8189, Int.ofNat 3655, Int.negSucc 4506, Int.ofNat 1698, Int.ofNat 140, Int.negSucc 523, Int.ofNat 314, Int.negSucc 94,
    Int.negSucc 1, Int.ofNat 19, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 168909836612, Int.ofNat 284296027293, Int.negSucc 62461283048, Int.negSucc 392856072776, Int.ofNat 960380704195, Int.negSucc 1346907939367, Int.ofNat 1326646488680, Int.negSucc 941835177827,
    Int.ofNat 449104127084, Int.negSucc 92158405846, Int.negSucc 55935181538, Int.ofNat 65943119125, Int.negSucc 34619694486, Int.ofNat 11511611225, Int.negSucc 2572373595, Int.ofNat 347457956,
    Int.ofNat 37857340, Int.negSucc 44712518, Int.ofNat 25648576, Int.negSucc 5473974, Int.negSucc 19057172, Int.ofNat 40849416, Int.negSucc 41355155, Int.ofNat 24456051,
    Int.negSucc 7831380, Int.negSucc 19556602, Int.ofNat 27572331, Int.negSucc 14849936, Int.negSucc 1619300, Int.ofNat 11530795, Int.ofNat 883545, Int.negSucc 8325488,
    Int.negSucc 1881806, Int.ofNat 12743553, Int.negSucc 15068360, Int.negSucc 2991780, Int.ofNat 23834285, Int.negSucc 14010458, Int.negSucc 13755755, Int.ofNat 20367648,
    Int.negSucc 68265, Int.negSucc 14748121, Int.ofNat 6120335, Int.ofNat 6406842, Int.negSucc 5423811, Int.negSucc 1342195, Int.ofNat 2825209, Int.negSucc 331011,
    Int.negSucc 974577, Int.ofNat 448871, Int.ofNat 185560, Int.negSucc 224682, Int.ofNat 24008, Int.ofNat 64168, Int.negSucc 35725, Int.negSucc 3700,
    Int.ofNat 12813, Int.negSucc 5566, Int.negSucc 648, Int.ofNat 1918, Int.negSucc 973, Int.ofNat 113, Int.ofNat 164, Int.negSucc 133,
    Int.ofNat 53, Int.negSucc 8, Int.negSucc 4, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 488648231975, Int.ofNat 993879617085, Int.negSucc 992545444977, Int.ofNat 862199017436, Int.negSucc 535218507173, Int.ofNat 76250067735, Int.ofNat 335439525104, Int.negSucc 534912298521,
    Int.ofNat 494058930548, Int.negSucc 320134763642, Int.ofNat 148103065655, Int.negSucc 46010437470, Int.ofNat 7517438003, Int.ofNat 465897963, Int.negSucc 595713412, Int.ofNat 188530299,
    Int.negSucc 22262185, Int.negSucc 20589466, Int.ofNat 23362275, Int.negSucc 30811460, Int.ofNat 29990982, Int.negSucc 18441297, Int.negSucc 1476297, Int.ofNat 11205372,
    Int.negSucc 22069594, Int.ofNat 21762139, Int.negSucc 6927479, Int.negSucc 2442657, Int.ofNat 8971467, Int.negSucc 6224885, Int.ofNat 4026568, Int.negSucc 7135085,
    Int.ofNat 3287107, Int.ofNat 2179454, Int.negSucc 10099556, Int.ofNat 14312064, Int.ofNat 219268, Int.negSucc 17311256, Int.ofNat 12154968, Int.ofNat 7704796,
    Int.negSucc 14215916, Int.ofNat 1234898, Int.ofNat 8807080, Int.negSucc 4072024, Int.negSucc 3261023, Int.ofNat 3064522, Int.ofNat 461673, Int.negSucc 1416704,
    Int.ofNat 297448, Int.ofNat 425755, Int.negSucc 265283, Int.negSucc 49002, Int.ofNat 110796, Int.negSucc 31257, Int.negSucc 21806, Int.ofNat 20485,
    Int.negSucc 3858, Int.negSucc 3956, Int.ofNat 3343, Int.negSucc 911, Int.negSucc 301, Int.ofNat 412, Int.negSucc 198, Int.ofNat 41,
    Int.ofNat 11, Int.negSucc 15, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31332358168, Int.negSucc 30220291325, Int.negSucc 96982506494, Int.ofNat 344080656604, Int.negSucc 632425130551, Int.ofNat 798927991180, Int.negSucc 734056463606, Int.ofNat 483221953681,
    Int.negSucc 199985596558, Int.ofNat 13204163185, Int.ofNat 51596784095, Int.negSucc 44488170425, Int.ofNat 21264520304, Int.negSucc 6709388093, Int.ofNat 1446716844, Int.negSucc 190199590,
    Int.negSucc 16204585, Int.ofNat 19300547, Int.negSucc 13275335, Int.ofNat 5365857, Int.ofNat 4666696, Int.negSucc 16318377, Int.ofNat 17752631, Int.negSucc 14932926,
    Int.ofNat 10565811, Int.ofNat 3091270, Int.negSucc 9319824, Int.ofNat 11243133, Int.negSucc 8725096, Int.ofNat 3167535, Int.negSucc 354933, Int.negSucc 6656530,
    Int.ofNat 9151797, Int.negSucc 5331101, Int.ofNat 1377764, Int.ofNat 7184684, Int.negSucc 12238915, Int.ofNat 2803238, Int.ofNat 10780889, Int.negSucc 9988156,
    Int.negSucc 3386079, Int.ofNat 9128704, Int.negSucc 1601575, Int.negSucc 4849470, Int.ofNat 2572467, Int.ofNat 1534215, Int.negSucc 1671104, Int.negSucc 93244,
    Int.ofNat 704644, Int.negSucc 215565, Int.negSucc 183666, Int.ofNat 148173, Int.ofNat 3905, Int.negSucc 51677, Int.ofNat 22018, Int.ofNat 5904,
    Int.negSucc 9703, Int.ofNat 3355, Int.ofNat 919, Int.negSucc 1449, Int.ofNat 624, Int.negSucc 22, Int.negSucc 135, Int.ofNat 94,
    Int.negSucc 33, Int.ofNat 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 270089439110, Int.negSucc 546631142937, Int.ofNat 534095996291, Int.negSucc 437098837921, Int.ofNat 225017351274, Int.ofNat 49384404504, Int.negSucc 273594697988, Int.ofNat 358742450447,
    Int.negSucc 304562132773, Int.ofNat 185168545843, Int.negSucc 79833398394, Int.ofNat 22008176911, Int.negSucc 2246798820, Int.negSucc 907575043, Int.ofNat 476761885, Int.negSucc 125782388,
    Int.ofNat 13574846, Int.ofNat 8439835, Int.negSucc 9306583, Int.ofNat 12977012, Int.negSucc 14420981, Int.ofNat 9916165, Int.negSucc 1829667, Int.negSucc 1853763,
    Int.ofNat 9877399, Int.negSucc 11530442, Int.ofNat 7283098, Int.negSucc 3150456, Int.negSucc 3319021, Int.ofNat 6166568, Int.negSucc 8286645, Int.ofNat 5440636,
    Int.ofNat 2421610, Int.negSucc 5278614, Int.ofNat 6241460, Int.negSucc 4858377, Int.negSucc 3306490, Int.ofNat 9683996, Int.negSucc 4217355, Int.negSucc 6479893,
    Int.ofNat 7156977, Int.ofNat 1454121, Int.negSucc 5384183, Int.ofNat 1166499, Int.ofNat 2527444, Int.negSucc 1443700, Int.negSucc 673570, Int.ofNat 860999,
    Int.negSucc 33003, Int.negSucc 327749, Int.ofNat 138774, Int.ofNat 62935, Int.negSucc 75124, Int.ofNat 12161, Int.ofNat 18766, Int.negSucc 13047,
    Int.ofNat 1064, Int.ofNat 3217, Int.negSucc 2117, Int.ofNat 391, Int.ofNat 296, Int.negSucc 279, Int.ofNat 112, Int.negSucc 14,
    Int.negSucc 12, Int.ofNat 10, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8992807676, Int.negSucc 35680494671, Int.ofNat 102935016733, Int.negSucc 229202442798, Int.ofNat 369868196064, Int.negSucc 439916800963, Int.ofNat 387403717181, Int.negSucc 243128789298,
    Int.ofNat 90880794101, Int.ofNat 4006057510, Int.negSucc 32932986693, Int.ofNat 25523834205, Int.negSucc 11683831478, Int.ofNat 3585254241, Int.negSucc 757461811, Int.ofNat 97759860,
    Int.ofNat 6661659, Int.negSucc 8224869, Int.ofNat 6114745, Int.negSucc 3178502, Int.negSucc 890195, Int.ofNat 6810825, Int.negSucc 7211306, Int.ofNat 7789750,
    Int.negSucc 6364278, Int.ofNat 44360, Int.ofNat 3275833, Int.negSucc 6374135, Int.ofNat 6012441, Int.negSucc 3522658, Int.negSucc 363839, Int.ofNat 6105184,
    Int.negSucc 5596866, Int.ofNat 1546724, Int.ofNat 1250322, Int.negSucc 4499980, Int.ofNat 5204158, Int.ofNat 313027, Int.negSucc 6327506, Int.ofNat 3884443,
    Int.ofNat 3412015, Int.negSucc 4569599, Int.negSucc 467323, Int.ofNat 3004971, Int.negSucc 805309, Int.negSucc 1262842, Int.ofNat 831079, Int.ofNat 265459,
    Int.negSucc 452236, Int.ofNat 64965, Int.ofNat 148410, Int.negSucc 84560, Int.negSucc 16564, Int.ofNat 36180, Int.negSucc 11357, Int.negSucc 5968,
    Int.ofNat 6535, Int.negSucc 1731, Int.negSucc 892, Int.ofNat 993, Int.negSucc 367, Int.negSucc 18, Int.ofNat 98, Int.negSucc 61,
    Int.ofNat 19, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 147587829755, Int.ofNat 297997758917, Int.negSucc 287550981103, Int.ofNat 226204929730, Int.negSucc 99312222239, Int.negSucc 58270895687, Int.ofNat 180087477784, Int.negSucc 218142106496,
    Int.ofNat 177575442674, Int.negSucc 104156209488, Int.ofNat 42941184896, Int.negSucc 10814154018, Int.ofNat 539395004, Int.ofNat 734485236, Int.negSucc 315544187, Int.ofNat 76694183,
    Int.negSucc 8015876, Int.negSucc 3514555, Int.ofNat 3624952, Int.negSucc 5040996, Int.ofNat 6616319, Int.negSucc 4433837, Int.ofNat 1440557, Int.negSucc 175106,
    Int.negSucc 4224686, Int.ofNat 5090632, Int.negSucc 4103028, Int.ofNat 2111756, Int.ofNat 1159472, Int.negSucc 3267745, Int.ofNat 5029217, Int.negSucc 2286909,
    Int.negSucc 2233861, Int.ofNat 3020427, Int.negSucc 2426073, Int.ofNat 1271905, Int.ofNat 2085861, Int.negSucc 4369229, Int.ofNat 932284, Int.ofNat 3958684,
    Int.negSucc 2847368, Int.negSucc 1862677, Int.ofNat 2751785, Int.ofNat 153440, Int.negSucc 1636322, Int.ofNat 514913, Int.ofNat 609637, Int.negSucc 467354,
    Int.negSucc 82773, Int.ofNat 223581, Int.negSucc 59392, Int.negSucc 57626, Int.ofNat 46452, Int.negSucc 1698, Int.negSucc 14417, Int.ofNat 7794,
    Int.ofNat 260, Int.negSucc 2405, Int.ofNat 1305, Int.negSucc 140, Int.negSucc 239, Int.ofNat 183, Int.negSucc 64, Int.ofNat 3,
    Int.ofNat 9, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 10244959513, Int.ofNat 29935493356, Int.negSucc 66094502876, Int.ofNat 134274925280, Int.negSucc 210140123323, Int.ofNat 247137642684, Int.negSucc 216829928065, Int.ofNat 136225411071,
    Int.negSucc 51474205098, Int.negSucc 1436255293, Int.ofNat 17779990161, Int.negSucc 13919809908, Int.ofNat 6393527860, Int.negSucc 1965715528, Int.ofNat 416748494, Int.negSucc 54810117,
    Int.negSucc 2027480, Int.ofNat 3505602, Int.negSucc 2440619, Int.ofNat 1722412, Int.negSucc 41087, Int.negSucc 2725842, Int.ofNat 2567164, Int.negSucc 3538970,
    Int.ofNat 2946821, Int.negSucc 506001, Int.negSucc 1059550, Int.ofNat 2740908, Int.negSucc 2657565, Int.ofNat 1993826, Int.ofNat 318099, Int.negSucc 3062544,
    Int.ofNat 2273063, Int.negSucc 58385, Int.negSucc 958813, Int.ofNat 1653641, Int.negSucc 1752023, Int.negSucc 642337, Int.ofNat 2941333, Int.negSucc 1049238,
    Int.negSucc 2303532, Int.ofNat 1885976, Int.ofNat 961234, Int.negSucc 1618864, Int.ofNat 35869, Int.ofNat 874887, Int.negSucc 357128, Int.negSucc 274791,
    Int.ofNat 268368, Int.ofNat 5492, Int.negSucc 108949, Int.ofNat 45099, Int.ofNat 19230, Int.negSucc 24637, Int.ofNat 5556, Int.ofNat 5082,
    Int.negSucc 4396, Int.ofNat 916, Int.ofNat 721, Int.negSucc 674, Int.ofNat 225, Int.ofNat 24, Int.negSucc 68, Int.ofNat 39,
    Int.negSucc 12, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85160786196, Int.negSucc 172248854408, Int.ofNat 167028850313, Int.negSucc 132661636536, Int.ofNat 60242378428, Int.ofNat 30528608570, Int.negSucc 101395696458, Int.ofNat 124352177109,
    Int.negSucc 101879006311, Int.ofNat 60069035597, Int.negSucc 24915627370, Int.ofNat 6346111286, Int.negSucc 353410554, Int.negSucc 413666714, Int.ofNat 180436801, Int.negSucc 43720523,
    Int.ofNat 4881083, Int.ofNat 1547658, Int.negSucc 1279686, Int.ofNat 1712138, Int.negSucc 2948159, Int.ofNat 1742022, Int.negSucc 873551, Int.ofNat 443759,
    Int.ofNat 1510369, Int.negSucc 1958164, Int.ofNat 1848881, Int.negSucc 945162, Int.negSucc 120268, Int.ofNat 1258090, Int.negSucc 2187109, Int.ofNat 764231,
    Int.ofNat 1175410, Int.negSucc 1155036, Int.ofNat 421172, Int.negSucc 197832, Int.negSucc 764537, Int.ofNat 1563991, Int.ofNat 62503, Int.negSucc 1976322,
    Int.ofNat 856264, Int.ofNat 1403973, Int.negSucc 1228013, Int.negSucc 485296, Int.ofNat 953075, Int.negSucc 105503, Int.negSucc 455240, Int.ofNat 237155,
    Int.ofNat 107494, Int.negSucc 146981, Int.ofNat 21132, Int.ofNat 46725, Int.negSucc 29631, Int.negSucc 1838, Int.ofNat 10783, Int.negSucc 5083,
    Int.negSucc 497, Int.ofNat 1751, Int.negSucc 886, Int.ofNat 76, Int.ofNat 172, Int.negSucc 126, Int.ofNat 43, Int.negSucc 2,
    Int.negSucc 6, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1868261630, Int.negSucc 1248796067, Int.ofNat 22145698597, Int.negSucc 64892659440, Int.ofNat 116712215964, Int.negSucc 148420491251, Int.ofNat 138951506153, Int.negSucc 94706400007,
    Int.ofNat 42646095252, Int.negSucc 6738156148, Int.negSucc 7132744662, Int.ofNat 7237496923, Int.negSucc 3646325731, Int.ofNat 1187448146, Int.negSucc 263833657, Int.ofNat 37645781,
    Int.negSucc 312012, Int.negSucc 1655077, Int.ofNat 795070, Int.negSucc 977462, Int.ofNat 217298, Int.ofNat 969410, Int.negSucc 812049, Int.ofNat 1422955,
    Int.negSucc 1256018, Int.ofNat 516409, Int.ofNat 282586, Int.negSucc 867227, Int.ofNat 966510, Int.negSucc 963377, Int.negSucc 27676, Int.ofNat 1158762,
    Int.negSucc 773685, Int.negSucc 318549, Int.ofNat 421791, Int.negSucc 267518, Int.ofNat 388747, Int.ofNat 346085, Int.negSucc 1111507, Int.ofNat 103502,
    Int.ofNat 1270540, Int.negSucc 654326, Int.negSucc 788723, Int.ofNat 807455, Int.ofNat 179229, Int.negSucc 554917, Int.ofNat 136298, Int.ofNat 221358,
    Int.negSucc 160159, Int.negSucc 26373, Int.ofNat 78463, Int.negSucc 26382, Int.negSucc 16489, Int.ofNat 17547, Int.negSucc 3456, Int.negSucc 3808,
    Int.ofNat 3148, Int.negSucc 664, Int.negSucc 492, Int.ofNat 472, Int.negSucc 165, Int.negSucc 9, Int.ofNat 44, Int.negSucc 26,
    Int.ofNat 8, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 49782495838, Int.ofNat 101498177367, Int.negSucc 101695586471, Int.ofNat 88079421553, Int.negSucc 53491782520, Int.ofNat 5118683968, Int.ofNat 37797205783, Int.negSucc 57938142152,
    Int.ofNat 52735264071, Int.negSucc 33830182547, Int.ofNat 15490648483, Int.negSucc 4733419864, Int.ofNat 731040928, Int.ofNat 70253719, Int.negSucc 67264989, Int.ofNat 19638154,
    Int.negSucc 2766177, Int.negSucc 776350, Int.ofNat 408473, Int.negSucc 514048, Int.ofNat 1284969, Int.negSucc 684163, Int.ofNat 490520, Int.negSucc 325619,
    Int.negSucc 365355, Int.ofNat 742435, Int.negSucc 735099, Int.ofNat 424758, Int.negSucc 198234, Int.negSucc 342949, Int.ofNat 802401, Int.negSucc 326001,
    Int.negSucc 505954, Int.ofNat 341001, Int.ofNat 170419, Int.negSucc 45569, Int.ofNat 120275, Int.negSucc 410351, Int.negSucc 167458, Int.ofNat 848559,
    Int.negSucc 161452, Int.negSucc 831395, Int.ofNat 507609, Int.ofNat 417291, Int.negSucc 530047, Int.negSucc 23789, Int.ofNat 308491, Int.negSucc 126489,
    Int.negSucc 90429, Int.ofNat 99101, Int.negSucc 9306, Int.negSucc 34819, Int.ofNat 21084, Int.ofNat 1444, Int.negSucc 7910, Int.ofNat 3906,
    Int.ofNat 196, Int.negSucc 1253, Int.ofNat 701, Int.negSucc 106, Int.negSucc 107, Int.ofNat 94, Int.negSucc 38, Int.ofNat 6,
    Int.ofNat 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 13776932710, Int.negSucc 25332823926, Int.ofNat 13445129451, Int.ofNat 15288960731, Int.negSucc 55477836951, Int.ofNat 87759577284, Int.negSucc 94081026488, Int.ofNat 73273546726,
    Int.negSucc 40639007517, Int.ofNat 13761855527, Int.negSucc 209346209, Int.negSucc 2952690513, Int.ofNat 1965955715, Int.negSucc 730471773, Int.ofNat 177466240, Int.negSucc 28473814,
    Int.ofNat 1362486, Int.ofNat 889788, Int.negSucc 155102, Int.ofNat 496660, Int.negSucc 200325, Int.negSucc 295799, Int.ofNat 273297, Int.negSucc 464149,
    Int.ofNat 553057, Int.negSucc 363243, Int.negSucc 44634, Int.ofNat 195530, Int.negSucc 327697, Int.ofNat 440888, Int.negSucc 160934, Int.negSucc 388443,
    Int.ofNat 301805, Int.ofNat 240439, Int.negSucc 169426, Int.negSucc 121102, Int.ofNat 17819, Int.negSucc 80253, Int.ofNat 328026, Int.ofNat 73951,
    Int.negSucc 593145, Int.ofNat 199239, Int.ofNat 487609, Int.negSucc 397156, Int.negSucc 169395, Int.ofNat 337536, Int.negSucc 58763, Int.negSucc 153924,
    Int.ofNat 102883, Int.ofNat 21052, Int.negSucc 54779, Int.ofNat 19117, Int.ofNat 11030, Int.negSucc 12717, Int.ofNat 3122, Int.ofNat 2381,
    Int.negSucc 2315, Int.ofNat 657, Int.ofNat 246, Int.negSucc 323, Int.ofNat 139, Int.negSucc 12, Int.negSucc 22, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 22918122314, Int.negSucc 47586112219, Int.ofNat 51446269485, Int.negSucc 53100607989, Int.ofNat 46881374927, Int.negSucc 30530002895, Int.ofNat 8876692085, Int.ofNat 8871094377,
    Int.negSucc 16378137203, Int.ofNat 14454524680, Int.negSucc 8585597031, Int.ofNat 3603673141, Int.negSucc 1049485122, Int.ofNat 199939506, Int.negSucc 20777483, Int.negSucc 1276518,
    Int.ofNat 966577, Int.ofNat 344953, Int.negSucc 155501, Int.ofNat 150353, Int.negSucc 501581, Int.ofNat 322001, Int.negSucc 232971, Int.ofNat 176926,
    Int.ofNat 4328, Int.negSucc 283960, Int.ofNat 276696, Int.negSucc 216242, Int.ofNat 165299, Int.ofNat 19436, Int.negSucc 282341, Int.ofNat 218864,
    Int.ofNat 153489, Int.negSucc 114249, Int.negSucc 155142, Int.ofNat 68030, Int.ofNat 70054, Int.ofNat 38949, Int.ofNat 85059, Int.negSucc 294684,
    Int.negSucc 13284, Int.ofNat 414172, Int.negSucc 206302, Int.negSucc 261037, Int.ofNat 291119, Int.ofNat 29462, Int.negSucc 191785, Int.ofNat 80524,
    Int.ofNat 56553, Int.negSucc 66920, Int.ofNat 9993, Int.ofNat 22239, Int.negSucc 15868, Int.ofNat 616, Int.ofNat 5147, Int.negSucc 3182,
    Int.ofNat 282, Int.ofNat 770, Int.negSucc 559, Int.ofNat 150, Int.ofNat 43, Int.negSucc 64, Int.ofNat 33, Int.negSucc 9,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15476578828, Int.ofNat 30399414083, Int.negSucc 25311288585, Int.ofNat 10114686450, Int.ofNat 14226867803, Int.negSucc 37761120969, Int.ofNat 48782443095, Int.negSucc 43440334445,
    Int.ofNat 28015791348, Int.negSucc 12520411321, Int.ofNat 3029965843, Int.ofNat 415851010, Int.negSucc 737426617, Int.ofNat 339689174, Int.negSucc 92138644, Int.ofNat 16508133,
    Int.negSucc 1205620, Int.negSucc 430092, Int.negSucc 20955, Int.negSucc 148346, Int.ofNat 116883, Int.ofNat 99962, Int.negSucc 125128, Int.ofNat 111276,
    Int.negSucc 235265, Int.ofNat 179454, Int.negSucc 9775, Int.negSucc 55654, Int.ofNat 111204, Int.negSucc 201717, Int.ofNat 171178, Int.ofNat 111495,
    Int.negSucc 167101, Int.negSucc 69151, Int.ofNat 69192, Int.ofNat 124621, Int.negSucc 71836, Int.negSucc 25124, Int.negSucc 39914, Int.negSucc 64377,
    Int.ofNat 231064, Int.negSucc 49527, Int.negSucc 255099, Int.ofNat 197186, Int.ofNat 98898, Int.negSucc 194228, Int.ofNat 41678, Int.ofNat 88459,
    Int.negSucc 68623, Int.negSucc 5776, Int.ofNat 33562, Int.negSucc 15839, Int.negSucc 4287, Int.ofNat 8179, Int.negSucc 3199, Int.negSucc 787,
    Int.ofNat 1446, Int.negSucc 647, Int.ofNat 4, Int.ofNat 163, Int.negSucc 104, Int.ofNat 30, Int.ofNat 2, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4361203412, Int.ofNat 9746838702, Int.negSucc 13534738575, Int.ofNat 20263556791, Int.negSucc 26851380818, Int.ofNat 28294883310, Int.negSucc 22330444161, Int.ofNat 11898437467,
    Int.negSucc 2496034901, Int.negSucc 2401991941, Int.ofNat 3113549643, Int.negSucc 1963741952, Int.ofNat 815884424, Int.negSucc 235316450, Int.ofNat 47387560, Int.negSucc 6123764,
    Int.ofNat 96338, Int.negSucc 66273, Int.ofNat 93058, Int.negSucc 46530, Int.ofNat 156139, Int.negSucc 153047, Int.ofNat 95091, Int.negSucc 63344,
    Int.ofNat 39443, Int.ofNat 93827, Int.negSucc 113569, Int.ofNat 104272, Int.negSucc 76511, Int.ofNat 34677, Int.ofNat 97349, Int.negSucc 151767,
    Int.ofNat 14139, Int.ofNat 51237, Int.ofNat 38415, Int.negSucc 29270, Int.negSucc 74963, Int.ofNat 51181, Int.negSucc 33999, Int.ofNat 61708,
    Int.ofNat 45008, Int.negSucc 180585, Int.ofNat 82215, Int.ofNat 131770, Int.negSucc 154759, Int.negSucc 3655, Int.ofNat 102997, Int.negSucc 57052,
    Int.negSucc 22337, Int.ofNat 40500, Int.negSucc 12872, Int.negSucc 9690, Int.ofNat 10645, Int.negSucc 2629, Int.negSucc 2144, Int.ofNat 2150,
    Int.negSucc 648, Int.negSucc 227, Int.ofNat 322, Int.negSucc 146, Int.ofNat 15, Int.ofNat 24, Int.negSucc 19, Int.ofNat 8,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 7635259884, Int.negSucc 15282083440, Int.ofNat 14296518832, Int.negSucc 10427165445, Int.ofNat 3292735591, Int.ofNat 4828715191, Int.negSucc 10408769635, Int.ofNat 11394861640,
    Int.negSucc 8612434566, Int.ofNat 4655211943, Int.negSucc 1685122239, Int.ofNat 287881817, Int.ofNat 70839609, Int.negSucc 63747914, Int.ofNat 20956371, Int.negSucc 4326730,
    Int.ofNat 408435, Int.ofNat 117100, Int.ofNat 30485, Int.negSucc 5205, Int.negSucc 16155, Int.negSucc 48606, Int.ofNat 68488, Int.negSucc 33024,
    Int.ofNat 76759, Int.negSucc 54703, Int.ofNat 553, Int.ofNat 42330, Int.negSucc 58005, Int.ofNat 90465, Int.negSucc 98272, Int.negSucc 12029,
    Int.ofNat 86895, Int.negSucc 31547, Int.ofNat 567, Int.negSucc 60002, Int.ofNat 40536, Int.ofNat 32077, Int.negSucc 38624, Int.ofNat 51156,
    Int.negSucc 76685, Int.negSucc 1896, Int.ofNat 119463, Int.negSucc 94981, Int.negSucc 39629, Int.ofNat 98932, Int.negSucc 36224, Int.negSucc 36615,
    Int.ofNat 41570, Int.negSucc 6809, Int.negSucc 14783, Int.ofNat 11669, Int.negSucc 1208, Int.negSucc 3536, Int.ofNat 2571, Int.negSucc 449,
    Int.negSucc 497, Int.ofNat 442, Int.negSucc 149, Int.negSucc 14, Int.ofNat 45, Int.negSucc 26, Int.ofNat 8, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 973423705, Int.ofNat 1659959933, Int.negSucc 322533092, Int.negSucc 2625258818, Int.ofNat 6420679730, Int.negSucc 9044661455, Int.ofNat 8911549698, Int.negSucc 6292620568,
    Int.ofNat 2947471707, Int.negSucc 541898969, Int.negSucc 435685736, Int.ofNat 478745966, Int.negSucc 249430458, Int.ofNat 83548582, Int.negSucc 19018449, Int.ofNat 2911505,
    Int.negSucc 159802, Int.ofNat 15386, Int.negSucc 57661, Int.ofNat 35621, Int.negSucc 52543, Int.ofNat 55437, Int.negSucc 33381, Int.ofNat 1320,
    Int.negSucc 469, Int.negSucc 44960, Int.ofNat 57471, Int.negSucc 51648, Int.ofNat 28016, Int.negSucc 8043, Int.negSucc 42173, Int.ofNat 85282,
    Int.negSucc 50861, Int.negSucc 5850, Int.ofNat 7738, Int.negSucc 8782, Int.ofNat 51297, Int.negSucc 50821, Int.ofNat 18806, Int.ofNat 4968,
    Int.negSucc 43446, Int.ofNat 76701, Int.negSucc 31980, Int.negSucc 56817, Int.ofNat 76324, Int.negSucc 12248, Int.negSucc 43531, Int.ofNat 36435,
    Int.ofNat 179, Int.negSucc 18238, Int.ofNat 11394, Int.ofNat 557, Int.negSucc 4808, Int.ofNat 2811, Int.negSucc 134, Int.negSucc 809,
    Int.ofNat 556, Int.negSucc 130, Int.negSucc 61, Int.ofNat 71, Int.negSucc 32, Int.ofNat 6, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1322057902, Int.ofNat 2669982740, Int.negSucc 2737665943, Int.ofNat 2770928253, Int.negSucc 2597305633, Int.ofNat 2072966698, Int.negSucc 1264349228, Int.ofNat 452139016,
    Int.ofNat 82213650, Int.negSucc 262225388, Int.ofNat 214050063, Int.negSucc 108650454, Int.ofNat 37677712, Int.negSucc 9034277, Int.ofNat 1460585, Int.negSucc 101343,
    Int.negSucc 22534, Int.ofNat 5031, Int.negSucc 21829, Int.ofNat 27100, Int.negSucc 23202, Int.ofNat 29516, Int.negSucc 32618, Int.ofNat 21271,
    Int.negSucc 16855, Int.ofNat 4835, Int.ofNat 13928, Int.negSucc 34483, Int.ofNat 44239, Int.negSucc 45419, Int.ofNat 42617, Int.negSucc 6788,
    Int.negSucc 34761, Int.ofNat 44042, Int.negSucc 31699, Int.ofNat 30118, Int.negSucc 16025, Int.negSucc 20323, Int.ofNat 39373, Int.negSucc 39646,
    Int.ofNat 27130, Int.ofNat 11965, Int.negSucc 54042, Int.ofNat 45191, Int.ofNat 8544, Int.negSucc 42550, Int.ofNat 26415, Int.ofNat 6923,
    Int.negSucc 19310, Int.ofNat 9639, Int.ofNat 2395, Int.negSucc 5643, Int.ofNat 2771, Int.ofNat 229, Int.negSucc 1085, Int.ofNat 639,
    Int.negSucc 101, Int.negSucc 109, Int.ofNat 98, Int.negSucc 38, Int.ofNat 3, Int.ofNat 5, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 248074826, Int.negSucc 480710030, Int.ofNat 433299100, Int.negSucc 350992251, Int.ofNat 234651424, Int.negSucc 100741371, Int.negSucc 16361006, Int.ofNat 83239473,
    Int.negSucc 92355964, Int.ofNat 65503382, Int.negSucc 32965786, Int.ofNat 11865072, Int.negSucc 3001834, Int.ofNat 499441, Int.negSucc 30015, Int.negSucc 34063,
    Int.ofNat 27297, Int.negSucc 38364, Int.ofNat 37605, Int.negSucc 32497, Int.ofNat 26095, Int.negSucc 12926, Int.ofNat 696, Int.ofNat 19153,
    Int.negSucc 26027, Int.ofNat 39162, Int.negSucc 37202, Int.ofNat 29749, Int.negSucc 11512, Int.negSucc 8328, Int.ofNat 28463, Int.negSucc 44116,
    Int.ofNat 36800, Int.negSucc 13846, Int.negSucc 5254, Int.ofNat 18884, Int.negSucc 34439, Int.ofNat 32986, Int.negSucc 13261, Int.negSucc 9679,
    Int.ofNat 29491, Int.negSucc 36682, Int.ofNat 15410, Int.ofNat 21054, Int.negSucc 34733, Int.ofNat 14361, Int.ofNat 11960, Int.negSucc 17955,
    Int.ofNat 6776, Int.ofNat 4036, Int.negSucc 5928, Int.ofNat 2434, Int.ofNat 615, Int.negSucc 1294, Int.ofNat 677, Int.negSucc 58,
    Int.negSucc 156, Int.ofNat 122, Int.negSucc 43, Int.ofNat 0, Int.ofNat 9, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7643235, Int.ofNat 12570284, Int.negSucc 4911428, Int.negSucc 6156831, Int.ofNat 17883140, Int.negSucc 26504855, Int.ofNat 28791184, Int.negSucc 24290178,
    Int.ofNat 15981851, Int.negSucc 8054318, Int.ofNat 3016342, Int.negSucc 797306, Int.ofNat 140460, Int.negSucc 5999, Int.negSucc 2207, Int.ofNat 960,
    Int.ofNat 6443, Int.negSucc 7819, Int.ofNat 14792, Int.negSucc 18571, Int.ofNat 21158, Int.negSucc 23925, Int.ofNat 21466, Int.negSucc 18242,
    Int.ofNat 9086, Int.negSucc 90, Int.negSucc 12987, Int.ofNat 23187, Int.negSucc 30166, Int.ofNat 28966, Int.negSucc 21866, Int.ofNat 5184,
    Int.ofNat 14325, Int.negSucc 26414, Int.ofNat 27832, Int.negSucc 21737, Int.ofNat 8725, Int.ofNat 11378, Int.negSucc 24470, Int.ofNat 25235,
    Int.negSucc 14516, Int.negSucc 5606, Int.ofNat 23792, Int.negSucc 22871, Int.ofNat 3251, Int.ofNat 14303, Int.negSucc 14616, Int.ofNat 3419,
    Int.ofNat 5209, Int.negSucc 5639, Int.ofNat 1847, Int.ofNat 981, Int.negSucc 1410, Int.ofNat 659, Int.negSucc 4, Int.negSucc 198,
    Int.ofNat 140, Int.negSucc 45, Int.negSucc 3, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3948216, Int.ofNat 7981661, Int.negSucc 8153152, Int.ofNat 8185593, Int.negSucc 7787086, Int.ofNat 6745778, Int.negSucc 5109138, Int.ofNat 3247532,
    Int.negSucc 1660980, Int.ofNat 653230, Int.negSucc 191176, Int.ofNat 45878, Int.negSucc 19578, Int.ofNat 19859, Int.negSucc 24813, Int.ofNat 27460,
    Int.negSucc 28986, Int.ofNat 28096, Int.negSucc 25071, Int.ofNat 19271, Int.negSucc 11269, Int.ofNat 1903, Int.ofNat 8283, Int.negSucc 17502,
    Int.ofNat 23874, Int.negSucc 26938, Int.ofNat 24548, Int.negSucc 17403, Int.ofNat 6195, Int.ofNat 6956, Int.negSucc 17753, Int.ofNat 24955,
    Int.negSucc 23001, Int.ofNat 13323, Int.negSucc 483, Int.negSucc 11930, Int.ofNat 20346, Int.negSucc 20381, Int.ofNat 10499, Int.ofNat 3282,
    Int.negSucc 14981, Int.ofNat 18765, Int.negSucc 10493, Int.negSucc 4679, Int.ofNat 13758, Int.negSucc 10116, Int.ofNat 249, Int.ofNat 5717,
    Int.negSucc 4848, Int.ofNat 1108, Int.ofNat 1278, Int.negSucc 1422, Int.ofNat 587, Int.ofNat 58, Int.negSucc 231, Int.ofNat 151,
    Int.negSucc 44, Int.negSucc 7, Int.ofNat 15, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 922220, Int.negSucc 1806865, Int.ofNat 1692044, Int.negSucc 1495256, Int.ofNat 1222205, Int.negSucc 898508, Int.ofNat 575149, Int.negSucc 309734,
    Int.ofNat 138060, Int.negSucc 54155, Int.ofNat 24999, Int.negSucc 17655, Int.ofNat 15439, Int.negSucc 13341, Int.ofNat 10278, Int.negSucc 6388,
    Int.ofNat 1549, Int.ofNat 3500, Int.negSucc 9036, Int.ofNat 13664, Int.negSucc 17515, Int.ofNat 19152, Int.negSucc 18645, Int.ofNat 15193,
    Int.negSucc 9181, Int.ofNat 1478, Int.ofNat 7200, Int.negSucc 14347, Int.ofNat 18933, Int.negSucc 18849, Int.ofNat 14081, Int.negSucc 5380,
    Int.negSucc 5301, Int.ofNat 13702, Int.negSucc 17172, Int.ofNat 14937, Int.negSucc 7302, Int.negSucc 3333, Int.ofNat 11895, Int.negSucc 14381,
    Int.ofNat 10009, Int.negSucc 638, Int.negSucc 8491, Int.ofNat 10927, Int.negSucc 5440, Int.negSucc 2168, Int.ofNat 5505, Int.negSucc 3710,
    Int.ofNat 343, Int.ofNat 1463, Int.negSucc 1329, Int.ofNat 469, Int.ofNat 122, Int.negSucc 252, Int.ofNat 152, Int.negSucc 40,
    Int.negSucc 11, Int.ofNat 18, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 126426, Int.ofNat 244165, Int.negSucc 219530, Int.ofNat 181688, Int.negSucc 136597, Int.ofNat 91041, Int.negSucc 52940, Int.ofNat 26182,
    Int.negSucc 11388, Int.ofNat 3849, Int.negSucc 119, Int.negSucc 3388, Int.ofNat 6325, Int.negSucc 9812, Int.ofNat 12493, Int.negSucc 15138,
    Int.ofNat 16429, Int.negSucc 16879, Int.ofNat 15611, Int.negSucc 12827, Int.ofNat 8569, Int.negSucc 2904, Int.negSucc 3030, Int.ofNat 9102,
    Int.negSucc 13462, Int.ofNat 15987, Int.negSucc 15304, Int.ofNat 11674, Int.negSucc 5495, Int.negSucc 2078, Int.ofNat 8928, Int.negSucc 13513,
    Int.ofNat 14015, Int.negSucc 10199, Int.ofNat 3381, Int.ofNat 4196, Int.negSucc 10026, Int.ofNat 11645, Int.negSucc 8251, Int.ofNat 1639,
    Int.ofNat 5052, Int.negSucc 8568, Int.ofNat 6928, Int.negSucc 1469, Int.negSucc 3524, Int.ofNat 4678, Int.negSucc 2433, Int.negSucc 323,
    Int.ofNat 1510, Int.negSucc 1148, Int.ofNat 324, Int.ofNat 179, Int.negSucc 258, Int.ofNat 144, Int.negSucc 33, Int.negSucc 15,
    Int.ofNat 20, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p8 : List (List Int) := [
  [
    Int.ofNat 7082, Int.negSucc 13157, Int.ofNat 9837, Int.negSucc 5378, Int.ofNat 190, Int.ofNat 4267, Int.negSucc 7796, Int.ofNat 9748,
    Int.negSucc 10807, Int.ofNat 11014, Int.negSucc 10949, Int.ofNat 10416, Int.negSucc 9519, Int.ofNat 8130, Int.negSucc 6168, Int.ofNat 3790,
    Int.negSucc 815, Int.negSucc 2246, Int.ofNat 5596, Int.negSucc 8401, Int.ofNat 10803, Int.negSucc 11900, Int.ofNat 11792, Int.negSucc 9965,
    Int.ofNat 6645, Int.negSucc 2186, Int.negSucc 2905, Int.ofNat 7398, Int.negSucc 10652, Int.ofNat 11437, Int.negSucc 9664, Int.ofNat 5428,
    Int.ofNat 187, Int.negSucc 5498, Int.ofNat 8885, Int.negSucc 9196, Int.ofNat 6365, Int.negSucc 1343, Int.negSucc 3687, Int.ofNat 6583,
    Int.negSucc 6221, Int.ofNat 2970, Int.ofNat 1236, Int.negSucc 3808, Int.ofNat 3461, Int.negSucc 1224, Int.negSucc 802, Int.ofNat 1418,
    Int.negSucc 908, Int.ofNat 172, Int.ofNat 222, Int.negSucc 250, Int.ofNat 128, Int.negSucc 23, Int.negSucc 19, Int.ofNat 21,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4102, Int.negSucc 8177, Int.ofNat 8341, Int.negSucc 8312, Int.ofNat 8303, Int.negSucc 7830, Int.ofNat 7269, Int.negSucc 6088,
    Int.ofNat 4908, Int.negSucc 3064, Int.ofNat 1365, Int.ofNat 1012, Int.negSucc 3061, Int.ofNat 5644, Int.negSucc 7613, Int.ofNat 9725,
    Int.negSucc 10885, Int.ofNat 11604, Int.negSucc 11148, Int.ofNat 9719, Int.negSucc 7278, Int.ofNat 3793, Int.negSucc 48, Int.negSucc 4048,
    Int.ofNat 7202, Int.negSucc 9476, Int.ofNat 9854, Int.negSucc 8507, Int.ofNat 5481, Int.negSucc 1318, Int.negSucc 2866, Int.ofNat 6267,
    Int.negSucc 7769, Int.ofNat 7063, Int.negSucc 4333, Int.ofNat 488, Int.ofNat 3171, Int.negSucc 5324, Int.ofNat 5198, Int.negSucc 3037,
    Int.negSucc 41, Int.ofNat 2533, Int.negSucc 3261, Int.ofNat 2134, Int.negSucc 247, Int.negSucc 1050, Int.ofNat 1213, Int.negSucc 643,
    Int.ofNat 33, Int.ofNat 245, Int.negSucc 229, Int.ofNat 107, Int.negSucc 12, Int.negSucc 22, Int.ofNat 21, Int.negSucc 11,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2189, Int.negSucc 4318, Int.ofNat 4516, Int.negSucc 4602, Int.ofNat 4936, Int.negSucc 5164, Int.ofNat 5591, Int.negSucc 5896,
    Int.ofNat 6296, Int.negSucc 6539, Int.ofNat 6727, Int.negSucc 6716, Int.ofNat 6461, Int.negSucc 5973, Int.ofNat 5058, Int.negSucc 3927,
    Int.ofNat 2286, Int.negSucc 562, Int.negSucc 1539, Int.ofNat 3424, Int.negSucc 5278, Int.ofNat 6495, Int.negSucc 7111, Int.ofNat 6779,
    Int.negSucc 5475, Int.ofNat 3378, Int.negSucc 583, Int.negSucc 2187, Int.ofNat 4667, Int.negSucc 6036, Int.ofNat 6132, Int.negSucc 4762,
    Int.ofNat 2280, Int.ofNat 606, Int.negSucc 3121, Int.ofNat 4432, Int.negSucc 4225, Int.ofNat 2603, Int.negSucc 308, Int.negSucc 1707,
    Int.ofNat 2648, Int.negSucc 2258, Int.ofNat 951, Int.ofNat 406, Int.negSucc 1078, Int.ofNat 936, Int.negSucc 389, Int.negSucc 75,
    Int.ofNat 247, Int.negSucc 197, Int.ofNat 82, Int.negSucc 2, Int.negSucc 24, Int.ofNat 21, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3954, Int.ofNat 7810, Int.negSucc 7781, Int.ofNat 7531, Int.negSucc 7350, Int.ofNat 6878, Int.negSucc 6478, Int.ofNat 5684,
    Int.negSucc 4975, Int.ofNat 3772, Int.negSucc 2697, Int.ofNat 1081, Int.ofNat 314, Int.negSucc 2172, Int.ofNat 3656, Int.negSucc 5346,
    Int.ofNat 6469, Int.negSucc 7383, Int.ofNat 7594, Int.negSucc 7170, Int.ofNat 6109, Int.negSucc 4246, Int.ofNat 2135, Int.ofNat 455,
    Int.negSucc 2646, Int.ofNat 4575, Int.negSucc 5536, Int.ofNat 5571, Int.negSucc 4607, Int.ofNat 2753, Int.negSucc 581, Int.negSucc 1617,
    Int.ofNat 3159, Int.negSucc 3782, Int.ofNat 3327, Int.negSucc 1985, Int.ofNat 246, Int.ofNat 1300, Int.negSucc 2124, Int.ofNat 2021,
    Int.negSucc 1178, Int.ofNat 79, Int.ofNat 728, Int.negSucc 938, Int.ofNat 639, Int.negSucc 173, Int.negSucc 147, Int.ofNat 230,
    Int.negSucc 158, Int.ofNat 56, Int.ofNat 6, Int.negSucc 24, Int.ofNat 19, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99, Int.ofNat 185, Int.negSucc 333, Int.ofNat 459, Int.negSucc 734, Int.ofNat 1004, Int.negSucc 1387, Int.ofNat 1791,
    Int.negSucc 2240, Int.ofNat 2730, Int.negSucc 3159, Int.ofNat 3628, Int.negSucc 3891, Int.ofNat 4165, Int.negSucc 4071, Int.ofNat 3939,
    Int.negSucc 3326, Int.ofNat 2640, Int.negSucc 1500, Int.ofNat 333, Int.ofNat 1039, Int.negSucc 2272, Int.ofNat 3276, Int.negSucc 3906,
    Int.ofNat 3901, Int.negSucc 3416, Int.ofNat 2253, Int.negSucc 846, Int.negSucc 759, Int.ofNat 2068, Int.negSucc 2889, Int.ofNat 3008,
    Int.negSucc 2395, Int.ofNat 1292, Int.ofNat 35, Int.negSucc 1137, Int.ofNat 1752, Int.negSucc 1708, Int.ofNat 1128, Int.negSucc 296,
    Int.negSucc 425, Int.ofNat 776, Int.negSucc 703, Int.ofNat 366, Int.negSucc 14, Int.negSucc 180, Int.ofNat 197, Int.negSucc 118,
    Int.ofNat 33, Int.ofNat 13, Int.negSucc 24, Int.ofNat 17, Int.negSucc 7, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2651, Int.negSucc 5230, Int.ofNat 5264, Int.negSucc 5138, Int.ofNat 5115, Int.negSucc 4890, Int.ofNat 4762, Int.negSucc 4370,
    Int.ofNat 4068, Int.negSucc 3440, Int.ofNat 2902, Int.negSucc 2005, Int.ofNat 1219, Int.negSucc 112, Int.negSucc 834, Int.ofNat 1955,
    Int.negSucc 2841, Int.ofNat 3645, Int.negSucc 4146, Int.ofNat 4281, Int.negSucc 4115, Int.ofNat 3418, Int.negSucc 2550, Int.ofNat 1257,
    Int.negSucc 44, Int.negSucc 1214, Int.ofNat 2134, Int.negSucc 2665, Int.ofNat 2759, Int.negSucc 2302, Int.ofNat 1564, Int.negSucc 546,
    Int.negSucc 406, Int.ofNat 1146, Int.negSucc 1507, Int.ofNat 1410, Int.negSucc 965, Int.ofNat 329, Int.ofNat 252, Int.negSucc 602,
    Int.ofNat 645, Int.negSucc 444, Int.ofNat 149, Int.ofNat 84, Int.negSucc 180, Int.ofNat 155, Int.negSucc 80, Int.ofNat 14,
    Int.ofNat 17, Int.negSucc 22, Int.ofNat 14, Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1240, Int.ofNat 2462, Int.negSucc 2384, Int.ofNat 2256, Int.negSucc 2078, Int.ofNat 1815, Int.negSucc 1526, Int.ofNat 1103,
    Int.negSucc 695, Int.ofNat 105, Int.ofNat 397, Int.negSucc 1106, Int.ofNat 1625, Int.negSucc 2325, Int.ofNat 2711, Int.negSucc 3186,
    Int.ofNat 3244, Int.negSucc 3257, Int.ofNat 2843, Int.negSucc 2271, Int.ofNat 1429, Int.negSucc 433, Int.negSucc 511, Int.ofNat 1458,
    Int.negSucc 2008, Int.ofNat 2354, Int.negSucc 2172, Int.ofNat 1726, Int.negSucc 973, Int.ofNat 142, Int.ofNat 581, Int.negSucc 1105,
    Int.ofNat 1270, Int.negSucc 1145, Int.ofNat 757, Int.negSucc 270, Int.negSucc 185, Int.ofNat 475, Int.negSucc 552, Int.ofNat 436,
    Int.negSucc 217, Int.ofNat 1, Int.ofNat 129, Int.negSucc 157, Int.ofNat 112, Int.negSucc 47, Int.ofNat 0, Int.ofNat 19,
    Int.negSucc 19, Int.ofNat 11, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 980, Int.ofNat 1923, Int.negSucc 1979, Int.ofNat 1956, Int.negSucc 2022, Int.ofNat 1998, Int.negSucc 2051, Int.ofNat 2001,
    Int.negSucc 2007, Int.ofNat 1896, Int.negSucc 1812, Int.ofNat 1606, Int.negSucc 1394, Int.ofNat 1075, Int.negSucc 724, Int.ofNat 314,
    Int.ofNat 134, Int.negSucc 554, Int.ofNat 992, Int.negSucc 1291, Int.ofNat 1562, Int.negSucc 1607, Int.ofNat 1572, Int.negSucc 1311,
    Int.ofNat 954, Int.negSucc 487, Int.negSucc 25, Int.ofNat 458, Int.negSucc 836, Int.ofNat 988, Int.negSucc 1003, Int.ofNat 803,
    Int.negSucc 490, Int.ofNat 133, Int.ofNat 198, Int.negSucc 400, Int.ofNat 468, Int.negSucc 389, Int.ofNat 229, Int.negSucc 52,
    Int.negSucc 78, Int.ofNat 133, Int.negSucc 121, Int.ofNat 72, Int.negSucc 22, Int.negSucc 8, Int.ofNat 19, Int.negSucc 16,
    Int.ofNat 9, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 1421, Int.negSucc 2807, Int.ofNat 2791, Int.negSucc 2694, Int.ofNat 2619, Int.negSucc 2434, Int.ofNat 2282, Int.negSucc 1976,
    Int.ofNat 1722, Int.negSucc 1271, Int.ofNat 906, Int.negSucc 321, Int.negSucc 125, Int.ofNat 769, Int.negSucc 1210, Int.ofNat 1762,
    Int.negSucc 2054, Int.ofNat 2319, Int.negSucc 2317, Int.ofNat 2150, Int.negSucc 1805, Int.ofNat 1238, Int.negSucc 679, Int.negSucc 20,
    Int.ofNat 512, Int.negSucc 972, Int.ofNat 1144, Int.negSucc 1151, Int.ofNat 974, Int.negSucc 647, Int.ofNat 325, Int.ofNat 19,
    Int.negSucc 246, Int.ofNat 386, Int.negSucc 410, Int.ofNat 338, Int.negSucc 212, Int.ofNat 69, Int.ofNat 43, Int.negSucc 105,
    Int.ofNat 113, Int.negSucc 83, Int.ofNat 40, Int.negSucc 5, Int.negSucc 13, Int.ofNat 17, Int.negSucc 12, Int.ofNat 6,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 461, Int.ofNat 923, Int.negSucc 880, Int.ofNat 830, Int.negSucc 743, Int.ofNat 634, Int.negSucc 503, Int.ofNat 325,
    Int.negSucc 151, Int.negSucc 93, Int.ofNat 294, Int.negSucc 581, Int.ofNat 770, Int.negSucc 1042, Int.ofNat 1155, Int.negSucc 1323,
    Int.ofNat 1287, Int.negSucc 1262, Int.ofNat 1040, Int.negSucc 792, Int.ofNat 434, Int.negSucc 49, Int.negSucc 292, Int.ofNat 618,
    Int.negSucc 760, Int.ofNat 840, Int.negSucc 708, Int.ofNat 526, Int.negSucc 249, Int.negSucc 8, Int.ofNat 206, Int.negSucc 329,
    Int.ofNat 337, Int.negSucc 287, Int.ofNat 178, Int.negSucc 69, Int.negSucc 26, Int.ofNat 81, Int.negSucc 97, Int.ofNat 81,
    Int.negSucc 49, Int.ofNat 16, Int.ofNat 5, Int.negSucc 14, Int.ofNat 14, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 444, Int.ofNat 868, Int.negSucc 888, Int.ofNat 866, Int.negSucc 882, Int.ofNat 852, Int.negSucc 855, Int.ofNat 805,
    Int.negSucc 783, Int.ofNat 700, Int.negSucc 638, Int.ofNat 516, Int.negSucc 407, Int.ofNat 249, Int.negSucc 99, Int.negSucc 71,
    Int.ofNat 234, Int.negSucc 374, Int.ofNat 503, Int.negSucc 563, Int.ofNat 608, Int.negSucc 558, Int.ofNat 498, Int.negSucc 359,
    Int.ofNat 221, Int.negSucc 63, Int.negSucc 82, Int.ofNat 182, Int.negSucc 263, Int.ofNat 268, Int.negSucc 255, Int.ofNat 189,
    Int.negSucc 114, Int.ofNat 38, Int.ofNat 31, Int.negSucc 68, Int.ofNat 85, Int.negSucc 73, Int.ofNat 50, Int.negSucc 23,
    Int.ofNat 1, Int.ofNat 10, Int.negSucc 13, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 644, Int.negSucc 1272, Int.ofNat 1263, Int.negSucc 1215, Int.ofNat 1177, Int.negSucc 1086, Int.ofNat 1011, Int.negSucc 863,
    Int.ofNat 743, Int.negSucc 529, Int.ofNat 361, Int.negSucc 90, Int.negSucc 106, Int.ofNat 396, Int.negSucc 580, Int.ofNat 817,
    Int.negSucc 923, Int.ofNat 1022, Int.negSucc 994, Int.ofNat 898, Int.negSucc 731, Int.ofNat 473, Int.negSucc 240, Int.negSucc 47,
    Int.ofNat 221, Int.negSucc 384, Int.ofNat 416, Int.negSucc 394, Int.ofNat 313, Int.negSucc 189, Int.ofNat 95, Int.ofNat 3,
    Int.negSucc 51, Int.ofNat 80, Int.negSucc 83, Int.ofNat 69, Int.negSucc 49, Int.ofNat 25, Int.negSucc 6, Int.negSucc 5,
    Int.ofNat 11, Int.negSucc 10, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 375, Int.ofNat 745, Int.negSucc 726, Int.ofNat 694, Int.negSucc 651, Int.ofNat 584, Int.negSucc 514, Int.ofNat 404,
    Int.negSucc 306, Int.ofNat 151, Int.negSucc 30, Int.negSucc 157, Int.ofNat 281, Int.negSucc 469, Int.ofNat 561, Int.negSucc 695,
    Int.ofNat 711, Int.negSucc 736, Int.ofNat 648, Int.negSucc 538, Int.ofNat 368, Int.negSucc 165, Int.negSucc 9, Int.ofNat 197,
    Int.negSucc 282, Int.ofNat 352, Int.negSucc 312, Int.ofNat 251, Int.negSucc 148, Int.ofNat 46, Int.ofNat 22, Int.negSucc 73,
    Int.ofNat 78, Int.negSucc 72, Int.ofNat 49, Int.negSucc 28, Int.ofNat 9, Int.ofNat 2, Int.negSucc 8, Int.ofNat 9,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 59, Int.negSucc 121, Int.ofNat 109, Int.negSucc 101, Int.ofNat 81, Int.negSucc 61, Int.ofNat 33, Int.negSucc 1,
    Int.negSucc 32, Int.ofNat 75, Int.negSucc 109, Int.ofNat 158, Int.negSucc 184, Int.ofNat 226, Int.negSucc 230, Int.ofNat 250,
    Int.negSucc 223, Int.ofNat 207, Int.negSucc 147, Int.ofNat 96, Int.negSucc 23, Int.negSucc 40, Int.ofNat 93, Int.negSucc 136,
    Int.ofNat 139, Int.negSucc 136, Int.ofNat 93, Int.negSucc 56, Int.ofNat 5, Int.ofNat 27, Int.negSucc 46, Int.ofNat 51,
    Int.negSucc 40, Int.ofNat 27, Int.negSucc 10, Int.ofNat 1, Int.ofNat 6, Int.negSucc 7, Int.ofNat 7, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 104, Int.negSucc 203, Int.ofNat 206, Int.negSucc 198, Int.ofNat 198, Int.negSucc 186, Int.ofNat 181, Int.negSucc 162,
    Int.ofNat 150, Int.negSucc 123, Int.ofNat 102, Int.negSucc 66, Int.ofNat 37, Int.ofNat 3, Int.negSucc 36, Int.ofNat 74,
    Int.negSucc 103, Int.ofNat 125, Int.negSucc 138, Int.ofNat 134, Int.negSucc 126, Int.ofNat 97, Int.negSucc 71, Int.ofNat 32,
    Int.negSucc 2, Int.negSucc 26, Int.ofNat 43, Int.negSucc 48, Int.ofNat 49, Int.negSucc 36, Int.ofNat 27, Int.negSucc 13,
    Int.ofNat 4, Int.ofNat 2, Int.negSucc 6, Int.ofNat 7, Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 128, Int.ofNat 253, Int.negSucc 250, Int.ofNat 239, Int.negSucc 230, Int.ofNat 210, Int.negSucc 193, Int.ofNat 160,
    Int.negSucc 134, Int.ofNat 88, Int.negSucc 53, Int.negSucc 3, Int.ofNat 42, Int.negSucc 101, Int.ofNat 135, Int.negSucc 180,
    Int.ofNat 196, Int.negSucc 210, Int.ofNat 197, Int.negSucc 171, Int.ofNat 132, Int.negSucc 76, Int.ofNat 29, Int.ofNat 26,
    Int.negSucc 54, Int.ofNat 80, Int.negSucc 78, Int.ofNat 67, Int.negSucc 47, Int.ofNat 22, Int.negSucc 7, Int.negSucc 6,
    Int.ofNat 9, Int.negSucc 10, Int.ofNat 8, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LL_ccc4_M : List (List Int) := st_LL_ccc4_p0 ++ st_LL_ccc4_p1 ++ st_LL_ccc4_p2 ++ st_LL_ccc4_p3 ++ st_LL_ccc4_p4 ++ st_LL_ccc4_p5 ++ st_LL_ccc4_p6 ++ st_LL_ccc4_p7 ++ st_LL_ccc4_p8 ++ st_LL_ccc4_p9
def st_LL_ccc4 : List (List Int) × Nat := (st_LL_ccc4_M, 1425934891892846)
private def c2_LL_4_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1274314351591601028, Int.negSucc 1452812393616088493, Int.negSucc 1002813904709026813, Int.ofNat 3051059533949006702, Int.negSucc 3454157792789021405, Int.ofNat 2330596729385933123, Int.negSucc 742497135489218534, Int.negSucc 327558206677019753,
    Int.ofNat 605578051072546334, Int.negSucc 400876134388942100, Int.ofNat 124622421563199175, Int.ofNat 22976706502531554, Int.negSucc 49770391364121842, Int.ofNat 30183595511619192, Int.negSucc 11242120097346249, Int.ofNat 2842307100024915,
    Int.negSucc 500652548341377, Int.ofNat 55641077714115, Int.ofNat 224851934372, Int.negSucc 305329554838, Int.ofNat 98725570829, Int.negSucc 651999733297, Int.negSucc 177139116648, Int.ofNat 863419904984,
    Int.negSucc 414472019745, Int.ofNat 370109884986, Int.negSucc 273760996520, Int.negSucc 470124591384, Int.ofNat 602746970142, Int.negSucc 322178950442, Int.negSucc 118506143533, Int.ofNat 283500454048,
    Int.negSucc 154505641933, Int.ofNat 433640816083, Int.ofNat 120680798, Int.negSucc 847970809644, Int.ofNat 152844636432, Int.ofNat 729112001002, Int.negSucc 133548146078, Int.negSucc 412766746346,
    Int.ofNat 49678044656, Int.ofNat 171742294285, Int.ofNat 2648456623, Int.negSucc 57576556292, Int.negSucc 15361120572, Int.ofNat 21147586259, Int.ofNat 12082834852, Int.negSucc 13998789191,
    Int.negSucc 8256995930, Int.ofNat 12781897059, Int.ofNat 7657530287, Int.negSucc 10240213731, Int.negSucc 8961520493, Int.ofNat 4928411482, Int.ofNat 9306952041, Int.ofNat 2120225587,
    Int.negSucc 5558229773, Int.negSucc 6342440293, Int.negSucc 1649088412, Int.ofNat 2436790454, Int.ofNat 3234094539, Int.ofNat 2071538715, Int.ofNat 555827303, Int.negSucc 373414403,
    Int.negSucc 611326068, Int.negSucc 506968178, Int.negSucc 312573810, Int.negSucc 158606670, Int.negSucc 69624137, Int.negSucc 26554032, Int.negSucc 9087500, Int.negSucc 2753415,
    Int.negSucc 757678, Int.negSucc 186436, Int.negSucc 41854, Int.negSucc 8518, Int.negSucc 1609, Int.negSucc 294, Int.negSucc 54, Int.negSucc 11
],
  [
    Int.ofNat 766629752653722804, Int.negSucc 2893069494065447352, Int.ofNat 5744363291593086156, Int.negSucc 7552288509239706802, Int.ofNat 6744106450058092515, Int.negSucc 3877294837193360140, Int.ofNat 816078477957068860, Int.ofNat 954828323259672692,
    Int.negSucc 1231391420868933620, Int.ofNat 723246084381925033, Int.negSucc 185156682376127150, Int.negSucc 70448593916126804, Int.ofNat 100772876303624400, Int.negSucc 55977545157484541, Int.ofNat 19527648246421612, Int.negSucc 4587183556504622,
    Int.ofNat 731417884447062, Int.negSucc 66919515262032, Int.negSucc 2928962653751, Int.negSucc 2476527407006, Int.ofNat 2357215750127, Int.ofNat 269898263073, Int.ofNat 200042605448, Int.ofNat 748342681744,
    Int.negSucc 1917131765307, Int.ofNat 1747133828117, Int.negSucc 357045255113, Int.negSucc 826740083438, Int.ofNat 1174968471155, Int.negSucc 1910946159202, Int.ofNat 595095660348, Int.ofNat 1924325209863,
    Int.negSucc 1748607141170, Int.ofNat 66517962348, Int.ofNat 1358140452175, Int.negSucc 1391815416378, Int.negSucc 596156304067, Int.ofNat 1378767116707, Int.ofNat 199226947854, Int.negSucc 802238556807,
    Int.negSucc 98070176421, Int.ofNat 325050440504, Int.ofNat 75037349238, Int.negSucc 97651301557, Int.negSucc 50615512495, Int.ofNat 28570913116, Int.ofNat 27931643468, Int.negSucc 18451449820,
    Int.negSucc 16500037891, Int.ofNat 19250055170, Int.ofNat 15360248088, Int.negSucc 16532428338, Int.negSucc 18885631811, Int.ofNat 7926403443, Int.ofNat 20086943241, Int.ofNat 4504518097,
    Int.negSucc 12168886270, Int.negSucc 12245296934, Int.negSucc 3059854011, Int.ofNat 4640931071, Int.ofNat 6598539624, Int.ofNat 4117588973, Int.ofNat 1052595244, Int.negSucc 725517778,
    Int.negSucc 1236331944, Int.negSucc 1009410495, Int.negSucc 621432149, Int.negSucc 316619312, Int.negSucc 137599916, Int.negSucc 52953786, Int.negSucc 17909537, Int.negSucc 5476067,
    Int.negSucc 1490832, Int.negSucc 369412, Int.negSucc 82280, Int.negSucc 16792, Int.negSucc 3169, Int.negSucc 574, Int.negSucc 109, Int.negSucc 22
],
  [
    Int.negSucc 6513424335104348632, Int.ofNat 12619468001123561847, Int.negSucc 11168718752157408272, Int.ofNat 8402843765594680706, Int.negSucc 4710587347273332688, Int.ofNat 1205318007011535635, Int.ofNat 1011765094526891502, Int.negSucc 1625272152036258748,
    Int.ofNat 1171590024353636341, Int.negSucc 462376631444072282, Int.ofNat 5735339288493253, Int.ofNat 129648389660894485, Int.negSucc 98330089436651247, Int.ofNat 41940498819549404, Int.negSucc 11236861621467614, Int.ofNat 1746254478585908,
    Int.negSucc 87938838738582, Int.negSucc 34038344263129, Int.ofNat 13826303326965, Int.negSucc 40942818368, Int.ofNat 506760726512, Int.negSucc 1483171700613, Int.negSucc 448548707806, Int.ofNat 1563375334521,
    Int.negSucc 704602275626, Int.ofNat 853769808930, Int.negSucc 680878872671, Int.negSucc 891693200575, Int.ofNat 1117483103376, Int.negSucc 634607535169, Int.negSucc 21706156094, Int.ofNat 418116824024,
    Int.negSucc 434508009462, Int.ofNat 1046198072810, Int.negSucc 10154035638, Int.negSucc 1816342802823, Int.ofNat 371994813001, Int.ofNat 1516698382245, Int.negSucc 321787183008, Int.negSucc 850175713975,
    Int.ofNat 126495087148, Int.ofNat 354222984360, Int.negSucc 3911795870, Int.negSucc 120159776981, Int.negSucc 28563237866, Int.ofNat 44566425876, Int.ofNat 23649322424, Int.negSucc 29022763513,
    Int.negSucc 16058957746, Int.ofNat 26214641455, Int.ofNat 14804645666, Int.negSucc 21171675663, Int.negSucc 17565725348, Int.ofNat 10638109852, Int.ofNat 18591174472, Int.ofNat 3608063985,
    Int.negSucc 11412429159, Int.negSucc 12502428275, Int.negSucc 3018625194, Int.ofNat 5035452458, Int.ofNat 6462919400, Int.ofNat 4049055230, Int.ofNat 1034294812, Int.negSucc 782440674,
    Int.negSucc 1227350228, Int.negSucc 1004208738, Int.negSucc 614710357, Int.negSucc 310022816, Int.negSucc 135377307, Int.negSucc 51393463, Int.negSucc 17498512, Int.negSucc 5278973,
    Int.negSucc 1444809, Int.negSucc 353893, Int.negSucc 78987, Int.negSucc 15999, Int.negSucc 3008, Int.negSucc 548, Int.negSucc 102, Int.negSucc 21
],
  [
    Int.ofNat 7244459949333642199, Int.negSucc 12843772528267319212, Int.ofNat 8582517881039119091, Int.negSucc 3394881802052298519, Int.negSucc 851766107183976407, Int.ofNat 3011992079647104984, Int.negSucc 3095975967072156901, Int.ofNat 1993480460439068295,
    Int.negSucc 755739522855407367, Int.negSucc 4747781306934580, Int.ofNat 235960327793267978, Int.negSucc 182525051133361226, Int.ofNat 77635210301695692, Int.negSucc 17452415765676259, Int.negSucc 332782685581164, Int.ofNat 1580960721505107,
    Int.negSucc 515753277781305, Int.ofNat 96359538911483, Int.negSucc 10639328537844, Int.negSucc 5149329372069, Int.ofNat 1831571832936, Int.ofNat 312597720761, Int.ofNat 709751312022, Int.ofNat 878408865738,
    Int.negSucc 2130174219870, Int.ofNat 1636430597514, Int.negSucc 425087953504, Int.negSucc 675478068292, Int.ofNat 1290524200785, Int.negSucc 2038543689690, Int.ofNat 485061965296, Int.ofNat 2033260727480,
    Int.negSucc 1564227798499, Int.negSucc 73820844310, Int.ofNat 1115958713325, Int.negSucc 1238658617244, Int.negSucc 384708412113, Int.ofNat 1264040142196, Int.ofNat 67059357424, Int.negSucc 743113083973,
    Int.negSucc 34879271880, Int.ofNat 304770077665, Int.ofNat 50361575403, Int.negSucc 94364505206, Int.negSucc 41543183760, Int.ofNat 29780497111, Int.ofNat 23648695790, Int.negSucc 19960835763,
    Int.negSucc 13502734195, Int.ofNat 20488816205, Int.ofNat 13027483969, Int.negSucc 17745319608, Int.negSucc 17407767515, Int.ofNat 9191733527, Int.ofNat 19719114747, Int.ofNat 3500345088,
    Int.negSucc 12735978743, Int.negSucc 11985970090, Int.negSucc 2432273878, Int.ofNat 4961171960, Int.ofNat 6554489441, Int.ofNat 3944629638, Int.ofNat 896172979, Int.negSucc 797603294,
    Int.negSucc 1242029230, Int.negSucc 990862424, Int.negSucc 600315506, Int.negSucc 302347162, Int.negSucc 130060764, Int.negSucc 49543222, Int.negSucc 16609690, Int.negSucc 5025597,
    Int.negSucc 1356167, Int.negSucc 332260, Int.negSucc 73303, Int.negSucc 14789, Int.negSucc 2769, Int.negSucc 500, Int.negSucc 96, Int.negSucc 20
],
  [
    Int.negSucc 1164676102553582224, Int.ofNat 802692882864061464, Int.ofNat 2782595993062159607, Int.negSucc 6180897790928829714, Int.ofNat 7492777652022353471, Int.negSucc 6334866309379429046, Int.ofNat 3773046766909460406, Int.negSucc 1303814188259405354,
    Int.negSucc 157814054458868040, Int.ofNat 576833313970293808, Int.negSucc 427290076700975857, Int.ofNat 174691583360725848, Int.negSucc 27477202548939640, Int.negSucc 13875303197945322, Int.ofNat 11190659425375304, Int.negSucc 3727420438495256,
    Int.ofNat 676813726413314, Int.negSucc 72480872610798, Int.ofNat 867887450532, Int.ofNat 4556283298414, Int.ofNat 2052678618157, Int.negSucc 1785042182966, Int.negSucc 716903250060, Int.ofNat 928276294206,
    Int.negSucc 394789762667, Int.ofNat 1238235778270, Int.negSucc 1035647623231, Int.negSucc 722184453010, Int.ofNat 816385344454, Int.negSucc 657390632316, Int.ofNat 666325606554, Int.ofNat 31440631937,
    Int.negSucc 862645009583, Int.ofNat 1524267183139, Int.ofNat 10795586524, Int.negSucc 2130085877760, Int.ofNat 531209038349, Int.ofNat 1661514250868, Int.negSucc 463185039970, Int.negSucc 908262013655,
    Int.ofNat 198202466229, Int.ofNat 379638871739, Int.negSucc 28543667103, Int.negSucc 132569142602, Int.negSucc 22605879961, Int.ofNat 50311954735, Int.ofNat 22007171822, Int.negSucc 31520058423,
    Int.negSucc 14534677842, Int.ofNat 27771481973, Int.ofNat 13130952577, Int.negSucc 22980576097, Int.negSucc 16359781989, Int.ofNat 12857014275, Int.ofNat 18407232603, Int.ofNat 1706346493,
    Int.negSucc 12239189418, Int.negSucc 11891428392, Int.negSucc 2175059655, Int.ofNat 5485187805, Int.ofNat 6422760141, Int.ofNat 3761983575, Int.ofNat 806839212, Int.negSucc 882013156,
    Int.negSucc 1237196764, Int.negSucc 973841504, Int.negSucc 583580833, Int.negSucc 289065831, Int.negSucc 124242265, Int.negSucc 46518765, Int.negSucc 15595716, Int.negSucc 4643981,
    Int.negSucc 1250330, Int.negSucc 302040, Int.negSucc 66237, Int.negSucc 13227, Int.negSucc 2452, Int.negSucc 445, Int.negSucc 84, Int.negSucc 18
],
  [
    Int.negSucc 6127700507544422261, Int.ofNat 12719939545582470831, Int.negSucc 13378882822447656043, Int.ofNat 12749639860589471341, Int.negSucc 10044154813693209980, Int.ofNat 5934761566969904404, Int.negSucc 2004218078257384960, Int.negSucc 467096248824662694,
    Int.ofNat 1249512184414158272, Int.negSucc 973288883378321604, Int.ofNat 432359424512667779, Int.negSucc 74621505217098360, Int.negSucc 44275106757514740, Int.ofNat 41240565013127776, Int.negSucc 16417006105880292, Int.ofNat 3525624326638923,
    Int.negSucc 323912376418513, Int.negSucc 4580361936551, Int.ofNat 12439534170751, Int.negSucc 8122041984658, Int.negSucc 753484719770, Int.negSucc 151796100833, Int.ofNat 1646206521359, Int.ofNat 1336582530974,
    Int.negSucc 2312243362668, Int.ofNat 1260199957371, Int.negSucc 625162221713, Int.negSucc 374935365969, Int.ofNat 1505830454731, Int.negSucc 2097182080835, Int.ofNat 183289041168, Int.ofNat 2041116512848,
    Int.negSucc 1034529247991, Int.negSucc 257114924210, Int.ofNat 489084360269, Int.negSucc 936323170643, Int.ofNat 121727311484, Int.ofNat 1009266574857, Int.negSucc 235310884954, Int.negSucc 605461136282,
    Int.ofNat 106795117795, Int.ofNat 255860312917, Int.negSucc 4990106636, Int.negSucc 85539339180, Int.negSucc 21075644134, Int.ofNat 31889390874, Int.ofNat 14233395706, Int.negSucc 22931883583,
    Int.negSucc 7165409810, Int.ofNat 22837865247, Int.ofNat 8096605819, Int.negSucc 20021206935, Int.negSucc 14131748217, Int.ofNat 11653750565, Int.ofNat 18659795212, Int.ofNat 1435838998,
    Int.negSucc 13676388213, Int.negSucc 11352618068, Int.negSucc 1193471054, Int.ofNat 5544701454, Int.ofNat 6417163604, Int.ofNat 3585861332, Int.ofNat 596137457, Int.negSucc 928135325,
    Int.negSucc 1245396132, Int.negSucc 951206472, Int.negSucc 558703985, Int.negSucc 274987695, Int.negSucc 115926052, Int.negSucc 43256545, Int.negSucc 14249498, Int.negSucc 4220675,
    Int.negSucc 1118752, Int.negSucc 267864, Int.negSucc 57958, Int.negSucc 11428, Int.negSucc 2108, Int.negSucc 379, Int.negSucc 74, Int.negSucc 16
],
  [
    Int.ofNat 8342054846180550918, Int.negSucc 16166065440630625535, Int.ofNat 14357711630880599506, Int.negSucc 10945781777101513584, Int.ofNat 6347372529264287138, Int.negSucc 1841550245246974281, Int.negSucc 1205042877139866787, Int.ofNat 2261019536993507642,
    Int.negSucc 1837467424307540676, Int.ofNat 910780568693317898, Int.negSucc 205131265706512100, Int.negSucc 84154559388717604, Int.ofNat 105222427985716068, Int.negSucc 50787346297306933, Int.ofNat 13285883142775652, Int.negSucc 1337615691636758,
    Int.negSucc 153552764561944, Int.ofNat 27886907451780, Int.negSucc 10552009289230, Int.ofNat 3549851708884, Int.ofNat 6077610113804, Int.negSucc 1030676845079, Int.negSucc 877439040198, Int.negSucc 520521668507,
    Int.negSucc 193071327762, Int.ofNat 1942462948975, Int.negSucc 1439114610172, Int.negSucc 343391786380, Int.ofNat 238968418111, Int.negSucc 887904920312, Int.ofNat 1864641375844, Int.negSucc 360086817409,
    Int.negSucc 1683309465364, Int.ofNat 2063985609642, Int.ofNat 195366743659, Int.negSucc 2450789951140, Int.ofNat 665004949720, Int.ofNat 1777763185408, Int.negSucc 618648878129, Int.negSucc 942406306600,
    Int.ofNat 282318860338, Int.ofNat 395598642668, Int.negSucc 58549650673, Int.negSucc 143224538014, Int.negSucc 14591245215, Int.ofNat 55885136404, Int.ofNat 18935000466, Int.negSucc 33613231499,
    Int.negSucc 11445062349, Int.ofNat 28985065278, Int.ofNat 9873618581, Int.negSucc 25054538337, Int.negSucc 13913445208, Int.ofNat 16075191659, Int.ofNat 17711747087, Int.negSucc 1428354081,
    Int.negSucc 13397424004, Int.negSucc 10681098094, Int.negSucc 767073416, Int.ofNat 6112798435, Int.ofNat 6278041755, Int.ofNat 3271999098, Int.ofNat 445326828, Int.negSucc 1024200324,
    Int.negSucc 1240297236, Int.negSucc 919943599, Int.negSucc 532591752, Int.negSucc 256206146, Int.negSucc 107229504, Int.negSucc 39240240, Int.negSucc 12815343, Int.negSucc 3733121,
    Int.negSucc 977429, Int.negSucc 230586, Int.negSucc 49080, Int.negSucc 9568, Int.negSucc 1736, Int.negSucc 315, Int.negSucc 61, Int.negSucc 14
],
  [
    Int.negSucc 4851009853524553562, Int.ofNat 8909984209278395419, Int.negSucc 6623605007900203090, Int.ofNat 3270036621330021107, Int.ofNat 218777196190733195, Int.negSucc 2699986677779705842, Int.ofNat 3492297767876126411, Int.negSucc 2805080085432939162,
    Int.ofNat 1494610139723335427, Int.negSucc 400820352478985908, Int.negSucc 126787024874731532, Int.ofNat 208400794874605737, Int.negSucc 118889839578772177, Int.ofNat 37220038012947454, Int.negSucc 4563061859442367, Int.negSucc 844425515787311,
    Int.ofNat 221310329514114, Int.ofNat 33076147957696, Int.ofNat 13607980333142, Int.negSucc 3766386170962, Int.negSucc 4787552032540, Int.negSucc 2767427110791, Int.ofNat 2239678709826, Int.ofNat 2305240252424,
    Int.negSucc 1808321713075, Int.ofNat 477013650144, Int.negSucc 1088676944036, Int.negSucc 2966850977, Int.ofNat 1701083852610, Int.negSucc 1656683480775, Int.negSucc 340096024952, Int.ofNat 1474355928483,
    Int.ofNat 29122121575, Int.negSucc 213645838707, Int.negSucc 704906264842, Int.negSucc 563675118770, Int.ofNat 1026326703941, Int.ofNat 611565489487, Int.negSucc 750902238601, Int.negSucc 374516889998,
    Int.ofNat 342961734728, Int.ofNat 170797603578, Int.negSucc 97302239094, Int.negSucc 69224253345, Int.ofNat 13261599327, Int.ofNat 34669984298, Int.negSucc 1080817136, Int.negSucc 27184575652,
    Int.ofNat 2688038713, Int.ofNat 25915686616, Int.ofNat 359669534, Int.negSucc 22955536120, Int.negSucc 8604855383, Int.ofNat 15087318838, Int.ofNat 16329420239, Int.negSucc 1740531905,
    Int.negSucc 14588207848, Int.negSucc 10135858494, Int.ofNat 590724668, Int.ofNat 6268927177, Int.ofNat 6099866059, Int.ofNat 3024811233, Int.ofNat 181369476, Int.negSucc 1090162487,
    Int.negSucc 1232334528, Int.negSucc 886631962, Int.negSucc 498313714, Int.negSucc 236972046, Int.negSucc 96972843, Int.negSucc 35062530, Int.negSucc 11248539, Int.negSucc 3224657,
    Int.negSucc 831528, Int.negSucc 192172, Int.negSucc 40346, Int.negSucc 7688, Int.negSucc 1390, Int.negSucc 251, Int.negSucc 50, Int.negSucc 11
]
]

private def c2_LL_4_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 78247710191519834, Int.ofNat 639217181462170485, Int.negSucc 1906647376637570817, Int.ofNat 3429608837039912801, Int.negSucc 4475316664020935806, Int.ofNat 4478415507795111185, Int.negSucc 3422875114943954317, Int.ofNat 1864199979164541635,
    Int.negSucc 522205001850383169, Int.negSucc 196076464848172552, Int.ofNat 343924537522742776, Int.negSucc 220363591223256642, Int.ofNat 79619661687289097, Int.negSucc 11772088717131504, Int.negSucc 2658565046628504, Int.ofNat 1104287349120401,
    Int.ofNat 166694923593100, Int.negSucc 65452838741537, Int.negSucc 34855208326273, Int.negSucc 4175075784299, Int.ofNat 9366128912151, Int.ofNat 2606030363398, Int.ofNat 489639443543, Int.negSucc 2748403947393,
    Int.negSucc 793280049473, Int.ofNat 2706726925812, Int.negSucc 1562873644993, Int.ofNat 421991606575, Int.negSucc 526009933625, Int.negSucc 1611199183540, Int.ofNat 3310939968251, Int.negSucc 270294266393,
    Int.negSucc 2790199960001, Int.ofNat 2127218159101, Int.ofNat 643059955699, Int.negSucc 2360636437853, Int.ofNat 608869183618, Int.ofNat 1617731819977, Int.negSucc 668570853322, Int.negSucc 833459514963,
    Int.ofNat 322465760780, Int.ofNat 353186855771, Int.negSucc 76101583901, Int.negSucc 133858164903, Int.negSucc 7412527921, Int.ofNat 54279918463, Int.ofNat 13763815068, Int.negSucc 31950953628,
    Int.negSucc 5927811245, Int.ofNat 27702477608, Int.ofNat 4387198867, Int.negSucc 25858474217, Int.negSucc 9632809394, Int.ofNat 19388796338, Int.ofNat 15928408456, Int.negSucc 5577199180,
    Int.negSucc 14511074596, Int.negSucc 8659555684, Int.ofNat 1159209620, Int.ofNat 6732618593, Int.ofNat 5926057229, Int.ofNat 2578761536, Int.negSucc 17337237, Int.negSucc 1175470817,
    Int.negSucc 1219772468, Int.negSucc 839738203, Int.negSucc 463952227, Int.negSucc 214557046, Int.negSucc 86475278, Int.negSucc 30653599, Int.negSucc 9641466, Int.negSucc 2721735,
    Int.negSucc 684479, Int.negSucc 155987, Int.negSucc 31815, Int.negSucc 5996, Int.negSucc 1063, Int.negSucc 195, Int.negSucc 40, Int.negSucc 9
],
  [
    Int.ofNat 2552313014034809020, Int.negSucc 5176177824211756731, Int.ofNat 5277673685872684717, Int.negSucc 5126597446779627673, Int.ofNat 4446246450010562080, Int.negSucc 3197332956460752767, Int.ofNat 1683713305081126297, Int.negSucc 391131206328916809,
    Int.negSucc 335268482532660601, Int.ofNat 491234777370252514, Int.negSucc 332168553429407102, Int.ofNat 132667938459751412, Int.negSucc 22433824831580495, Int.negSucc 5990863743326401, Int.ofNat 3345715145951685, Int.ofNat 322576301171084,
    Int.negSucc 427853090408894, Int.negSucc 53593828340761, Int.ofNat 56269216139252, Int.ofNat 19096375056524, Int.negSucc 4724885346371, Int.negSucc 8200563879425, Int.ofNat 65604561637, Int.ofNat 2975110445460,
    Int.ofNat 380504435518, Int.negSucc 391589276510, Int.negSucc 1866552558440, Int.ofNat 197217836888, Int.ofNat 1458168743997, Int.negSucc 164924739909, Int.negSucc 757915260364, Int.negSucc 315273734633,
    Int.ofNat 1493812654535, Int.ofNat 526005518585, Int.negSucc 2402330860794, Int.negSucc 365837750228, Int.ofNat 2272927969211, Int.ofNat 172668909303, Int.negSucc 1437222797392, Int.negSucc 86476159407,
    Int.ofNat 651607441738, Int.ofNat 61290123522, Int.negSucc 218405932714, Int.negSucc 48786334960, Int.ofNat 58733067855, Int.ofNat 38598148642, Int.negSucc 20848875401, Int.negSucc 32136459943,
    Int.ofNat 14993338750, Int.ofNat 28807761550, Int.negSucc 9659428808, Int.negSucc 25680369335, Int.negSucc 664672644, Int.ofNat 18937046507, Int.ofNat 12081998423, Int.negSucc 5945525279,
    Int.negSucc 14869435257, Int.negSucc 8085363131, Int.ofNat 2749929262, Int.ofNat 6936504931, Int.ofNat 5504360432, Int.ofNat 2259007325, Int.negSucc 299158933, Int.negSucc 1245306932,
    Int.negSucc 1186565910, Int.negSucc 794429557, Int.negSucc 422641270, Int.negSucc 191974314, Int.negSucc 75571363, Int.negSucc 26173081, Int.negSucc 8102215, Int.negSucc 2220339,
    Int.negSucc 551052, Int.negSucc 121277, Int.negSucc 24411, Int.negSucc 4454, Int.negSucc 789, Int.negSucc 147, Int.negSucc 31, Int.negSucc 8
],
  [
    Int.negSucc 2166723341980641775, Int.ofNat 4204792099201271355, Int.negSucc 3793653388727715232, Int.ofNat 3061257115047967818, Int.negSucc 2044213018221980253, Int.ofNat 924113665325060630, Int.ofNat 12794148001774586, Int.negSucc 533338483437033711,
    Int.ofNat 607889211518449600, Int.negSucc 411030920625809129, Int.ofNat 173738238704358381, Int.negSucc 31247720705666833, Int.negSucc 10706978433894432, Int.ofNat 6965567857442243, Int.ofNat 380446012887312, Int.negSucc 1259971972641632,
    Int.ofNat 68990680381606, Int.ofNat 223003734147852, Int.negSucc 13302756650521, Int.negSucc 42847924074274, Int.negSucc 1971620090297, Int.ofNat 7361522979643, Int.ofNat 6039881913246, Int.negSucc 3671814910530,
    Int.negSucc 2793817910870, Int.ofNat 2461020848138, Int.negSucc 1173654803692, Int.ofNat 1722001696633, Int.negSucc 920729157111, Int.negSucc 2940964501318, Int.ofNat 3991520686090, Int.ofNat 868022482246,
    Int.negSucc 3467534883253, Int.ofNat 935184506554, Int.ofNat 1154207643804, Int.negSucc 1229523723667, Int.ofNat 285424707242, Int.ofNat 812207104901, Int.negSucc 501981611154, Int.negSucc 408024381707,
    Int.ofNat 258424739380, Int.ofNat 182447868576, Int.negSucc 62380740984, Int.negSucc 78663213578, Int.negSucc 3092827823, Int.ofNat 35960975638, Int.ofNat 5032695278, Int.negSucc 22305861735,
    Int.ofNat 3163060249, Int.ofNat 21252798493, Int.negSucc 3989862222, Int.negSucc 23294278182, Int.negSucc 2901741128, Int.ofNat 21320110851, Int.ofNat 12331613855, Int.negSucc 10146582500,
    Int.negSucc 14997255652, Int.negSucc 5694513596, Int.ofNat 3447658485, Int.ofNat 7097451770, Int.ofNat 5257363265, Int.ofNat 1711139955, Int.negSucc 525885747, Int.negSucc 1294788538,
    Int.negSucc 1158370742, Int.negSucc 733017714, Int.negSucc 382036480, Int.negSucc 168315409, Int.negSucc 64562987, Int.negSucc 21970176, Int.negSucc 6572782, Int.negSucc 1779425,
    Int.negSucc 423970, Int.negSucc 92156, Int.negSucc 17775, Int.negSucc 3211, Int.negSucc 562, Int.negSucc 108, Int.negSucc 25, Int.negSucc 6
],
  [
    Int.ofNat 770225337580606575, Int.negSucc 1419645231957072709, Int.ofNat 1073558794848175908, Int.negSucc 560770328565648131, Int.negSucc 3472701888638427, Int.ofNat 462331619814461183, Int.negSucc 682349230419327621, Int.ofNat 634148884525962817,
    Int.negSucc 414823813336890248, Int.ofNat 178315758911336269, Int.negSucc 31074205827267063, Int.negSucc 15631528397671860, Int.ofNat 10482461670401146, Int.ofNat 517478815550361, Int.negSucc 2548540040345757, Int.ofNat 445865319703290,
    Int.ofNat 501311886464447, Int.negSucc 167476833875342, Int.negSucc 95441380717894, Int.ofNat 38647628097943, Int.ofNat 23309283961352, Int.negSucc 6934606909811, Int.negSucc 6937425280466, Int.negSucc 216761159848,
    Int.ofNat 4069692112314, Int.negSucc 152069669744, Int.negSucc 2387261928948, Int.negSucc 14645863100, Int.negSucc 82460917939, Int.ofNat 2416774241329, Int.negSucc 81960482821, Int.negSucc 3519261062098,
    Int.ofNat 2404554336948, Int.ofNat 2314100373404, Int.negSucc 3823670804279, Int.negSucc 701365940476, Int.ofNat 3339902789768, Int.negSucc 58094906300, Int.negSucc 2011593800149, Int.ofNat 131040291155,
    Int.ofNat 907581588552, Int.negSucc 23799359517, Int.negSucc 321479955906, Int.negSucc 37253866533, Int.ofNat 98957502988, Int.ofNat 44755429424, Int.negSucc 38352800825, Int.negSucc 36118323583,
    Int.ofNat 26042030473, Int.ofNat 29626740916, Int.negSucc 19800825528, Int.negSucc 26598930442, Int.ofNat 8906136129, Int.ofNat 22091397528, Int.ofNat 5582604113, Int.negSucc 10762124396,
    Int.negSucc 13814431787, Int.negSucc 5017967119, Int.ofNat 4959524596, Int.ofNat 7282556532, Int.ofNat 4561897550, Int.ofNat 1322630644, Int.negSucc 776089898, Int.negSucc 1349109699,
    Int.negSucc 1095053605, Int.negSucc 675748908, Int.negSucc 337415088, Int.negSucc 144652253, Int.negSucc 54304133, Int.negSucc 17789179, Int.negSucc 5260611, Int.negSucc 1359180,
    Int.negSucc 320555, Int.negSucc 66187, Int.negSucc 12600, Int.negSucc 2195, Int.negSucc 388, Int.negSucc 79, Int.negSucc 19, Int.negSucc 5
],
  [
    Int.ofNat 124961459496825900, Int.negSucc 296303399707744738, Int.ofNat 417803493955475130, Int.negSucc 564374878596064126, Int.ofNat 666239216941007022, Int.negSucc 662241680221048674, Int.ofNat 536312989782090262, Int.negSucc 334881349057724251,
    Int.ofNat 141290862063367077, Int.negSucc 20596731634819856, Int.negSucc 18287973740463345, Int.ofNat 11476569399733092, Int.ofNat 1185708699677954, Int.negSucc 3895482432813529, Int.ofNat 925471169119060, Int.ofNat 869747350770901,
    Int.negSucc 486007076606624, Int.negSucc 127917974404464, Int.ofNat 142898319077753, Int.ofNat 17968623157620, Int.negSucc 34760879228411, Int.negSucc 7754766983777, Int.ofNat 12193553027532, Int.ofNat 1806235403314,
    Int.negSucc 4150846433113, Int.negSucc 294577979849, Int.negSucc 845333382562, Int.ofNat 3042529950375, Int.ofNat 163127128810, Int.negSucc 3997965075307, Int.ofNat 2083847882245, Int.ofNat 2868999413361,
    Int.negSucc 2171876708015, Int.negSucc 1857244255877, Int.ofNat 938254356743, Int.ofNat 1338685515137, Int.negSucc 56693728114, Int.negSucc 884180861779, Int.negSucc 156885898135, Int.ofNat 448145368222,
    Int.ofNat 88854953679, Int.negSucc 162608693670, Int.negSucc 19103237401, Int.ofNat 39544799975, Int.ofNat 2494765553, Int.negSucc 5187281540, Int.negSucc 9960913481, Int.negSucc 2240779790,
    Int.ofNat 16717883444, Int.ofNat 7893195163, Int.negSucc 15361100429, Int.negSucc 15429116492, Int.ofNat 6485400809, Int.ofNat 20000058144, Int.ofNat 6285776622, Int.negSucc 14034060772,
    Int.negSucc 14105857203, Int.negSucc 1897142873, Int.ofNat 5767959222, Int.ofNat 6946583533, Int.ofNat 4199894198, Int.ofNat 744154496, Int.negSucc 1002410275, Int.negSucc 1342095761,
    Int.negSucc 1044628877, Int.negSucc 604334201, Int.negSucc 293694774, Int.negSucc 122285336, Int.negSucc 44073394, Int.negSucc 14260830, Int.negSucc 4001863, Int.negSucc 1026218,
    Int.negSucc 228060, Int.negSucc 46544, Int.negSucc 8391, Int.negSucc 1450, Int.negSucc 263, Int.negSucc 55, Int.negSucc 15, Int.negSucc 4
],
  [
    Int.negSucc 297812129381751963, Int.ofNat 594978938325274219, Int.negSucc 585988183651967583, Int.ofNat 551311475559640896, Int.negSucc 474237171382552199, Int.ofNat 353125717686008521, Int.negSucc 210225246826604322, Int.ofNat 84258394501077978,
    Int.negSucc 7304367587871269, Int.negSucc 16232740118937855, Int.ofNat 8700010653465368, Int.ofNat 2437322105884487, Int.negSucc 4605775604078230, Int.ofNat 1094444105441929, Int.ofNat 1280138534002988, Int.negSucc 873900532131366,
    Int.negSucc 137632279238952, Int.ofNat 313341196563651, Int.negSucc 31766323777282, Int.negSucc 81224862880670, Int.ofNat 16587222003679, Int.ofNat 22845517668327, Int.negSucc 4387846916033, Int.negSucc 10147247085022,
    Int.ofNat 4315734839554, Int.ofNat 1739614328024, Int.negSucc 994174074718, Int.ofNat 4010948266, Int.negSucc 3566754142776, Int.ofNat 4334960130692, Int.ofNat 2822718498303, Int.negSucc 6502795137591,
    Int.ofNat 1011785119677, Int.ofNat 4444391330672, Int.negSucc 3272646226501, Int.negSucc 1592392012500, Int.ofNat 3058005876287, Int.ofNat 156739976341, Int.negSucc 1851121277258, Int.ofNat 105290668420,
    Int.ofNat 839946391470, Int.negSucc 12744551627, Int.negSucc 305389594078, Int.negSucc 51156098055, Int.ofNat 98792089154, Int.ofNat 51791978479, Int.negSucc 40107735702, Int.negSucc 35103135889,
    Int.ofNat 28928713931, Int.ofNat 25119908524, Int.negSucc 25738522623, Int.negSucc 23266560118, Int.ofNat 17739812462, Int.ofNat 22735404300, Int.negSucc 2648943194, Int.negSucc 15221220647,
    Int.negSucc 10862589068, Int.negSucc 989036484, Int.ofNat 6742218339, Int.ofNat 7020524502, Int.ofNat 3282186011, Int.ofNat 305848353, Int.negSucc 1167930802, Int.negSucc 1361143411,
    Int.negSucc 953725029, Int.negSucc 537685828, Int.negSucc 250338585, Int.negSucc 99992961, Int.negSucc 35485648, Int.negSucc 10841059, Int.negSucc 3026531, Int.negSucc 725627,
    Int.negSucc 159997, Int.negSucc 30493, Int.negSucc 5415, Int.negSucc 919, Int.negSucc 170, Int.negSucc 42, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.ofNat 169938928132738938, Int.negSucc 329336193848526267, Int.ofNat 297285099210428720, Int.negSucc 244020974517131089, Int.ofNat 174219829408499976, Int.negSucc 99640089085558833, Int.ofNat 36992525890623805, Int.ofNat 101841600918834,
    Int.negSucc 9946720314186067, Int.ofNat 3806667566185187, Int.ofNat 3356528031563746, Int.negSucc 4053235718737443, Int.ofNat 616207460473277, Int.ofNat 1646028053986380, Int.negSucc 1127442927129499, Int.negSucc 168823603285753,
    Int.ofNat 505878690646851, Int.negSucc 114613491373367, Int.negSucc 138508530031612, Int.ofNat 70614717271269, Int.ofNat 30662584535791, Int.negSucc 26923092040992, Int.negSucc 6570919895487, Int.ofNat 9217667002885,
    Int.ofNat 1574240529974, Int.negSucc 3705385227368, Int.negSucc 1761123547720, Int.ofNat 2100797015759, Int.ofNat 3046986184769, Int.negSucc 2103028714226, Int.negSucc 3360563244899, Int.ofNat 3524596785833,
    Int.ofNat 2385640327820, Int.negSucc 4768462399028, Int.negSucc 1064527259954, Int.ofNat 4449274458751, Int.ofNat 226212010302, Int.negSucc 2986310177391, Int.ofNat 49359953161, Int.ofNat 1509230804603,
    Int.negSucc 52779543276, Int.negSucc 593718230818, Int.ofNat 4947514582, Int.ofNat 190566138423, Int.ofNat 24233365179, Int.negSucc 58481830981, Int.negSucc 33947719514, Int.ofNat 23552055092,
    Int.ofNat 33718623867, Int.negSucc 10420587432, Int.negSucc 28102523119, Int.negSucc 2114267113, Int.ofNat 17531501839, Int.ofNat 13928910896, Int.negSucc 2256158612, Int.negSucc 15744037510,
    Int.negSucc 11115616437, Int.ofNat 2233212182, Int.ofNat 7595866243, Int.ofNat 6095239836, Int.ofNat 2775735978, Int.negSucc 198521976, Int.negSucc 1357128041, Int.negSucc 1289832269,
    Int.negSucc 879023338, Int.negSucc 463817506, Int.negSucc 207585858, Int.negSucc 81067370, Int.negSucc 27062523, Int.negSucc 8234827, Int.negSucc 2133131, Int.negSucc 509865,
    Int.negSucc 103781, Int.negSucc 19491, Int.negSucc 3278, Int.negSucc 555, Int.negSucc 117, Int.negSucc 29, Int.negSucc 9, Int.negSucc 2
],
  [
    Int.negSucc 55405718212196152, Int.ofNat 104753277978754507, Int.negSucc 87610420515257279, Int.ofNat 62635271548725671, Int.negSucc 35346737102546317, Int.ofNat 12470834931165071, Int.ofNat 715397411195216, Int.negSucc 3444530758615314,
    Int.ofNat 143061544532536, Int.ofNat 2875112244755641, Int.negSucc 2330271376158858, Int.negSucc 285076744452269, Int.ofNat 1744927350588668, Int.negSucc 1025819162670829, Int.negSucc 298583834745707, Int.ofNat 663775389108087,
    Int.negSucc 188264770053302, Int.negSucc 193811336151970, Int.ofNat 140953326239733, Int.ofNat 30224267631080, Int.negSucc 59547370415319, Int.ofNat 3432728749079, Int.ofNat 21021999125984, Int.negSucc 7705618360725,
    Int.negSucc 3542829060918, Int.ofNat 600446850076, Int.ofNat 2470288901587, Int.ofNat 2473547037350, Int.negSucc 6846541618759, Int.ofNat 1769693778159, Int.ofNat 6745840268165, Int.negSucc 5078977895634,
    Int.negSucc 3327908483463, Int.ofNat 4229376444406, Int.ofNat 666154588684, Int.negSucc 1979297690761, Int.ofNat 259983869091, Int.ofNat 595023164934, Int.negSucc 299058627637, Int.negSucc 167058368520,
    Int.ofNat 157564434127, Int.ofNat 104264352381, Int.negSucc 60313513170, Int.negSucc 82654925857, Int.ofNat 20227520831, Int.ofNat 48652879726, Int.negSucc 12039040132, Int.negSucc 21674001700,
    Int.ofNat 16367283823, Int.ofNat 11120955539, Int.negSucc 22117956312, Int.negSucc 12929440960, Int.ofNat 21937389184, Int.ofNat 18589948252, Int.negSucc 10784299170, Int.negSucc 17719527871,
    Int.negSucc 5987741346, Int.ofNat 3510958092, Int.ofNat 7570262122, Int.ofNat 5942675963, Int.ofNat 1789968547, Int.negSucc 643186026, Int.negSucc 1399883288, Int.negSucc 1258771351,
    Int.negSucc 771335061, Int.negSucc 393399454, Int.negSucc 169878313, Int.negSucc 62314131, Int.negSucc 20697828, Int.negSucc 5802565, Int.negSucc 1505840, Int.negSucc 328759,
    Int.negSucc 66259, Int.negSucc 11485, Int.negSucc 1893, Int.negSucc 342, Int.negSucc 74, Int.negSucc 23, Int.negSucc 6, Int.negSucc 2
]
]

private def c2_LL_4_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 11748381876270730, Int.negSucc 21600120671485186, Int.ofNat 16512210287556383, Int.negSucc 9887961446781965, Int.ofNat 3909526310861527, Int.negSucc 377365033220515, Int.negSucc 281577032555152, Int.negSucc 676315214978048,
    Int.ofNat 1265478753709862, Int.negSucc 482417934876612, Int.negSucc 887366591944104, Int.ofNat 1358164241034253, Int.negSucc 547949631367559, Int.negSucc 492449755145946, Int.ofNat 697025247613833, Int.negSucc 173280453447139,
    Int.negSucc 257029827870043, Int.ofNat 209624669099227, Int.ofNat 21690507335210, Int.negSucc 93928447824934, Int.ofNat 21964369796219, Int.ofNat 30826570928458, Int.negSucc 18725478945980, Int.negSucc 5708751523997,
    Int.ofNat 7970194612927, Int.negSucc 452211573817, Int.negSucc 1169818364138, Int.negSucc 3574808028997, Int.ofNat 3972795566578, Int.ofNat 5089133072965, Int.negSucc 8497672190758, Int.negSucc 688876378081,
    Int.ofNat 8010455807131, Int.negSucc 3976089012359, Int.negSucc 4400628281363, Int.ofNat 5129919537007, Int.ofNat 1483304390312, Int.negSucc 3728478681944, Int.negSucc 285630900915, Int.ofNat 1934865880890,
    Int.ofNat 54673065914, Int.negSucc 777448973964, Int.negSucc 68581224699, Int.ofNat 257864329057, Int.ofNat 76963871844, Int.negSucc 83623156149, Int.negSucc 63294449516, Int.ofNat 38509381482,
    Int.ofNat 48010782371, Int.negSucc 25389772264, Int.negSucc 37259573027, Int.ofNat 13002101030, Int.ofNat 27042993223, Int.ofNat 3342544311, Int.negSucc 12022653511, Int.negSucc 13944421676,
    Int.negSucc 5751320920, Int.ofNat 5806504102, Int.ofNat 8304268071, Int.ofNat 4543488534, Int.ofNat 1148075185, Int.negSucc 966944345, Int.negSucc 1512859410, Int.negSucc 1133916507,
    Int.negSucc 677286083, Int.negSucc 325765492, Int.negSucc 132392844, Int.negSucc 48094094, Int.negSucc 14629636, Int.negSucc 4126163, Int.negSucc 968031, Int.negSucc 210749,
    Int.negSucc 38474, Int.negSucc 6494, Int.negSucc 1063, Int.negSucc 196, Int.negSucc 56, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.negSucc 1741582082918104, Int.ofNat 3094018624857435, Int.negSucc 2110223192609414, Int.ofNat 984238536423518, Int.negSucc 191927408733804, Int.negSucc 67663850313659, Int.ofNat 6621543240258, Int.negSucc 53910195114470,
    Int.ofNat 402269452751333, Int.negSucc 749694672604443, Int.ofNat 618348361506388, Int.ofNat 14693341618455, Int.negSucc 576818206747431, Int.ofNat 539998365538606, Int.negSucc 45894734218713, Int.negSucc 310065719232675,
    Int.ofNat 231092056566555, Int.ofNat 31791623763188, Int.negSucc 131684851946424, Int.ofNat 47275112130779, Int.ofNat 36438533047234, Int.negSucc 33543422555568, Int.negSucc 2143320970294, Int.ofNat 11999880856799,
    Int.negSucc 1370195972860, Int.negSucc 5500589568876, Int.ofNat 845878444305, Int.ofNat 6556145027935, Int.negSucc 2864027675400, Int.negSucc 6170902679990, Int.ofNat 5412697077327, Int.ofNat 3637904734130,
    Int.negSucc 6626650650967, Int.negSucc 1262134714817, Int.ofNat 5998747005589, Int.ofNat 35499097958, Int.negSucc 4179116225985, Int.ofNat 312908023404, Int.ofNat 2288766860645, Int.negSucc 280439847350,
    Int.negSucc 1007659036061, Int.ofNat 162492310098, Int.ofNat 369964184588, Int.negSucc 66189369578, Int.negSucc 122661576068, Int.ofNat 10769242302, Int.ofNat 41039794213, Int.ofNat 12089469301,
    Int.negSucc 10990629104, Int.negSucc 14489235214, Int.negSucc 6641780504, Int.ofNat 5482003900, Int.ofNat 17753955200, Int.ofNat 8002359527, Int.negSucc 15873565152, Int.negSucc 16359789820,
    Int.negSucc 48598617, Int.ofNat 7459719881, Int.ofNat 7078632459, Int.ofNat 4060878297, Int.ofNat 319638893, Int.negSucc 1348432737, Int.negSucc 1428937746, Int.negSucc 1049537561,
    Int.negSucc 569107100, Int.negSucc 259396397, Int.negSucc 103319686, Int.negSucc 34235149, Int.negSucc 10503998, Int.negSucc 2651301, Int.negSucc 625293, Int.negSucc 121444,
    Int.negSucc 21647, Int.negSucc 3425, Int.negSucc 553, Int.negSucc 134, Int.negSucc 35, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 26005613155004, Int.ofNat 3774225718012, Int.negSucc 134813645722577, Int.ofNat 259426385299574, Int.negSucc 314107572412847, Int.ofNat 302599945114802, Int.negSucc 278915653396463, Int.ofNat 265564102260330,
    Int.negSucc 195686828671177, Int.negSucc 13528776096360, Int.ofNat 300785359858165, Int.negSucc 434491646847434, Int.ofNat 248485966623516, Int.ofNat 113367000509063, Int.negSucc 306636281513229, Int.ofNat 178889728352070,
    Int.ofNat 67176408767664, Int.negSucc 154165309942685, Int.ofNat 56851243118825, Int.ofNat 48511700664892, Int.negSucc 53191950819003, Int.ofNat 5668383973651, Int.ofNat 16792096815563, Int.negSucc 7398974509460,
    Int.negSucc 4042453825526, Int.ofNat 1760390639254, Int.ofNat 7000064243716, Int.negSucc 7273669026766, Int.negSucc 3549994884394, Int.ofNat 11716765020392, Int.negSucc 4168249276972, Int.negSucc 8408544141424,
    Int.ofNat 7012044862284, Int.ofNat 2760600828398, Int.negSucc 5028881378548, Int.ofNat 402478517052, Int.ofNat 2370109690216, Int.negSucc 1016961751469, Int.negSucc 918985158437, Int.ofNat 657706163868,
    Int.ofNat 402097936384, Int.negSucc 275959770400, Int.negSucc 227110605525, Int.ofNat 85954883390, Int.ofNat 134919849102, Int.negSucc 27011744400, Int.negSucc 76030845808, Int.ofNat 20342311727,
    Int.ofNat 45433195559, Int.negSucc 24285215310, Int.negSucc 34028540765, Int.ofNat 22113435316, Int.ofNat 29312447409, Int.negSucc 8546849367, Int.negSucc 19856038975, Int.negSucc 8414716337,
    Int.ofNat 1256233875, Int.ofNat 7807286072, Int.ofNat 7414442872, Int.ofNat 2543849294, Int.negSucc 381996690, Int.negSucc 1431999248, Int.negSucc 1437425424, Int.negSucc 898538368,
    Int.negSucc 467876448, Int.negSucc 205036671, Int.negSucc 74436721, Int.negSucc 24872621, Int.negSucc 6764226, Int.negSucc 1730460, Int.negSucc 359026, Int.negSucc 68643,
    Int.negSucc 11027, Int.negSucc 1665, Int.negSucc 326, Int.negSucc 79, Int.negSucc 30, Int.negSucc 8, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 46103093865866, Int.negSucc 92493269336207, Int.ofNat 87255549223045, Int.negSucc 67766650693140, Int.ofNat 29171336714189, Int.ofNat 21457109930281, Int.negSucc 76643591093087, Int.ofNat 134455376498238,
    Int.negSucc 190979505944711, Int.ofNat 213664404408462, Int.negSucc 146612221966284, Int.negSucc 21410185365260, Int.ofNat 194595752136150, Int.negSucc 223706632742457, Int.ofNat 75188685813820, Int.ofNat 106712750161533,
    Int.negSucc 146759695050312, Int.ofNat 42604621420653, Int.ofNat 60854357571374, Int.negSucc 63630642933795, Int.ofNat 6238875056699, Int.ofNat 25537966340965, Int.negSucc 15823940212803, Int.negSucc 2983220602160,
    Int.ofNat 6226636257874, Int.ofNat 2097409577661, Int.negSucc 6506288013758, Int.ofNat 632427457206, Int.ofNat 10272530045901, Int.negSucc 8637129021049, Int.negSucc 6431391018079, Int.ofNat 11996153948865,
    Int.negSucc 1446579604760, Int.negSucc 8810074133482, Int.ofNat 5919877075976, Int.ofNat 4126797792237, Int.negSucc 5691777700744, Int.negSucc 1290681143240, Int.ofNat 3509624393413, Int.ofNat 287944599269,
    Int.negSucc 1621402362329, Int.negSucc 92972278000, Int.ofNat 605100030825, Int.ofNat 82384412539, Int.negSucc 201413647371, Int.negSucc 76705308974, Int.ofNat 73794683948, Int.ofNat 61646539331,
    Int.negSucc 34937673250, Int.negSucc 44985453650, Int.ofNat 14149470988, Int.ofNat 27621856803, Int.ofNat 5057198725, Int.negSucc 7886389567, Int.negSucc 15212103058, Int.negSucc 9992537910,
    Int.ofNat 5253314462, Int.ofNat 9512300511, Int.ofNat 5306616898, Int.ofNat 1716852305, Int.negSucc 851790877, Int.negSucc 1670760985, Int.negSucc 1263757546, Int.negSucc 774142353,
    Int.negSucc 375098129, Int.negSucc 150464397, Int.negSucc 54825855, Int.negSucc 16100974, Int.negSucc 4471722, Int.negSucc 992538, Int.negSucc 204980, Int.negSucc 34392,
    Int.negSucc 5193, Int.negSucc 846, Int.negSucc 170, Int.negSucc 65, Int.negSucc 18, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 41994798334817, Int.negSucc 84749474816110, Int.ofNat 88017155318909, Int.negSucc 91795428887665, Int.ofNat 94400114470985, Int.negSucc 90128201702544, Int.ofNat 76075481409070, Int.negSucc 47348366024181,
    Int.ofNat 2512333292459, Int.ofNat 59486911842664, Int.negSucc 120040116493434, Int.ofNat 141163679868978, Int.negSucc 83955654133685, Int.negSucc 32560273884586, Int.ofNat 123871300697874, Int.negSucc 110165533209303,
    Int.ofNat 11022021270252, Int.ofNat 68948353364759, Int.negSucc 62309972330092, Int.ofNat 3467774295962, Int.ofNat 29759497258737, Int.negSucc 17771457094427, Int.negSucc 5553139990811, Int.ofNat 11359090797980,
    Int.negSucc 917543926069, Int.negSucc 8515035637504, Int.ofNat 7318436212108, Int.ofNat 4436172840825, Int.negSucc 11777757990105, Int.ofNat 2300620811334, Int.ofNat 10027018940014, Int.negSucc 7419656948620,
    Int.negSucc 5238310470170, Int.ofNat 8570158050717, Int.ofNat 1480852057579, Int.negSucc 6730255816237, Int.ofNat 202769407352, Int.ofNat 4049152535609, Int.negSucc 559793496179, Int.negSucc 1966117321287,
    Int.ofNat 428574801953, Int.ofNat 804712199419, Int.negSucc 232254001160, Int.negSucc 294613220476, Int.ofNat 97712213524, Int.ofNat 103085136053, Int.negSucc 31132345971, Int.negSucc 31550044275,
    Int.ofNat 9144660137, Int.negSucc 1321785298, Int.negSucc 10001326865, Int.ofNat 17521648172, Int.ofNat 18328631440, Int.negSucc 16077917333, Int.negSucc 21255958576, Int.negSucc 814386631,
    Int.ofNat 7844870963, Int.ofNat 7610066875, Int.ofNat 4955641376, Int.ofNat 553847691, Int.negSucc 1466261770, Int.negSucc 1538877916, Int.negSucc 1167102276, Int.negSucc 630195148,
    Int.negSucc 282774670, Int.negSucc 112523736, Int.negSucc 35808472, Int.negSucc 10805078, Int.negSucc 2567305, Int.negSucc 574393, Int.negSucc 101999, Int.negSucc 16093,
    Int.negSucc 2350, Int.negSucc 378, Int.negSucc 134, Int.negSucc 39, Int.negSucc 16, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 3559958655645, Int.negSucc 8502330323703, Int.ofNat 12981798217841, Int.negSucc 20369397494499, Int.ofNat 30923515357640, Int.negSucc 43711942218618, Int.ofNat 57089498679518, Int.negSucc 67328237756972,
    Int.ofNat 69484249290128, Int.negSucc 56572431740793, Int.ofNat 22600205647872, Int.ofNat 30163328227284, Int.negSucc 80424217241178, Int.ofNat 92608246086639, Int.negSucc 46901864507799, Int.negSucc 28559036512721,
    Int.ofNat 72360023742066, Int.negSucc 51268978264256, Int.negSucc 2613700247751, Int.ofNat 31433292703622, Int.negSucc 18762017633665, Int.negSucc 5245814357221, Int.ofNat 10992212082857, Int.negSucc 251812264740,
    Int.negSucc 10477661637765, Int.ofNat 10123353694915, Int.ofNat 2621713090031, Int.negSucc 14744131194555, Int.ofNat 10939628536327, Int.ofNat 6200730235626, Int.negSucc 15050883885085, Int.ofNat 3560643782701,
    Int.ofNat 9593588524688, Int.negSucc 6325733375922, Int.negSucc 3191179787890, Int.ofNat 4520974364506, Int.ofNat 54811319625, Int.negSucc 2313243627058, Int.ofNat 573974740901, Int.ofNat 1075800203846,
    Int.negSucc 364606324298, Int.negSucc 534628681688, Int.ofNat 135733583885, Int.ofNat 286488430381, Int.negSucc 39477591341, Int.negSucc 156846317998, Int.ofNat 21569977212, Int.ofNat 89892825094,
    Int.negSucc 25411271893, Int.negSucc 58122294493, Int.ofNat 24175130908, Int.ofNat 40669883626, Int.negSucc 9819356656, Int.negSucc 22923695610, Int.negSucc 8578415410, Int.ofNat 216131213,
    Int.ofNat 8093259788, Int.ofNat 8661899050, Int.ofNat 2791303384, Int.negSucc 457744499, Int.negSucc 1516263748, Int.negSucc 1582456917, Int.negSucc 965992412, Int.negSucc 493807013,
    Int.negSucc 214929549, Int.negSucc 74497468, Int.negSucc 24444507, Int.negSucc 6221668, Int.negSucc 1509875, Int.negSucc 285232, Int.negSucc 48137, Int.negSucc 6817,
    Int.negSucc 900, Int.negSucc 258, Int.negSucc 78, Int.negSucc 35, Int.negSucc 8, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 18443719256668, Int.ofNat 36744580451728, Int.negSucc 35183396234402, Int.ofNat 32805318235372, Int.negSucc 27816731025795, Int.ofNat 20537571427336, Int.negSucc 8781212356018, Int.negSucc 6281223309283,
    Int.ofNat 25360829535871, Int.negSucc 43603530459368, Int.ofNat 56751987072176, Int.negSucc 54130971789377, Int.ofNat 30483737875985, Int.ofNat 11602070512008, Int.negSucc 49765302148762, Int.ofNat 57081268956436,
    Int.negSucc 26626127123786, Int.negSucc 16162153196364, Int.ofNat 33120249877156, Int.negSucc 18224743462630, Int.negSucc 5763897638696, Int.ofNat 12233892461953, Int.negSucc 2217089741457, Int.negSucc 8079313044813,
    Int.ofNat 9563639337829, Int.ofNat 1245814910719, Int.negSucc 13386938217838, Int.ofNat 13152229639863, Int.ofNat 2562695766026, Int.negSucc 17968290569438, Int.ofNat 10554272493571, Int.ofNat 9149309160173,
    Int.negSucc 13581410240316, Int.ofNat 1431247146202, Int.ofNat 9060135592541, Int.negSucc 5777911416763, Int.negSucc 4031153977721, Int.ofNat 4988820427562, Int.ofNat 1330299235248, Int.negSucc 2801916150733,
    Int.negSucc 397813100786, Int.ofNat 1208605937764, Int.ofNat 169907528814, Int.negSucc 442561140085, Int.negSucc 114157835466, Int.ofNat 158670586804, Int.ofNat 83487854716, Int.negSucc 65505359064,
    Int.negSucc 56256651851, Int.ofNat 26654384292, Int.ofNat 30602076307, Int.ofNat 363630787, Int.negSucc 5976553326, Int.negSucc 14716205685, Int.negSucc 13091807827, Int.ofNat 5698628164,
    Int.ofNat 11181202583, Int.ofNat 5451022668, Int.ofNat 1700259672, Int.negSucc 945837481, Int.negSucc 1876879895, Int.negSucc 1335542642, Int.negSucc 800104983, Int.negSucc 381552592,
    Int.negSucc 145121893, Int.negSucc 51828684, Int.negSucc 14148575, Int.negSucc 3727010, Int.negSucc 749966, Int.negSucc 136785, Int.negSucc 19802, Int.negSucc 2364,
    Int.negSucc 491, Int.negSucc 140, Int.negSucc 73, Int.negSucc 19, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 12649488140688, Int.ofNat 26434204954951, Int.negSucc 27789837424896, Int.ofNat 31119069580450, Int.negSucc 34111906912374, Int.ofNat 37849603819982, Int.negSucc 39580172506950, Int.ofNat 39199187488942,
    Int.negSucc 33776364969333, Int.ofNat 22553093949005, Int.negSucc 4933493040600, Int.negSucc 16783673686489, Int.ofNat 35199584925730, Int.negSucc 41960318763924, Int.ofNat 28354446355595, Int.negSucc 1309919307008,
    Int.negSucc 23666674397963, Int.ofNat 26470480721885, Int.negSucc 8788042275364, Int.negSucc 10942702200041, Int.ofNat 15109701516196, Int.negSucc 3029203153271, Int.negSucc 9040369294042, Int.ofNat 12297865248102,
    Int.negSucc 3376292311232, Int.negSucc 10272528422284, Int.ofNat 14730850634629, Int.negSucc 3712043898970, Int.negSucc 14003494370172, Int.ofNat 14883297351062, Int.ofNat 3451964718777, Int.negSucc 15015782154606,
    Int.ofNat 6210345498154, Int.ofNat 8845304434780, Int.negSucc 9266830738725, Int.negSucc 3179365405418, Int.ofNat 7370692276592, Int.ofNat 360512597849, Int.negSucc 4247856534808, Int.ofNat 411132237578,
    Int.ofNat 1962617336558, Int.negSucc 375976745777, Int.negSucc 779630340116, Int.ofNat 201000841082, Int.ofNat 285156883806, Int.negSucc 84280607743, Int.negSucc 97860308109, Int.ofNat 35470509390,
    Int.ofNat 22476950625, Int.negSucc 25088692580, Int.ofNat 10994852372, Int.ofNat 28000484680, Int.negSucc 16643168497, Int.negSucc 26904879495, Int.ofNat 522947081, Int.ofNat 9916075388,
    Int.ofNat 7671578709, Int.ofNat 5134964045, Int.ofNat 365294494, Int.negSucc 1812729711, Int.negSucc 1629936741, Int.negSucc 1199378261, Int.negSucc 627912782, Int.negSucc 264896104,
    Int.negSucc 103053564, Int.negSucc 30237333, Int.negSucc 8652062, Int.negSucc 1854054, Int.negSucc 366863, Int.negSucc 55759, Int.negSucc 6620, Int.negSucc 984,
    Int.negSucc 227, Int.negSucc 138, Int.negSucc 40, Int.negSucc 17, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_4_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 11296160082146, Int.negSucc 22187734413813, Int.ofNat 20444361642580, Int.negSucc 17693048279148, Int.ofNat 13196225939229, Int.negSucc 7322471052168, Int.negSucc 578988071882, Int.ofNat 9516245820876,
    Int.negSucc 19287893093451, Int.ofNat 27431303245497, Int.negSucc 32230183357555, Int.ofNat 30230633585481, Int.negSucc 20460530418370, Int.ofNat 3900391808498, Int.ofNat 12883583723484, Int.negSucc 21006796420002,
    Int.ofNat 14939179484033, Int.ofNat 907863579973, Int.negSucc 12996007301778, Int.ofNat 11360659502324, Int.ofNat 1842149788378, Int.negSucc 14035991770745, Int.ofNat 15146051907755, Int.negSucc 3962331503201,
    Int.negSucc 11948636698000, Int.ofNat 19746069109185, Int.negSucc 9823524305837, Int.negSucc 11016226783650, Int.ofNat 20104292444150, Int.negSucc 6417956670625, Int.negSucc 12885519904098, Int.ofNat 13511277074687,
    Int.ofNat 2632669531590, Int.negSucc 10587662397683, Int.ofNat 2195068720228, Int.ofNat 5476241821506, Int.negSucc 2706522689986, Int.negSucc 2178304824406, Int.ofNat 1878693753309, Int.ofNat 754059863126,
    Int.negSucc 1091778055196, Int.negSucc 264480413235, Int.ofNat 589389392098, Int.ofNat 98496698614, Int.negSucc 307448867594, Int.negSucc 25936303718, Int.ofNat 163055791081, Int.negSucc 12073265239,
    Int.negSucc 94104587637, Int.ofNat 25222066731, Int.ofNat 58223043456, Int.negSucc 15034886407, Int.negSucc 30583612758, Int.negSucc 5780938225, Int.ofNat 2110800571, Int.ofNat 8385963583,
    Int.ofNat 9460983882, Int.ofNat 2408648509, Int.negSucc 1064743735, Int.negSucc 1675690922, Int.negSucc 1654263129, Int.negSucc 953689362, Int.negSucc 453323922, Int.negSucc 192189434,
    Int.negSucc 60810181, Int.negSucc 18918424, Int.negSucc 4314749, Int.negSucc 927227, Int.negSucc 149540, Int.negSucc 18732, Int.negSucc 2212, Int.negSucc 324,
    Int.negSucc 234, Int.negSucc 79, Int.negSucc 37, Int.negSucc 7, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11591687566756, Int.negSucc 23131388379805, Int.ofNat 24299492261911, Int.negSucc 25145537674454, Int.ofNat 26709182108651, Int.negSucc 27226792372206, Int.ofNat 27327396966123, Int.negSucc 25175261600024,
    Int.ofNat 21080154877103, Int.negSucc 13927747997024, Int.ofNat 4506114441002, Int.ofNat 5870088096733, Int.negSucc 14867999790592, Int.ofNat 18280575709077, Int.negSucc 14892362206677, Int.ofNat 3906495231795,
    Int.ofNat 7207725283908, Int.negSucc 12425992698459, Int.ofNat 6118763446702, Int.ofNat 6666857501753, Int.negSucc 15537311050769, Int.ofNat 13778585610814, Int.ofNat 370898671236, Int.negSucc 15852052011860,
    Int.ofNat 22142706831311, Int.negSucc 10713384436229, Int.negSucc 12860514731525, Int.ofNat 24754183955804, Int.negSucc 12828867465212, Int.negSucc 11864457539106, Int.ofNat 21573460266716, Int.negSucc 4905520616266,
    Int.negSucc 12426533706338, Int.ofNat 10214580721230, Int.ofNat 1629261692275, Int.negSucc 7476783755642, Int.ofNat 2893662375637, Int.ofNat 3717430747969, Int.negSucc 2837757651227, Int.negSucc 1545648136346,
    Int.ofNat 1587084677397, Int.ofNat 650761734380, Int.negSucc 680828043706, Int.negSucc 316699731709, Int.ofNat 265106622013, Int.ofNat 174464910441, Int.negSucc 112621711018, Int.negSucc 98420941366,
    Int.ofNat 51993237576, Int.ofNat 48906576323, Int.negSucc 13395353351, Int.negSucc 12055956252, Int.negSucc 10816288052, Int.negSucc 13292696464, Int.ofNat 6880219289, Int.ofNat 13429185035,
    Int.ofNat 4845059439, Int.ofNat 740821657, Int.negSucc 1265525347, Int.negSucc 2076657151, Int.negSucc 1326823992, Int.negSucc 727657653, Int.negSucc 336046978, Int.negSucc 115215669,
    Int.negSucc 39017334, Int.negSucc 9467304, Int.negSucc 2209948, Int.negSucc 379142, Int.negSucc 51482, Int.negSucc 5573, Int.negSucc 420, Int.negSucc 346,
    Int.negSucc 139, Int.negSucc 76, Int.negSucc 16, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3820697479676, Int.ofNat 6993858259912, Int.negSucc 6140018326022, Int.ofNat 3886497255144, Int.negSucc 1522199562053, Int.negSucc 2397342052240, Int.ofNat 5951823814510, Int.negSucc 10785463634531,
    Int.ofNat 13915796365646, Int.negSucc 17043157854361, Int.ofNat 16243042786573, Int.negSucc 13607214781398, Int.ofNat 6030147385480, Int.ofNat 2604205215838, Int.negSucc 11483280690304, Int.ofNat 15235520857720,
    Int.negSucc 10973189334536, Int.ofNat 344201480258, Int.ofNat 13032098721689, Int.negSucc 17921548823715, Int.ofNat 12528259933094, Int.ofNat 3423038585064, Int.negSucc 18751688422799, Int.ofNat 21704506375438,
    Int.negSucc 9180195380074, Int.negSucc 14261321901430, Int.ofNat 26022609239458, Int.negSucc 13957913372727, Int.negSucc 11296208256098, Int.ofNat 25008930530593, Int.negSucc 9696857580835, Int.negSucc 13601613053285,
    Int.ofNat 16233518327032, Int.negSucc 1187670147689, Int.negSucc 11362955456576, Int.ofNat 7491883466944, Int.ofNat 4964812884243, Int.negSucc 6712437636760, Int.negSucc 1357606792875, Int.ofNat 3908918415221,
    Int.ofNat 125760361029, Int.negSucc 1786313514390, Int.ofNat 90455558881, Int.ofNat 708453581540, Int.negSucc 62209477567, Int.negSucc 262444699888, Int.ofNat 30508883947, Int.ofNat 87037333452,
    Int.negSucc 25947789270, Int.negSucc 11968464396, Int.ofNat 32394533797, Int.negSucc 13713688516, Int.negSucc 32935770844, Int.ofNat 3476325864, Int.ofNat 14653670227, Int.ofNat 6984491393,
    Int.ofNat 3941508607, Int.negSucc 231716815, Int.negSucc 2316583480, Int.negSucc 1668589089, Int.negSucc 1096042164, Int.negSucc 550298427, Int.negSucc 205867309, Int.negSucc 75987541,
    Int.negSucc 19616869, Int.negSucc 4974807, Int.negSucc 907019, Int.negSucc 134678, Int.negSucc 14801, Int.negSucc 569, Int.negSucc 422, Int.negSucc 218,
    Int.negSucc 144, Int.negSucc 35, Int.negSucc 14, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7811131168550, Int.ofNat 15010999127953, Int.negSucc 15235292869640, Int.ofNat 14112804440882, Int.negSucc 13475835901429, Int.ofNat 11175236177178, Int.negSucc 8743838951848, Int.ofNat 4425511961695,
    Int.ofNat 499288235077, Int.negSucc 6668988797318, Int.ofNat 12824741218893, Int.negSucc 17630874208004, Int.ofNat 19937992624027, Int.negSucc 16842257393051, Int.ofNat 9193615841113, Int.ofNat 3942482379393,
    Int.negSucc 16507739242371, Int.ofNat 24726357249794, Int.negSucc 21850834432441, Int.ofNat 7878042920878, Int.ofNat 11125845537241, Int.negSucc 25716710091707, Int.ofNat 24380653883422, Int.negSucc 7564380847223,
    Int.negSucc 15948623722461, Int.ofNat 27709942863157, Int.negSucc 15652276288982, Int.negSucc 9594816047286, Int.ofNat 24759397146172, Int.negSucc 13331402195553, Int.negSucc 10797541743763, Int.ofNat 18469314484581,
    Int.negSucc 4213042172061, Int.negSucc 11541947970905, Int.ofNat 9591850579379, Int.ofNat 3970299216144, Int.negSucc 7968104357297, Int.negSucc 79771897161, Int.ofNat 4621246057587, Int.negSucc 950580302737,
    Int.negSucc 2156889368880, Int.ofNat 821786665671, Int.ofNat 869049513414, Int.negSucc 494552521774, Int.negSucc 308003272262, Int.ofNat 265149212569, Int.ofNat 82680727784, Int.negSucc 145905399859,
    Int.ofNat 1809436764, Int.ofNat 86217853176, Int.negSucc 17771280353, Int.negSucc 46750108223, Int.negSucc 109348750, Int.ofNat 9707229730, Int.ofNat 7967824174, Int.ofNat 8683889951,
    Int.ofNat 1447421451, Int.negSucc 2156050232, Int.negSucc 1848427720, Int.negSucc 1550141220, Int.negSucc 842214359, Int.negSucc 347222859, Int.negSucc 139874534, Int.negSucc 38441797,
    Int.negSucc 10596514, Int.negSucc 2048717, Int.negSucc 332839, Int.negSucc 38958, Int.negSucc 1124, Int.negSucc 349, Int.negSucc 283, Int.negSucc 252,
    Int.negSucc 70, Int.negSucc 31, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8403920637904, Int.ofNat 17221031674267, Int.negSucc 18021971373055, Int.ofNat 19531576542851, Int.negSucc 21174155069060, Int.ofNat 23069929198852, Int.negSucc 24426159865985, Int.ofNat 25029030662649,
    Int.negSucc 23889384085845, Int.ofNat 20508510064824, Int.negSucc 14179005458829, Int.ofNat 4789079733924, Int.ofNat 6838052533329, Int.negSucc 19094365667895, Int.ofNat 28556141595868, Int.negSucc 31926176852768,
    Int.ofNat 25846369687659, Int.negSucc 10306646345425, Int.negSucc 10575889999665, Int.ofNat 28801532569593, Int.negSucc 34486816611562, Int.ofNat 23353378325479, Int.ofNat 1115916074329, Int.negSucc 25275879871660,
    Int.ofNat 32600108380737, Int.negSucc 17149935455788, Int.negSucc 11068245982887, Int.ofNat 27745028067231, Int.negSucc 17829234102071, Int.negSucc 6476211779741, Int.ofNat 20179360344537, Int.negSucc 10117564744315,
    Int.negSucc 8541434960799, Int.ofNat 11375681345965, Int.negSucc 168727825937, Int.negSucc 6340471782169, Int.ofNat 2812412429256, Int.ofNat 2339935810769, Int.negSucc 2470524555810, Int.negSucc 601626677194,
    Int.ofNat 1550871329185, Int.ofNat 87629082381, Int.negSucc 852001042290, Int.ofNat 31094652762, Int.ofNat 442700224114, Int.negSucc 58526534478, Int.negSucc 225064822562, Int.ofNat 56313005157,
    Int.ofNat 108075722766, Int.negSucc 30702231099, Int.negSucc 38564209645, Int.negSucc 1347448921, Int.negSucc 4978175102, Int.ofNat 7191434929, Int.ofNat 14659595422, Int.ofNat 3541144354,
    Int.negSucc 1302345017, Int.negSucc 1698635784, Int.negSucc 2060514806, Int.negSucc 1200401511, Int.negSucc 553335452, Int.negSucc 243521966, Int.negSucc 71335850, Int.negSucc 21395611,
    Int.negSucc 4376368, Int.negSucc 776022, Int.negSucc 98121, Int.negSucc 3317, Int.ofNat 43, Int.negSucc 242, Int.negSucc 396, Int.negSucc 131,
    Int.negSucc 64, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10102311939145, Int.negSucc 20364740952566, Int.ofNat 18473029839940, Int.negSucc 16754756850371, Int.ofNat 12734982647502, Int.negSucc 8547278758257, Int.ofNat 1854330203242, Int.ofNat 5166418305103,
    Int.negSucc 14139545947342, Int.ofNat 22675205257127, Int.negSucc 30840460563097, Int.ofNat 36194578395407, Int.negSucc 36879569145820, Int.ofNat 31815604756673, Int.negSucc 18825755750614, Int.ofNat 1316272255972,
    Int.ofNat 19631897444392, Int.negSucc 34926677623007, Int.ofNat 40428321843566, Int.negSucc 30214680184707, Int.ofNat 6567919511570, Int.ofNat 19929343734143, Int.negSucc 38136401857363, Int.ofNat 33523847101303,
    Int.negSucc 9696227294515, Int.negSucc 19748533313471, Int.ofNat 34208971644748, Int.negSucc 19644614751774, Int.negSucc 7620691129896, Int.ofNat 24283699694550, Int.negSucc 16633113078775, Int.negSucc 6360091082147,
    Int.ofNat 15656014640002, Int.negSucc 5870883754001, Int.negSucc 4850906870454, Int.ofNat 7228204152315, Int.negSucc 1748204700940, Int.negSucc 4426255122529, Int.ofNat 2893470907471, Int.ofNat 2031476573696,
    Int.negSucc 1930251381878, Int.negSucc 832860512397, Int.ofNat 957593797146, Int.ofNat 344270693007, Int.negSucc 423066822513, Int.negSucc 143377894004, Int.ofNat 178318058779, Int.ofNat 45636423074,
    Int.negSucc 59052351782, Int.ofNat 7774952838, Int.ofNat 1069896822, Int.negSucc 31014284615, Int.ofNat 4923794323, Int.ofNat 20699702578, Int.ofNat 5508838591, Int.ofNat 628568924,
    Int.negSucc 1055011866, Int.negSucc 2578236566, Int.negSucc 1583764873, Int.negSucc 834095770, Int.negSucc 401164668, Int.negSucc 125494010, Int.negSucc 41019348, Int.negSucc 8858274,
    Int.negSucc 1709075, Int.negSucc 233276, Int.negSucc 10492, Int.ofNat 894, Int.ofNat 105, Int.negSucc 544, Int.negSucc 228, Int.negSucc 126,
    Int.negSucc 21, Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15928435618948, Int.negSucc 32132562021357, Int.ofNat 33611823176175, Int.negSucc 35350987354326, Int.ofNat 38054992500860, Int.negSucc 40052296434665, Int.ofNat 42360112882820, Int.negSucc 42186638317009,
    Int.ofNat 41150644149001, Int.negSucc 35374263494423, Int.ofNat 27601853844573, Int.negSucc 13919344841616, Int.negSucc 1029571947753, Int.ofNat 19017218839668, Int.negSucc 33527263741875, Int.ofNat 42737750225891,
    Int.negSucc 41765840291051, Int.ofNat 28198842669577, Int.negSucc 6339448839311, Int.negSucc 20548222665931, Int.ofNat 37932137062830, Int.negSucc 40381049716986, Int.ofNat 22489568619299, Int.ofNat 7691476056265,
    Int.negSucc 31101076097820, Int.ofNat 35832956735241, Int.negSucc 14187894994602, Int.negSucc 15443564430402, Int.ofNat 28617852656908, Int.negSucc 18027196718395, Int.negSucc 7906076765264, Int.ofNat 20944497542390,
    Int.negSucc 9816933514053, Int.negSucc 6087642042831, Int.ofNat 11763338527715, Int.negSucc 4639180947607, Int.negSucc 6609230928099, Int.ofNat 6594823621422, Int.ofNat 2265402270929, Int.negSucc 4510195855824,
    Int.negSucc 358771834672, Int.ofNat 2272954341934, Int.negSucc 136080884059, Int.negSucc 958028199154, Int.ofNat 170281281960, Int.ofNat 350264798285, Int.negSucc 130026130022, Int.negSucc 95363234648,
    Int.ofNat 96328022021, Int.ofNat 3748613791, Int.negSucc 64827346918, Int.ofNat 2964567816, Int.ofNat 24257325664, Int.ofNat 6534266463, Int.ofNat 4142805910, Int.ofNat 180321642,
    Int.negSucc 3044165780, Int.negSucc 1913873564, Int.negSucc 1191099217, Int.negSucc 625398678, Int.negSucc 209488467, Int.negSucc 74786081, Int.negSucc 17021945, Int.negSucc 3563035,
    Int.negSucc 521951, Int.negSucc 30385, Int.ofNat 2079, Int.ofNat 1132, Int.negSucc 599, Int.negSucc 364, Int.negSucc 230, Int.negSucc 44,
    Int.negSucc 19, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17306870316609, Int.ofNat 34907729755849, Int.negSucc 32506579939575, Int.ofNat 30485449605792, Int.negSucc 25476963650252, Int.ofNat 20335039555558, Int.negSucc 11962122641990, Int.ofNat 3050364004083,
    Int.ofNat 8499132587413, Int.negSucc 20068477703447, Int.ofNat 31743172744386, Int.negSucc 41157837017996, Int.ofNat 45856573021536, Int.negSucc 44905339024121, Int.ofNat 34783018369505, Int.negSucc 18586427060302,
    Int.negSucc 4350188255467, Int.ofNat 25421834431448, Int.negSucc 40431624712808, Int.ofNat 41468122296633, Int.negSucc 26390282605567, Int.ofNat 1261837487104, Int.ofNat 25530599836364, Int.negSucc 37051556586230,
    Int.ofNat 28203259243816, Int.negSucc 2585258124534, Int.negSucc 23696857666901, Int.ofNat 29312408097962, Int.negSucc 12999913475684, Int.negSucc 11909785251484, Int.ofNat 23122203375587, Int.negSucc 10168636694227,
    Int.negSucc 8827815617798, Int.ofNat 14465004210613, Int.negSucc 4674833361494, Int.negSucc 8263772178928, Int.ofNat 8282585377090, Int.ofNat 2266979937236, Int.negSucc 6143485295593, Int.ofNat 390978537570,
    Int.ofNat 3231297224976, Int.negSucc 877622735811, Int.negSucc 1358345052095, Int.ofNat 655224470415, Int.ofNat 460782176102, Int.negSucc 384852628885, Int.negSucc 101982984688, Int.ofNat 205197922830,
    Int.negSucc 5380773224, Int.negSucc 94275758913, Int.ofNat 5124952618, Int.ofNat 20939070805, Int.ofNat 5662376238, Int.ofNat 9900854574, Int.ofNat 1970738627, Int.negSucc 3403043550,
    Int.negSucc 2075880482, Int.negSucc 1614928975, Int.negSucc 922513845, Int.negSucc 332103027, Int.negSucc 129847656, Int.negSucc 31106434, Int.negSucc 7047527, Int.negSucc 1100572,
    Int.negSucc 78928, Int.ofNat 2705, Int.ofNat 3456, Int.negSucc 366, Int.negSucc 527, Int.negSucc 391, Int.negSucc 86, Int.negSucc 40,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 15254792845308, Int.ofNat 30917715676882, Int.negSucc 32832216773276, Int.ofNat 35342016747579, Int.negSucc 39020832435712, Int.ofNat 42530065919756, Int.negSucc 46324356311146, Int.ofNat 48455926564040,
    Int.negSucc 49268542484006, Int.ofNat 46357682376678, Int.negSucc 40248465176325, Int.ofNat 29007385198266, Int.negSucc 14162357235003, Int.negSucc 4014668986805, Int.ofNat 22156861641050, Int.negSucc 36771639252849,
    Int.ofNat 43880998446495, Int.negSucc 39634411416317, Int.ofNat 24510293103517, Int.negSucc 1010028379174, Int.negSucc 22197315739308, Int.ofNat 36078540019546, Int.negSucc 33537676843628, Int.ofNat 14414549493452,
    Int.ofNat 10958791133205, Int.negSucc 28143178019679, Int.ofNat 25783557598440, Int.negSucc 5746183724111, Int.negSucc 15789907980663, Int.ofNat 21501246365490, Int.negSucc 8131530306461, Int.negSucc 10015197281116,
    Int.ofNat 14802661149483, Int.negSucc 3431914207052, Int.negSucc 8569072413710, Int.ofNat 7476592109810, Int.ofNat 1770262333289, Int.negSucc 5619219512775, Int.ofNat 1247684536377, Int.ofNat 2871122477629,
    Int.negSucc 1617417566858, Int.negSucc 1106930149249, Int.ofNat 1116825034412, Int.ofNat 291403468014, Int.negSucc 607703404198, Int.negSucc 1980468896, Int.ofNat 279805450397, Int.negSucc 49487688103,
    Int.negSucc 97112602599, Int.ofNat 17282540394, Int.ofNat 4400341641, Int.ofNat 2004409666, Int.ofNat 18716788776, Int.ofNat 4098143213, Int.negSucc 3615189305, Int.negSucc 1931956619,
    Int.negSucc 2086011354, Int.negSucc 1286888828, Int.negSucc 500346762, Int.negSucc 214984136, Int.negSucc 54144541, Int.negSucc 13253439, Int.negSucc 2192864, Int.negSucc 185895,
    Int.ofNat 274, Int.ofNat 7989, Int.ofNat 490, Int.negSucc 667, Int.negSucc 617, Int.negSucc 157, Int.negSucc 79, Int.negSucc 7,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21143724765941, Int.negSucc 41574552860850, Int.ofNat 40604225425521, Int.negSucc 37986163889674, Int.ofNat 34772191580031, Int.negSucc 29361534327167, Int.ofNat 22891202338160, Int.negSucc 13780841851573,
    Int.ofNat 3567405544306, Int.ofNat 8753327076862, Int.negSucc 20930566867118, Int.ofNat 32664848431034, Int.negSucc 41190045715472, Int.ofNat 44767132136882, Int.negSucc 41716297003771, Int.ofNat 30449650140469,
    Int.negSucc 13386004283131, Int.negSucc 8019992073156, Int.ofNat 26273815354432, Int.negSucc 37023273495174, Int.ofNat 34625880840167, Int.negSucc 18845630496316, Int.negSucc 3183677862579, Int.ofNat 23554205866107,
    Int.negSucc 29290610240645, Int.ofNat 18679428071635, Int.ofNat 1563643525772, Int.negSucc 19311492548103, Int.ofNat 19354254035940, Int.negSucc 5355815618583, Int.negSucc 9579282537228, Int.ofNat 14285501621039,
    Int.negSucc 3564361262917, Int.negSucc 7787018773536, Int.ofNat 6190442779054, Int.ofNat 475329301041, Int.negSucc 3325775108199, Int.ofNat 2318126112552, Int.ofNat 766370430891, Int.negSucc 2203285790490,
    Int.ofNat 256598584950, Int.ofNat 1344718768294, Int.negSucc 417669409697, Int.negSucc 648523978805, Int.ofNat 309585432780, Int.ofNat 243055691139, Int.negSucc 161080253855, Int.negSucc 43661228076,
    Int.ofNat 46793332398, Int.negSucc 33011748063, Int.negSucc 5057404391, Int.ofNat 31478943937, Int.ofNat 6163426976, Int.negSucc 3657444911, Int.negSucc 1347381678, Int.negSucc 2580505303,
    Int.negSucc 1695987151, Int.negSucc 716862297, Int.negSucc 339858831, Int.negSucc 89896231, Int.negSucc 23741402, Int.negSucc 4140564, Int.negSucc 402337, Int.negSucc 10545,
    Int.ofNat 15980, Int.ofNat 2464, Int.negSucc 680, Int.negSucc 894, Int.negSucc 272, Int.negSucc 148, Int.negSucc 15, Int.negSucc 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10708548126593, Int.negSucc 21831184885151, Int.ofNat 23636256967437, Int.negSucc 26231781851013, Int.ofNat 29746744699686, Int.negSucc 33845935069932, Int.ofNat 37729856065863, Int.negSucc 41609847915973,
    Int.ofNat 43302706278921, Int.negSucc 43942863009221, Int.ofNat 39938525786290, Int.negSucc 33920112492863, Int.ofNat 21867092023805, Int.negSucc 8456121582001, Int.negSucc 8648141994633, Int.ofNat 23304163111081,
    Int.negSucc 34377796296514, Int.ofNat 37804003443867, Int.negSucc 30459352196901, Int.ofNat 16220017538287, Int.ofNat 5175794931033, Int.negSucc 21770001050715, Int.ofNat 30177088583201, Int.negSucc 24810569201164,
    Int.ofNat 6576327371037, Int.ofNat 10936631323370, Int.negSucc 22453269667639, Int.ofNat 17548210418009, Int.negSucc 1031098764382, Int.negSucc 10788258977322, Int.ofNat 14263123376432, Int.negSucc 4938133710550,
    Int.negSucc 7535290646635, Int.ofNat 6915248079160, Int.negSucc 1226009426071, Int.negSucc 1349138827577, Int.ofNat 3842093132224, Int.negSucc 2347851184719, Int.negSucc 2781313374340, Int.ofNat 2743581473324,
    Int.ofNat 1290094162303, Int.negSucc 1821066560151, Int.negSucc 405324685752, Int.ofNat 926925941593, Int.ofNat 25738946711, Int.negSucc 374107874548, Int.ofNat 94965783723, Int.ofNat 101142575351,
    Int.negSucc 98620887308, Int.negSucc 15737057790, Int.ofNat 48963928159, Int.ofNat 7647244919, Int.negSucc 3509867363, Int.negSucc 223912296, Int.negSucc 3080719891, Int.negSucc 2108096130,
    Int.negSucc 977316046, Int.negSucc 513657870, Int.negSucc 142555368, Int.negSucc 40576332, Int.negSucc 7428390, Int.negSucc 808979, Int.negSucc 39433, Int.ofNat 28999,
    Int.ofNat 6190, Int.negSucc 380, Int.negSucc 1170, Int.negSucc 444, Int.negSucc 266, Int.negSucc 30, Int.negSucc 13, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18262388799211, Int.ofNat 34981801296365, Int.negSucc 35460471678957, Int.ofNat 32668297233265, Int.negSucc 31622189720850, Int.ofNat 26857915077787, Int.negSucc 23355475104258, Int.ofNat 15811826921829,
    Int.negSucc 9074108537840, Int.negSucc 1132953582536, Int.ofNat 10478937310873, Int.negSucc 20844336135498, Int.ofNat 29323235064659, Int.negSucc 34243202334917, Int.ofNat 35763745229959, Int.negSucc 29224054457151,
    Int.ofNat 19651906760597, Int.negSucc 2737243881077, Int.negSucc 12286790022920, Int.ofNat 25457009272691, Int.negSucc 30145533562756, Int.ofNat 23057167685278, Int.negSucc 10063221547052, Int.negSucc 9457565809879,
    Int.ofNat 20723483893840, Int.negSucc 21548372304545, Int.ofNat 11942617271878, Int.ofNat 6248762122343, Int.negSucc 14875796862195, Int.ofNat 13465572641028, Int.negSucc 4198051686624, Int.negSucc 9193723563379,
    Int.ofNat 9665706471121, Int.negSucc 1983315239662, Int.negSucc 1883749718858, Int.ofNat 5668620728378, Int.negSucc 4730534644123, Int.negSucc 3679473850068, Int.ofNat 5677341029350, Int.ofNat 1159808155159,
    Int.negSucc 3806576526474, Int.ofNat 85288459423, Int.ofNat 1875812921273, Int.negSucc 391967798999, Int.negSucc 710348602826, Int.ofNat 334330592857, Int.ofNat 185907767852, Int.negSucc 196920826125,
    Int.negSucc 29823462049, Int.ofNat 71563869797, Int.ofNat 8022063868, Int.negSucc 3134797973, Int.ofNat 1469795697, Int.negSucc 3586817995, Int.negSucc 2464894922, Int.negSucc 1268661074,
    Int.negSucc 743219685, Int.negSucc 216185712, Int.negSucc 66257674, Int.negSucc 12690442, Int.negSucc 1523574, Int.negSucc 102015, Int.ofNat 48906, Int.ofNat 12385,
    Int.ofNat 502, Int.negSucc 1330, Int.negSucc 682, Int.negSucc 451, Int.negSucc 59, Int.negSucc 27, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6486473582180, Int.ofNat 13159777628584, Int.negSucc 14551969000615, Int.ofNat 16388505578071, Int.negSucc 18969077454803, Int.ofNat 22143495781341, Int.negSucc 25001516080697, Int.ofNat 28516519513762,
    Int.negSucc 29930979168226, Int.ofNat 31820272572052, Int.negSucc 29356878878380, Int.ofNat 27047017980426, Int.negSucc 18816812349713, Int.ofNat 10927723916128, Int.ofNat 1641724233871, Int.negSucc 12295784081905,
    Int.ofNat 22085537142297, Int.negSucc 27507240566999, Int.ofNat 24919118661093, Int.negSucc 18205260609172, Int.ofNat 2943963804757, Int.ofNat 10041768533734, Int.negSucc 20710147495528, Int.ofNat 22527127512678,
    Int.negSucc 12421575784212, Int.ofNat 200915672874, Int.ofNat 14047716182065, Int.negSucc 17587276438335, Int.ofNat 9081155298993, Int.ofNat 1049254727462, Int.negSucc 11874125126012, Int.ofNat 11436176342177,
    Int.negSucc 429849045853, Int.negSucc 5178580986854, Int.ofNat 6928916216757, Int.negSucc 4692055194508, Int.negSucc 5016728237678, Int.ofNat 7868967954344, Int.ofNat 1313806287822, Int.negSucc 5928860762080,
    Int.ofNat 620366919948, Int.ofNat 3063173459283, Int.negSucc 948746844000, Int.negSucc 1163972447428, Int.ofNat 664141759005, Int.ofNat 302388667418, Int.negSucc 326843677914, Int.negSucc 46761324908,
    Int.ofNat 99004681296, Int.ofNat 6886055848, Int.negSucc 2464941106, Int.ofNat 3682223960, Int.negSucc 4124330487, Int.negSucc 2699954227, Int.negSucc 1569214377, Int.negSucc 1030983352,
    Int.negSucc 313912518, Int.negSucc 103497003, Int.negSucc 20682035, Int.negSucc 2703852, Int.negSucc 221117, Int.ofNat 77798, Int.ofNat 21769, Int.ofNat 2306,
    Int.negSucc 1196, Int.negSucc 978, Int.negSucc 720, Int.negSucc 109, Int.negSucc 54, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11862044194713, Int.negSucc 22246567897067, Int.ofNat 23129652281909, Int.negSucc 20929132272266, Int.ofNat 20939043492327, Int.negSucc 17557902212272, Int.ofNat 16081710508463, Int.negSucc 11003636362245,
    Int.ofNat 7424117660343, Int.negSucc 668836988189, Int.negSucc 4905400693539, Int.ofNat 11887495681158, Int.negSucc 17657471491760, Int.ofNat 21445505952553, Int.negSucc 23713175861634, Int.ofNat 20283797379396,
    Int.negSucc 15703447325835, Int.ofNat 4863813397782, Int.ofNat 4711287211740, Int.negSucc 14869186792422, Int.ofNat 20263570779292, Int.negSucc 17916673783771, Int.ofNat 11572075594659, Int.ofNat 2049308707104,
    Int.negSucc 11826832071385, Int.ofNat 16419916850174, Int.negSucc 13522235408615, Int.ofNat 806884784902, Int.ofNat 8402063744777, Int.negSucc 12589252779472, Int.ofNat 9069197775640, Int.ofNat 3296675813866,
    Int.negSucc 8989489447404, Int.ofNat 6461810925058, Int.negSucc 1857284854916, Int.negSucc 6382163826780, Int.ofNat 8209471193567, Int.ofNat 1998235398479, Int.negSucc 7522622694128, Int.ofNat 906341326221,
    Int.ofNat 4267440629265, Int.negSucc 1502755658612, Int.negSucc 1691029476067, Int.ofNat 1041893066576, Int.ofNat 445555552437, Int.negSucc 479804717174, Int.negSucc 65784900108, Int.ofNat 130164509754,
    Int.ofNat 4080818290, Int.negSucc 1419001957, Int.ofNat 6285003453, Int.negSucc 4741826521, Int.negSucc 2752457979, Int.negSucc 1851156914, Int.negSucc 1373266034, Int.negSucc 436989728,
    Int.negSucc 154816834, Int.negSucc 32202082, Int.negSucc 4541598, Int.negSucc 427103, Int.ofNat 117946, Int.ofNat 34996, Int.ofNat 5388, Int.negSucc 533,
    Int.negSucc 1296, Int.negSucc 1081, Int.negSucc 192, Int.negSucc 102, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3757719247583, Int.negSucc 7466189532668, Int.ofNat 8391923025778, Int.negSucc 9294708216634, Int.ofNat 10852539180562, Int.negSucc 12583487987218, Int.ofNat 14247620462541, Int.negSucc 16313693815315,
    Int.ofNat 17115011290375, Int.negSucc 18469198167064, Int.ofNat 17035132198865, Int.negSucc 16200846729781, Int.ofNat 11416319045253, Int.negSucc 7381598650552, Int.negSucc 93333653902, Int.ofNat 6189906491894,
    Int.negSucc 12456631788746, Int.ofNat 16358482482713, Int.negSucc 15650331279334, Int.ofNat 12744954171479, Int.negSucc 3823064820768, Int.negSucc 4135376307980, Int.ofNat 12004323495320, Int.negSucc 15025767935334,
    Int.ofNat 10323144141159, Int.negSucc 3287377801646, Int.negSucc 7252121228697, Int.ofNat 12272887451750, Int.negSucc 9081513759527, Int.ofNat 2687400089259, Int.ofNat 7098876847120, Int.negSucc 10269721476041,
    Int.ofNat 3811553988583, Int.ofNat 2393885536483, Int.negSucc 6951743877706, Int.ofNat 6342705758854, Int.ofNat 3101348723790, Int.negSucc 7977683438524, Int.ofNat 713349489703, Int.ofNat 5190042692841,
    Int.negSucc 1874262427691, Int.negSucc 2210754270018, Int.ofNat 1397775191965, Int.ofNat 603127900677, Int.negSucc 639532322687, Int.negSucc 86041077858, Int.ofNat 163079009434, Int.negSucc 238365648,
    Int.ofNat 48002652, Int.ofNat 9099993972, Int.negSucc 5495909681, Int.negSucc 2583338918, Int.negSucc 2085361261, Int.negSucc 1759419879, Int.negSucc 583948197, Int.negSucc 221988612,
    Int.negSucc 47959070, Int.negSucc 7243336, Int.negSucc 756568, Int.ofNat 171703, Int.ofNat 52654, Int.ofNat 10029, Int.ofNat 895, Int.negSucc 1565,
    Int.negSucc 1518, Int.negSucc 324, Int.negSucc 186, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6035999840716, Int.ofNat 11162596087318, Int.negSucc 11756512835385, Int.ofNat 10454786059641, Int.negSucc 10607105366300, Int.ofNat 8677918071906, Int.negSucc 8088168817236, Int.ofNat 5277276931574,
    Int.negSucc 3623359329783, Int.negSucc 43582394478, Int.ofNat 2751956444270, Int.negSucc 6519936129252, Int.ofNat 9445984184948, Int.negSucc 11543772448655, Int.ofNat 12840967163413, Int.negSucc 11123119859080,
    Int.ofNat 8929661624196, Int.negSucc 3097429462532, Int.negSucc 2014574569248, Int.ofNat 7925103706713, Int.negSucc 11371521614554, Int.ofNat 10754486185595, Int.negSucc 7776481932338, Int.ofNat 127131512078,
    Int.ofNat 6059244185089, Int.negSucc 9950584457893, Int.ofNat 9499955484173, Int.negSucc 2463336111858, Int.negSucc 4010087177224, Int.ofNat 8360603885293, Int.negSucc 7684947920376, Int.negSucc 104469319931,
    Int.ofNat 5763655564763, Int.negSucc 6050329884818, Int.ofNat 2953401639732, Int.ofNat 4139470339965, Int.negSucc 7041961506467, Int.ofNat 20904356580, Int.ofNat 5557653380885, Int.negSucc 1917038670655,
    Int.negSucc 2621894348234, Int.ofNat 1651770689582, Int.ofNat 756466553775, Int.negSucc 784228957002, Int.negSucc 106650147187, Int.ofNat 195149153904, Int.negSucc 5594588639, Int.ofNat 1874669598,
    Int.ofNat 11937280342, Int.negSucc 6426040390, Int.negSucc 2189461313, Int.negSucc 2247581744, Int.negSucc 2172255121, Int.negSucc 750068252, Int.negSucc 305387066, Int.negSucc 68389064,
    Int.negSucc 10994906, Int.negSucc 1248626, Int.ofNat 241310, Int.ofNat 75362, Int.ofNat 16345, Int.ofNat 3245, Int.negSucc 1662, Int.negSucc 1975,
    Int.negSucc 526, Int.negSucc 323, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2157858160096, Int.ofNat 4174047957446, Int.negSucc 4705708063843, Int.ofNat 4994405614922, Int.negSucc 5791204716069, Int.ofNat 6455785607759, Int.negSucc 7256377087224, Int.ofNat 8074798623433,
    Int.negSucc 8411015976606, Int.ofNat 8911892192147, Int.negSucc 8134739560095, Int.ofNat 7648859893673, Int.negSucc 5240576118509, Int.ofNat 3295538925255, Int.ofNat 421937167731, Int.negSucc 3329459773487,
    Int.ofNat 6489317231360, Int.negSucc 8382411650477, Int.ofNat 8142240460219, Int.negSucc 6716127003725, Int.ofNat 2242181143841, Int.ofNat 1927509198081, Int.negSucc 6285240666443, Int.ofNat 8254035720264,
    Int.negSucc 6262440609167, Int.ofNat 2576868837567, Int.ofNat 3387985886861, Int.negSucc 6978714988401, Int.ofNat 6126871715114, Int.negSucc 2687283378268, Int.negSucc 3414191661034, Int.ofNat 6560881517103,
    Int.negSucc 3731621121460, Int.negSucc 568282079519, Int.ofNat 4522815428204, Int.negSucc 4974645539109, Int.negSucc 941580788351, Int.ofNat 5232853652912, Int.negSucc 1585659591333, Int.negSucc 2830770902804,
    Int.ofNat 1738144719401, Int.ofNat 883495674656, Int.negSucc 890824303296, Int.negSucc 126681379945, Int.ofNat 223488654902, Int.negSucc 11242912706, Int.ofNat 3839154041, Int.ofNat 14628655535,
    Int.negSucc 7527398849, Int.negSucc 1611221116, Int.negSucc 2324344337, Int.negSucc 2589769201, Int.negSucc 927380578, Int.negSucc 403395228, Int.negSucc 93454493, Int.negSucc 15911384,
    Int.negSucc 1938269, Int.ofNat 328492, Int.ofNat 103901, Int.ofNat 24197, Int.ofNat 6478, Int.negSucc 1422, Int.negSucc 2342, Int.negSucc 819,
    Int.negSucc 539, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2437306916247, Int.negSucc 4478802742644, Int.ofNat 4710059706620, Int.negSucc 4110287410597, Int.ofNat 4135537573429, Int.negSucc 3231851193655, Int.ofNat 2941690450875, Int.negSucc 1636563213093,
    Int.ofNat 918690678102, Int.ofNat 751919745310, Int.negSucc 1866748412653, Int.ofNat 3542516815545, Int.negSucc 4679782304826, Int.ofNat 5561582123043, Int.negSucc 5934314247121, Int.ofNat 5071777880868,
    Int.negSucc 3903461888894, Int.ofNat 1166339790205, Int.ofNat 1258072077206, Int.negSucc 4059416154561, Int.ofNat 5658513344411, Int.negSucc 5451865334630, Int.ofNat 3947087221057, Int.negSucc 253002803928,
    Int.negSucc 3010048108314, Int.ofNat 5241749530987, Int.negSucc 5265670851209, Int.ofNat 1933181062561, Int.ofNat 1755042201963, Int.negSucc 4569137014829, Int.ofNat 4744853218169, Int.negSucc 869513456371,
    Int.negSucc 2888119604168, Int.ofNat 3931299833762, Int.negSucc 2446113351515, Int.negSucc 1796436774483, Int.ofNat 4278800214127, Int.negSucc 963196659257, Int.negSucc 2781507059640, Int.ofNat 1628215002774,
    Int.ofNat 963190638797, Int.negSucc 940284514952, Int.negSucc 145058851174, Int.ofNat 245310478261, Int.negSucc 16276911793, Int.ofNat 5561692965, Int.ofNat 17043177499, Int.negSucc 8733152591,
    Int.negSucc 930274870, Int.negSucc 2316681382, Int.negSucc 2987807515, Int.negSucc 1105281866, Int.negSucc 512027235, Int.negSucc 122471099, Int.negSucc 21979905, Int.negSucc 2846889,
    Int.ofNat 433785, Int.ofNat 139287, Int.ofNat 33176, Int.ofNat 10273, Int.negSucc 658, Int.negSucc 2449, Int.negSucc 1225, Int.negSucc 862,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1212483576481, Int.negSucc 2305504501722, Int.ofNat 2563515687905, Int.negSucc 2595287258450, Int.ofNat 2938187552260, Int.negSucc 3091105451141, Int.ofNat 3404364110485, Int.negSucc 3582347966522,
    Int.ofNat 3667300694604, Int.negSucc 3685127899619, Int.ofNat 3278647027768, Int.negSucc 2893142982889, Int.ofNat 1803625800146, Int.negSucc 875378985901, Int.negSucc 727547666181, Int.ofNat 1937217255033,
    Int.negSucc 3245904443702, Int.ofNat 3897844538064, Int.negSucc 3713553322729, Int.ofNat 2885036009333, Int.negSucc 856906499748, Int.negSucc 1125632033216, Int.ofNat 3131497482644, Int.negSucc 4031503076764,
    Int.ofNat 3197272085956, Int.negSucc 1350246025573, Int.negSucc 1524374119551, Int.ofNat 3502045449589, Int.negSucc 3414383608902, Int.ofNat 1741443418779, Int.ofNat 1358094546245, Int.negSucc 3414868136610,
    Int.ofNat 2532553357387, Int.negSucc 232115190574, Int.negSucc 2207467006146, Int.ofNat 2942259212804, Int.negSucc 232104916492, Int.negSucc 2476342055966, Int.ofNat 1341867484254, Int.ofNat 980531102048,
    Int.negSucc 922454848219, Int.negSucc 160455717492, Int.ofNat 258274544164, Int.negSucc 19777865819, Int.ofNat 6584765868, Int.ofNat 19080397494, Int.negSucc 9915837137, Int.negSucc 256725727,
    Int.negSucc 2240331108, Int.negSucc 3342972881, Int.negSucc 1271690047, Int.negSucc 624924797, Int.negSucc 154019289, Int.negSucc 29009264, Int.negSucc 3971159, Int.ofNat 555671,
    Int.ofNat 182584, Int.ofNat 42668, Int.ofNat 14001, Int.ofNat 800, Int.negSucc 2076, Int.negSucc 1757, Int.negSucc 1325, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 752018730272, Int.ofNat 1376171684012, Int.negSucc 1419186673852, Int.ofNat 1189407075994, Int.negSucc 1139538096904, Int.ofNat 773381285545, Int.negSucc 604368903318, Int.ofNat 75766549173,
    Int.ofNat 230346658511, Int.negSucc 887690307827, Int.ofNat 1287788422363, Int.negSucc 1910686532863, Int.ofNat 2236554457380, Int.negSucc 2499941253792, Int.ofNat 2454418349169, Int.negSucc 1998582287938,
    Int.ofNat 1337350382654, Int.negSucc 152007172109, Int.negSucc 918412169071, Int.ofNat 2068550520612, Int.negSucc 2650233663618, Int.ofNat 2508148578034, Int.negSucc 1696830639143, Int.ofNat 56140113429,
    Int.ofNat 1492078638140, Int.negSucc 2561363467977, Int.ofNat 2581527412702, Int.negSucc 1156538113031, Int.negSucc 696509989036, Int.ofNat 2202446578454, Int.negSucc 2485314807225, Int.ofNat 886327035588,
    Int.ofNat 1125546800886, Int.negSucc 2045492071117, Int.ofNat 1560305406818, Int.ofNat 399147401626, Int.negSucc 1977071489623, Int.ofNat 942445597767, Int.ofNat 930492503611, Int.negSucc 838931934356,
    Int.negSucc 171270142314, Int.ofNat 260773810700, Int.negSucc 20992285529, Int.ofNat 6514338752, Int.ofNat 20648657027, Int.negSucc 10911002959, Int.ofNat 291861705, Int.negSucc 2122055062,
    Int.negSucc 3635046347, Int.negSucc 1414516150, Int.negSucc 733820840, Int.negSucc 185987959, Int.negSucc 36603936, Int.negSucc 5272859, Int.ofNat 689735, Int.ofNat 234392,
    Int.ofNat 52001, Int.ofNat 16805, Int.ofNat 3062, Int.negSucc 986, Int.negSucc 2420, Int.negSucc 1955, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 660298414948, Int.ofNat 1253445618719, Int.negSucc 1356605820974, Int.ofNat 1327046196391, Int.negSucc 1445156947423, Int.ofNat 1435798750666, Int.negSucc 1522241790485, Int.ofNat 1492162938262,
    Int.negSucc 1470115156433, Int.ofNat 1353664072320, Int.negSucc 1129935038813, Int.ofNat 857318111720, Int.negSucc 379284615758, Int.negSucc 59401830660, Int.ofNat 696308335810, Int.negSucc 1152663803161,
    Int.ofNat 1615472266043, Int.negSucc 1750111812330, Int.ofNat 1584008079204, Int.negSucc 1089121508882, Int.ofNat 197086747384, Int.ofNat 698844356738, Int.negSucc 1544088531160, Int.ofNat 1877126481368,
    Int.negSucc 1523130430624, Int.ofNat 626797039588, Int.ofNat 657514774205, Int.negSucc 1620236661482, Int.ofNat 1737548695029, Int.negSucc 996892162063, Int.negSucc 389005216928, Int.ofNat 1507701758971,
    Int.negSucc 1434462107278, Int.ofNat 435238646309, Int.ofNat 777687392556, Int.negSucc 1386317470952, Int.ofNat 516613137554, Int.ofNat 819790933845, Int.negSucc 702995550967, Int.negSucc 175777654465,
    Int.ofNat 252170762426, Int.negSucc 19510853234, Int.ofNat 5169291683, Int.ofNat 21644333278, Int.negSucc 11557308394, Int.ofNat 614788586, Int.negSucc 1992963618, Int.negSucc 3848423407,
    Int.negSucc 1523151741, Int.negSucc 829460444, Int.negSucc 215772485, Int.negSucc 44178609, Int.negSucc 6673333, Int.ofNat 828248, Int.ofNat 294043, Int.ofNat 60629,
    Int.ofNat 17815, Int.ofNat 6111, Int.ofNat 1021, Int.negSucc 3200, Int.negSucc 2774, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 139233440306, Int.negSucc 239449993813, Int.ofNat 234891064220, Int.negSucc 146113198316, Int.ofNat 99001838667, Int.ofNat 48134722315, Int.negSucc 138334749976, Int.ofNat 344648805698,
    Int.negSucc 469442110631, Int.ofNat 709146539639, Int.negSucc 833770478906, Int.ofNat 1032256236906, Int.negSucc 1080626433893, Int.ofNat 1111155919871, Int.negSucc 979417095440, Int.ofNat 721000254710,
    Int.negSucc 357089173829, Int.negSucc 160398797024, Int.ofNat 617803470629, Int.negSucc 1070342629741, Int.ofNat 1241852207482, Int.negSucc 1140611645564, Int.ofNat 707770833521, Int.ofNat 11741171381,
    Int.negSucc 712517816075, Int.ofNat 1217028776819, Int.negSucc 1220125005685, Int.ofNat 666631241154, Int.ofNat 191838404037, Int.negSucc 949725716635, Int.ofNat 1176108477488, Int.negSucc 661706489832,
    Int.negSucc 263601564178, Int.ofNat 857050726597, Int.negSucc 815883327811, Int.ofNat 147204910363, Int.ofNat 665693857825, Int.negSucc 536517210086, Int.negSucc 172498219671, Int.ofNat 232978180460,
    Int.negSucc 15404569266, Int.ofNat 2672941602, Int.ofNat 21948337697, Int.negSucc 11739893279, Int.ofNat 649961674, Int.negSucc 1880724910, Int.negSucc 3972505902, Int.negSucc 1589689376,
    Int.negSucc 902851388, Int.negSucc 240609450, Int.negSucc 51021069, Int.negSucc 8056268, Int.ofNat 960546, Int.ofNat 358799, Int.ofNat 68270, Int.ofNat 16434,
    Int.ofNat 9771, Int.ofNat 4043, Int.negSucc 4066, Int.negSucc 3783, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 357560670307, Int.negSucc 683806873842, Int.ofNat 718475157303, Int.negSucc 690301133552, Int.ofNat 719244162731, Int.negSucc 685380951953, Int.ofNat 688942039879, Int.negSucc 632361221968,
    Int.ofNat 581104178430, Int.negSucc 479990539920, Int.ofNat 343640839307, Int.negSucc 183570634233, Int.negSucc 44568066649, Int.ofNat 245356879239, Int.negSucc 509672320644, Int.ofNat 671162547130,
    Int.negSucc 829751975855, Int.ofNat 816638730879, Int.negSucc 698587185872, Int.ofNat 421804516575, Int.negSucc 12491249024, Int.negSucc 387551618692, Int.ofNat 763780947931, Int.negSucc 879869339997,
    Int.ofNat 751427017490, Int.negSucc 334882681780, Int.negSucc 230861106892, Int.ofNat 682215297025, Int.negSucc 848964218878, Int.ofNat 563369966284, Int.negSucc 18881067063, Int.negSucc 530758528567,
    Int.ofNat 696777448765, Int.negSucc 354653625167, Int.negSucc 110236243077, Int.ofNat 492092379572, Int.negSucc 364723213629, Int.negSucc 160705965633, Int.ofNat 204925137259, Int.negSucc 9265733523,
    Int.negSucc 559023986, Int.ofNat 21447832408, Int.negSucc 11421745459, Int.ofNat 387655999, Int.negSucc 1802901150, Int.negSucc 4001415756, Int.negSucc 1609693428, Int.negSucc 946618490,
    Int.negSucc 257990782, Int.negSucc 56397703, Int.negSucc 9280951, Int.ofNat 1074365, Int.ofNat 423492, Int.ofNat 74937, Int.ofNat 12611, Int.ofNat 13702,
    Int.ofNat 8006, Int.negSucc 4963, Int.negSucc 4960, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18866149413, Int.negSucc 61904038289, Int.ofNat 60604483686, Int.negSucc 109760091435, Int.ofNat 129139989251, Int.negSucc 204087509935, Int.ofNat 240239249347, Int.negSucc 336127513643,
    Int.ofNat 379253848210, Int.negSucc 478446086212, Int.ofNat 507509867677, Int.negSucc 572989617084, Int.ofNat 553921948972, Int.negSucc 532578870476, Int.ofNat 429850498431, Int.negSucc 280247111849,
    Int.ofNat 91623965558, Int.ofNat 158734276552, Int.negSucc 354864414951, Int.ofNat 561081526557, Int.negSucc 605148548800, Int.ofNat 564127796658, Int.negSucc 347162689009, Int.ofNat 26418066094,
    Int.ofNat 289884218116, Int.negSucc 561381829364, Int.ofNat 575409084437, Int.negSucc 410800577926, Int.ofNat 38871436247, Int.ofNat 328694615950, Int.negSucc 485722115002, Int.ofNat 418325036757,
    Int.negSucc 47895870764, Int.negSucc 238815823636, Int.ofNat 323918140427, Int.negSucc 210390410101, Int.negSucc 140894666671, Int.ofNat 170818097009, Int.negSucc 2116589655, Int.negSucc 3934636908,
    Int.ofNat 20077894373, Int.negSucc 10652085573, Int.negSucc 127125779, Int.negSucc 1763282569, Int.negSucc 3933603847, Int.negSucc 1582471910, Int.negSucc 956188375, Int.negSucc 266072528,
    Int.negSucc 59681228, Int.negSucc 10204924, Int.ofNat 1157939, Int.ofNat 480952, Int.ofNat 80833, Int.ofNat 6986, Int.ofNat 17439, Int.ofNat 12626,
    Int.negSucc 5819, Int.negSucc 6254, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 202582339344, Int.ofNat 387433794695, Int.negSucc 401904381135, Int.ofNat 381448930023, Int.negSucc 387470966861, Int.ofNat 360675071563, Int.negSucc 348304014221, Int.ofNat 308414665960,
    Int.negSucc 264418129308, Int.ofNat 204317494144, Int.negSucc 117558879871, Int.ofNat 36073322856, Int.ofNat 91004712437, Int.negSucc 178994565469, Int.ofNat 314858618998, Int.negSucc 370153957135,
    Int.ofNat 447630816757, Int.negSucc 415966502418, Int.ofNat 359921163959, Int.negSucc 216952337963, Int.ofNat 20769251148, Int.ofNat 160831326368, Int.negSucc 361483917072, Int.ofNat 410772229299,
    Int.negSucc 404724823465, Int.ofNat 223617043847, Int.ofNat 11962845881, Int.negSucc 224369445094, Int.ofNat 380707371154, Int.negSucc 295283077623, Int.ofNat 145165456439, Int.ofNat 105993587931,
    Int.negSucc 256992014834, Int.ofNat 181560088830, Int.negSucc 89214474169, Int.negSucc 114967397549, Int.ofNat 134145388841, Int.ofNat 4810713398, Int.negSucc 6859671261, Int.ofNat 17866262751,
    Int.negSucc 9549664349, Int.negSucc 804297331, Int.negSucc 1752124701, Int.negSucc 3771814091, Int.negSucc 1510911023, Int.negSucc 930551196, Int.negSucc 263988187, Int.negSucc 60470185,
    Int.negSucc 10711350, Int.ofNat 1202310, Int.ofNat 523342, Int.ofNat 86142, Int.ofNat 808, Int.ofNat 20475, Int.ofNat 17426, Int.negSucc 6557,
    Int.negSucc 7585, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26883024137, Int.ofNat 78730376749, Int.negSucc 66334384688, Int.ofNat 105113363457, Int.negSucc 103389960042, Int.ofNat 155805795309, Int.negSucc 161614704071, Int.ofNat 223822299622,
    Int.negSucc 231150813693, Int.ofNat 292343670602, Int.negSucc 290587094467, Int.ofNat 330509313347, Int.negSucc 304936845450, Int.ofNat 296507550894, Int.negSucc 234648247981, Int.ofNat 157563870950,
    Int.negSucc 63988255329, Int.negSucc 69615695476, Int.ofNat 156608766245, Int.negSucc 280767612840, Int.ofNat 294167349874, Int.negSucc 311067324232, Int.ofNat 210486568616, Int.negSucc 82251619961,
    Int.negSucc 62688910856, Int.ofNat 222192030956, Int.negSucc 245284114182, Int.ofNat 250886013144, Int.negSucc 100014049340, Int.negSucc 42750863539, Int.ofNat 143083227136, Int.negSucc 204417688046,
    Int.ofNat 76944810522, Int.negSucc 7619113167, Int.negSucc 85994152305, Int.ofNat 98476343048, Int.ofNat 10367807623, Int.negSucc 8900106409, Int.ofNat 14960223023, Int.negSucc 8268258722,
    Int.negSucc 1527967330, Int.negSucc 1749992034, Int.negSucc 3523493750, Int.negSucc 1400987383, Int.negSucc 872430971, Int.negSucc 251995788, Int.negSucc 58668809, Int.negSucc 10733731,
    Int.ofNat 1203133, Int.ofNat 544076, Int.ofNat 90807, Int.negSucc 4373, Int.ofNat 22361, Int.ofNat 21790, Int.negSucc 7099, Int.negSucc 8849,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 123120099984, Int.negSucc 228383456064, Int.ofNat 243964835169, Int.negSucc 224893957148, Int.ofNat 234621543663, Int.negSucc 213296319147, Int.ofNat 210980964582, Int.negSucc 184987845912,
    Int.ofNat 162674216807, Int.negSucc 129742186576, Int.ofNat 80618690944, Int.negSucc 41516399445, Int.negSucc 34159732636, Int.ofNat 71577742530, Int.negSucc 158619449265, Int.ofNat 176921255214,
    Int.negSucc 241267459210, Int.ofNat 218706845917, Int.negSucc 218437024947, Int.ofNat 147938342451, Int.negSucc 66504314825, Int.negSucc 18732503656, Int.ofNat 134867173087, Int.negSucc 162779674825,
    Int.ofNat 215593673407, Int.negSucc 141774404753, Int.ofNat 78015049467, Int.ofNat 24851220500, Int.negSucc 123792306222, Int.ofNat 113555292633, Int.negSucc 124417817176, Int.ofNat 12338829490,
    Int.ofNat 36653375323, Int.negSucc 57557946793, Int.ofNat 66814905356, Int.ofNat 13766179527, Int.negSucc 9874064850, Int.ofNat 11620347768, Int.negSucc 6957452259, Int.negSucc 2180607559,
    Int.negSucc 1733877383, Int.negSucc 3201316665, Int.negSucc 1261067565, Int.negSucc 787825978, Int.negSucc 231426268, Int.negSucc 54505509, Int.negSucc 10270570, Int.ofNat 1161410,
    Int.ofNat 539655, Int.ofNat 94417, Int.negSucc 7172, Int.ofNat 22814, Int.ofNat 25085, Int.negSucc 7386, Int.negSucc 9932, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1495853718, Int.negSucc 24776125105, Int.ofNat 9970302372, Int.negSucc 40268910648, Int.ofNat 30696596160, Int.negSucc 70314263278, Int.ofNat 63854374127, Int.negSucc 111543388278,
    Int.ofNat 105076144339, Int.negSucc 155571459363, Int.ofNat 144381934262, Int.negSucc 186672568877, Int.ofNat 164870653208, Int.negSucc 182802670145, Int.ofNat 146202856682, Int.negSucc 124402598726,
    Int.ofNat 76562891721, Int.negSucc 12935562460, Int.negSucc 28615584304, Int.ofNat 109677508346, Int.negSucc 116289049066, Int.ofNat 166271190708, Int.negSucc 120557790845, Int.ofNat 100197175537,
    Int.negSucc 29483906993, Int.negSucc 43659703668, Int.ofNat 68479760421, Int.negSucc 121268431254, Int.ofNat 62676256536, Int.negSucc 50321364409, Int.negSucc 18068405803, Int.ofNat 51817290394,
    Int.negSucc 32900704519, Int.ofNat 41110068394, Int.ofNat 14744478191, Int.negSucc 9850474142, Int.ofNat 8178733713, Int.negSucc 5731816957, Int.negSucc 2666207367, Int.negSucc 1683717087,
    Int.negSucc 2823238381, Int.negSucc 1101069468, Int.negSucc 685021165, Int.negSucc 204447133, Int.negSucc 48485262, Int.negSucc 9385378, Int.ofNat 1082959, Int.ofNat 510732,
    Int.ofNat 96254, Int.negSucc 6804, Int.ofNat 21776, Int.ofNat 26793, Int.negSucc 7384, Int.negSucc 10727, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74875975253, Int.ofNat 126517107270, Int.negSucc 149659552554, Int.ofNat 127136981330, Int.negSucc 147983531219, Int.ofNat 125986955307, Int.negSucc 140621332199, Int.ofNat 118449471997,
    Int.negSucc 121355539843, Int.ofNat 98526311020, Int.negSucc 83769750316, Int.ofNat 61235540024, Int.negSucc 25396590388, Int.ofNat 7099384022, Int.ofNat 46146291449, Int.negSucc 52514319458,
    Int.ofNat 108417633128, Int.negSucc 93890315011, Int.ofNat 128355270721, Int.negSucc 90628745663, Int.ofNat 82752085293, Int.negSucc 36774431202, Int.negSucc 11095748186, Int.ofNat 32660246023,
    Int.negSucc 86415475671, Int.ofNat 58187655167, Int.negSucc 76941063486, Int.ofNat 19585567464, Int.ofNat 508352563, Int.negSucc 24714636787, Int.ofNat 48453927621, Int.negSucc 14179732846,
    Int.ofNat 22070215929, Int.ofNat 13575431420, Int.negSucc 9072725792, Int.ofNat 4973618060, Int.negSucc 4656534901, Int.negSucc 2926939499, Int.negSucc 1587485495, Int.negSucc 2411570831,
    Int.negSucc 931533082, Int.negSucc 573288590, Int.negSucc 173697172, Int.negSucc 41289704, Int.negSucc 8192109, Int.ofNat 976895, Int.ofNat 461941, Int.ofNat 95509,
    Int.negSucc 3353, Int.ofNat 19431, Int.ofNat 26629, Int.negSucc 7091, Int.negSucc 11148, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18026052413, Int.negSucc 25849850313, Int.ofNat 32701714118, Int.negSucc 17251909092, Int.ofNat 22496918352, Int.ofNat 19551553, Int.ofNat 5299526667, Int.ofNat 25330080309,
    Int.negSucc 18060484753, Int.ofNat 55864080936, Int.negSucc 44376258326, Int.ofNat 84958530146, Int.negSucc 66869266667, Int.ofNat 101551296910, Int.negSucc 75671649284, Int.ofNat 92925166679,
    Int.negSucc 61845697556, Int.ofNat 52471656766, Int.negSucc 25212506874, Int.negSucc 9683933317, Int.ofNat 18652690043, Int.negSucc 62704608571, Int.ofNat 42511363811, Int.negSucc 70818891576,
    Int.ofNat 29196438933, Int.negSucc 27608674930, Int.negSucc 4500550765, Int.ofNat 25280327574, Int.negSucc 18787169498, Int.ofNat 36358301601, Int.negSucc 2097395633, Int.ofNat 9305154166,
    Int.ofNat 10921911316, Int.negSucc 7851090901, Int.ofNat 2281425960, Int.negSucc 3750172866, Int.negSucc 2949815442, Int.negSucc 1443649568, Int.negSucc 1990923264, Int.negSucc 762653119,
    Int.negSucc 461549189, Int.negSucc 141874031, Int.negSucc 33652088, Int.negSucc 6830767, Int.ofNat 853704, Int.ofNat 400565, Int.ofNat 91579, Int.ofNat 2253,
    Int.ofNat 16159, Int.ofNat 24612, Int.negSucc 6542, Int.negSucc 11148, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37140255745, Int.negSucc 48617970339, Int.ofNat 75560237212, Int.negSucc 51073981301, Int.ofNat 78718033499, Int.negSucc 54984259722, Int.ofNat 81659665933, Int.negSucc 58264740391,
    Int.ofNat 80875442260, Int.negSucc 57817730058, Int.ofNat 71915535930, Int.negSucc 50176585741, Int.ofNat 50932116910, Int.negSucc 33150097461, Int.ofNat 17584375277, Int.negSucc 8346096931,
    Int.negSucc 21590359374, Int.ofNat 16879631293, Int.negSucc 52273463809, Int.ofNat 30993652669, Int.negSucc 58016975123, Int.ofNat 25636076460, Int.negSucc 33119573014, Int.ofNat 5401876392,
    Int.ofNat 6372910285, Int.negSucc 11321070464, Int.ofNat 30166157791, Int.negSucc 9243087405, Int.ofNat 22646785050, Int.ofNat 4001287433, Int.ofNat 1696588767, Int.ofNat 7605734959,
    Int.negSucc 6468770407, Int.ofNat 267613837, Int.negSucc 2999170839, Int.negSucc 2762720366, Int.negSucc 1260657340, Int.negSucc 1585331285, Int.negSucc 603358800, Int.negSucc 357256000,
    Int.negSucc 111360649, Int.negSucc 26238300, Int.negSucc 5440550, Int.ofNat 723490, Int.ofNat 334574, Int.ofNat 84325, Int.ofNat 8548, Int.ofNat 12440,
    Int.ofNat 21063, Int.negSucc 5797, Int.negSucc 10727, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21683615304, Int.ofNat 56914633825, Int.negSucc 41366057603, Int.ofNat 51624783825, Int.negSucc 35163705123, Int.ofNat 40522552011, Int.negSucc 24349925690, Int.ofNat 23032338293,
    Int.negSucc 8866394470, Int.negSucc 525539257, Int.ofNat 10108420849, Int.negSucc 27652853587, Int.ofNat 29255641646, Int.negSucc 52640774627, Int.ofNat 42934523119, Int.negSucc 66972505244,
    Int.ofNat 44787132455, Int.negSucc 62513256531, Int.ofNat 31646235815, Int.negSucc 37464686748, Int.ofNat 8085958802, Int.negSucc 1591962694, Int.negSucc 13048186395, Int.ofNat 25993783986,
    Int.negSucc 18584283718, Int.ofNat 30057511188, Int.negSucc 7792149298, Int.ofNat 14149440422, Int.ofNat 4828872530, Int.negSucc 2065301350, Int.ofNat 6067706611, Int.negSucc 5566662674,
    Int.ofNat 230270264, Int.negSucc 2372980399, Int.negSucc 1992701750, Int.negSucc 938528251, Int.negSucc 1132458818, Int.negSucc 427735195, Int.negSucc 259316283, Int.negSucc 81557659,
    Int.negSucc 19733592, Int.negSucc 4252417, Int.ofNat 564742, Int.ofNat 263116, Int.ofNat 67546, Int.ofNat 17092, Int.negSucc 592, Int.ofNat 24109,
    Int.negSucc 4932, Int.negSucc 9932, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r0_e0_M : List (List Int) := c2_LL_4_r0_e0_p0 ++ c2_LL_4_r0_e0_p1 ++ c2_LL_4_r0_e0_p2 ++ c2_LL_4_r0_e0_p3 ++ c2_LL_4_r0_e0_p4 ++ c2_LL_4_r0_e0_p5 ++ c2_LL_4_r0_e0_p6
private def c2_LL_4_r0_e0 : List (List Int) × Nat := (c2_LL_4_r0_e0_M, 22748008741065302)
private def c2_LL_4_r0 : List (List (List Int) × Nat) := [c2_LL_4_r0_e0]

private def c2_LL_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 59567768941938398, Int.negSucc 458398764105950719, Int.ofNat 1151792958105768499, Int.negSucc 1551467763124463373, Int.ofNat 1305075820216863410, Int.negSucc 623065019519776340, Int.negSucc 7575054362366492, Int.ofNat 277309619303555192,
    Int.negSucc 223072360123813550, Int.ofNat 61198781618524712, Int.ofNat 44950307024400776, Int.negSucc 65094918599041064, Int.ofNat 42625057851369980, Int.negSucc 18411220679235707, Int.ofNat 5625175390335573, Int.negSucc 1232372019120979,
    Int.ofNat 189914467979125, Int.negSucc 18291633378116, Int.ofNat 1205172977662, Int.negSucc 522985498483, Int.negSucc 279693545271, Int.ofNat 632149358861, Int.negSucc 941492152798, Int.ofNat 1085769081483,
    Int.negSucc 318445340874, Int.negSucc 97619792459, Int.ofNat 636077474134, Int.negSucc 1049656446632, Int.ofNat 550629179490, Int.ofNat 71057053390, Int.negSucc 767460153620, Int.ofNat 813309132610,
    Int.negSucc 182237167090, Int.negSucc 276181510231, Int.ofNat 909309854846, Int.negSucc 612299727365, Int.negSucc 888870619245, Int.ofNat 891064026970, Int.ofNat 509097143216, Int.negSucc 655926824530,
    Int.negSucc 182472172206, Int.ofNat 332062019713, Int.ofNat 24204883705, Int.negSucc 126151980830, Int.ofNat 18905265150, Int.ofNat 36712499428, Int.negSucc 17117996246, Int.negSucc 7532667834,
    Int.ofNat 7698713781, Int.ofNat 101981322, Int.negSucc 1700469078, Int.ofNat 1634836170, Int.negSucc 392281634, Int.negSucc 2469071383, Int.ofNat 99441260, Int.ofNat 2929548699,
    Int.ofNat 1320982655, Int.negSucc 2008412800, Int.negSucc 2284957354, Int.negSucc 381604232, Int.ofNat 953998258, Int.ofNat 1154907716, Int.ofNat 624156624, Int.ofNat 53978217,
    Int.negSucc 191003183, Int.negSucc 217513278, Int.negSucc 150405947, Int.negSucc 79909295, Int.negSucc 36508222, Int.negSucc 14076449, Int.negSucc 4996942, Int.negSucc 1543850,
    Int.negSucc 453352, Int.negSucc 118798, Int.negSucc 30532, Int.negSucc 7359, Int.negSucc 1831, Int.negSucc 461, Int.negSucc 121, Int.negSucc 32
],
  [
    Int.negSucc 1150045912901522523, Int.ofNat 2654222793580788904, Int.negSucc 3262199737819677583, Int.ofNat 3259407112535766535, Int.negSucc 2293665155453514214, Int.ofNat 856284905365921112, Int.ofNat 245745882342801651, Int.negSucc 605723599068272190,
    Int.ofNat 407473727587584677, Int.negSucc 77628632271184145, Int.negSucc 109386808968969637, Int.ofNat 130186998641079473, Int.negSucc 79478217323623373, Int.ofNat 32519873273237105, Int.negSucc 9373433227941487, Int.ofNat 1901532401678817,
    Int.negSucc 257111429521856, Int.ofNat 14435712426159, Int.ofNat 2134795648603, Int.negSucc 617642872328, Int.negSucc 353243115209, Int.ofNat 1751889831690, Int.negSucc 2024596123585, Int.ofNat 2015170528180,
    Int.negSucc 1056054333878, Int.negSucc 375807578486, Int.ofNat 1980923239705, Int.negSucc 2192003560402, Int.ofNat 994144273889, Int.ofNat 118072268883, Int.negSucc 1996520036491, Int.ofNat 2255386919445,
    Int.ofNat 52281267491, Int.negSucc 1597282691064, Int.ofNat 1730064771116, Int.negSucc 236508040355, Int.negSucc 1897828730776, Int.ofNat 1109528841131, Int.ofNat 1162304530410, Int.negSucc 946736868134,
    Int.negSucc 453801193160, Int.ofNat 494964726706, Int.ofNat 84862520108, Int.negSucc 181146796649, Int.ofNat 29170662887, Int.ofNat 44154654135, Int.negSucc 35475278975, Int.negSucc 2039294284,
    Int.ofNat 18262135112, Int.negSucc 6747648841, Int.negSucc 5100316180, Int.ofNat 7630544704, Int.negSucc 782405482, Int.negSucc 7471493239, Int.ofNat 1291472857, Int.ofNat 6690830280,
    Int.ofNat 1616140460, Int.negSucc 3824356881, Int.negSucc 4275739584, Int.negSucc 1023205354, Int.ofNat 2024311751, Int.ofNat 2330532796, Int.ofNat 1187372627, Int.ofNat 135122147,
    Int.negSucc 396016344, Int.negSucc 434046615, Int.negSucc 297399838, Int.negSucc 161008457, Int.negSucc 71409272, Int.negSucc 28417165, Int.negSucc 9721996, Int.negSucc 3115316,
    Int.negSucc 879614, Int.negSucc 239205, Int.negSucc 59271, Int.negSucc 14741, Int.negSucc 3582, Int.negSucc 915, Int.negSucc 240, Int.negSucc 63
],
  [
    Int.ofNat 2600023790835036410, Int.negSucc 4906328192688949915, Int.ofNat 4001839234185027283, Int.negSucc 2559434379412214441, Int.ofNat 944389165046460593, Int.ofNat 294694725910665626, Int.negSucc 802611156477241263, Int.ofNat 662397853180318981,
    Int.negSucc 260093269127097470, Int.negSucc 52020926475121383, Int.ofNat 156722480274767431, Int.negSucc 124329138867468117, Int.ofNat 61191645154798672, Int.negSucc 20344800349745831, Int.ofNat 4422180847575000, Int.negSucc 524533008805147,
    Int.negSucc 7818198416189, Int.ofNat 16117382675759, Int.negSucc 1236543286688, Int.negSucc 1151568074953, Int.negSucc 437947305875, Int.ofNat 1168150679547, Int.negSucc 1900287853426, Int.ofNat 2201581204513,
    Int.negSucc 737523117809, Int.negSucc 28643204232, Int.ofNat 1205681153826, Int.negSucc 2166078128167, Int.ofNat 1186212811072, Int.ofNat 26764108348, Int.negSucc 1441916135818, Int.ofNat 1721042672799,
    Int.negSucc 537173019658, Int.negSucc 516833536723, Int.ofNat 1918436937213, Int.negSucc 1329154484890, Int.negSucc 1786481620314, Int.ofNat 1871974837655, Int.ofNat 991390346549, Int.negSucc 1359265772555,
    Int.negSucc 342258706882, Int.ofNat 680318510517, Int.ofNat 38033694897, Int.negSucc 254647786715, Int.ofNat 40648574417, Int.ofNat 72152879726, Int.negSucc 34320722107, Int.negSucc 13834667409,
    Int.ofNat 14883135740, Int.negSucc 365966677, Int.negSucc 2887124609, Int.ofNat 3387700704, Int.negSucc 1207568282, Int.negSucc 4878438787, Int.ofNat 523464130, Int.ofNat 5826483808,
    Int.ofNat 2442778679, Int.negSucc 4097034023, Int.negSucc 4529420124, Int.negSucc 659442507, Int.ofNat 1968570724, Int.ofNat 2293189286, Int.ofNat 1213007405, Int.ofNat 83568208,
    Int.negSucc 391308780, Int.negSucc 433241349, Int.negSucc 296707827, Int.negSucc 156472534, Int.negSucc 71052961, Int.negSucc 27278231, Int.negSucc 9629048, Int.negSucc 2966608,
    Int.negSucc 866398, Int.negSucc 226704, Int.negSucc 58011, Int.negSucc 13998, Int.negSucc 3480, Int.negSucc 880, Int.negSucc 231, Int.negSucc 62
],
  [
    Int.negSucc 1847597581764497802, Int.ofNat 3049128415602700767, Int.negSucc 1440112335878064657, Int.negSucc 341544103439512459, Int.ofNat 1512694148925912065, Int.negSucc 1732740052498518308, Int.ofNat 1217058493730136608, Int.negSucc 480994547634276303,
    Int.negSucc 46484765903735090, Int.ofNat 235728440574941630, Int.negSucc 197901138912639537, Int.ofNat 98272436186837619, Int.negSucc 29423662146251514, Int.ofNat 2941586655152213, Int.ofNat 1701936849641947, Int.negSucc 924678436956230,
    Int.ofNat 231907653255254, Int.negSucc 37103468453566, Int.ofNat 2903526432164, Int.negSucc 385951692107, Int.negSucc 126725086701, Int.ofNat 1639132077359, Int.negSucc 1866370231441, Int.ofNat 2136792452149,
    Int.negSucc 1234199948910, Int.negSucc 309219446576, Int.ofNat 1800769927538, Int.negSucc 2127401474695, Int.ofNat 1144137204282, Int.negSucc 38453140982, Int.negSucc 1920096351469, Int.ofNat 2248518297302,
    Int.ofNat 15179058327, Int.negSucc 1409574905997, Int.ofNat 1558572165817, Int.negSucc 449517457982, Int.negSucc 1622327572072, Int.ofNat 1244914919594, Int.ofNat 934010527381, Int.negSucc 1001913133364,
    Int.negSucc 323518009460, Int.ofNat 506596528917, Int.ofNat 28455285678, Int.negSucc 178620538140, Int.ofNat 48614482394, Int.ofNat 40428820165, Int.negSucc 40998432868, Int.negSucc 129290764,
    Int.ofNat 19618220729, Int.negSucc 7265694640, Int.negSucc 5388909685, Int.ofNat 7611313772, Int.negSucc 836293129, Int.negSucc 7433214252, Int.ofNat 1561609170, Int.ofNat 6828133757,
    Int.ofNat 1283710064, Int.negSucc 4111106291, Int.negSucc 4138427711, Int.negSucc 796564996, Int.ofNat 2111369135, Int.ofNat 2310000092, Int.ofNat 1115761322, Int.ofNat 83114366,
    Int.negSucc 410939377, Int.negSucc 431465625, Int.negSucc 288923502, Int.negSucc 154250562, Int.negSucc 67673007, Int.negSucc 26621227, Int.negSucc 9044905, Int.negSucc 2866155,
    Int.negSucc 805759, Int.negSucc 216874, Int.negSucc 53702, Int.negSucc 13279, Int.negSucc 3246, Int.negSucc 830, Int.negSucc 219, Int.negSucc 58
],
  [
    Int.negSucc 1042635145309164683, Int.ofNat 2520889148407816473, Int.negSucc 3428146299202644360, Int.ofNat 3959442126588844620, Int.negSucc 3539633812061251517, Int.ofNat 2297811095313744311, Int.negSucc 878142910076805990, Int.negSucc 106853362708725906,
    Int.ofNat 462924371011901218, Int.negSucc 386361304058330814, Int.ofNat 183023587223961052, Int.negSucc 39834660781809596, Int.negSucc 11974498323324797, Int.ofNat 14443711781904459, Int.negSucc 6342103017686511, Int.ofNat 1614336774394036,
    Int.negSucc 241152889600076, Int.ofNat 14160395781199, Int.ofNat 5194787946145, Int.negSucc 1979175575945, Int.negSucc 143462642765, Int.ofNat 879912189758, Int.negSucc 1921055926292, Int.ofNat 2240456926881,
    Int.negSucc 1059972169595, Int.ofNat 468092014953, Int.ofNat 1023905118438, Int.negSucc 2328680185569, Int.ofNat 1412956865370, Int.negSucc 329988522126, Int.negSucc 1156934343587, Int.ofNat 2006809512856,
    Int.negSucc 1027266092455, Int.negSucc 443050946433, Int.ofNat 2178985684980, Int.negSucc 1585531281808, Int.negSucc 1784792255883, Int.ofNat 2088027255534, Int.ofNat 898143485841, Int.negSucc 1467262922729,
    Int.negSucc 270701317278, Int.ofNat 712300990803, Int.ofNat 6921058721, Int.negSucc 255237959959, Int.ofNat 48545620812, Int.ofNat 66247136860, Int.negSucc 34193654971, Int.negSucc 9538916200,
    Int.ofNat 13212947732, Int.negSucc 2251977653, Int.negSucc 1333297083, Int.ofNat 3796932078, Int.negSucc 2469916242, Int.negSucc 4703083028, Int.ofNat 1507963273, Int.ofNat 5703866115,
    Int.ofNat 1816629111, Int.negSucc 4313104787, Int.negSucc 4378874123, Int.negSucc 352232386, Int.ofNat 2137828211, Int.ofNat 2236049949, Int.ofNat 1105309614, Int.ofNat 13177276,
    Int.negSucc 416622146, Int.negSucc 426858270, Int.negSucc 284189782, Int.negSucc 146653460, Int.negSucc 65381701, Int.negSucc 24785237, Int.negSucc 8601397, Int.negSucc 2628173,
    Int.negSucc 755017, Int.negSucc 196752, Int.negSucc 49700, Int.negSucc 12041, Int.negSucc 2987, Int.negSucc 765, Int.negSucc 201, Int.negSucc 54
],
  [
    Int.ofNat 3316837019964361467, Int.negSucc 6582303313113778698, Int.ofNat 6195583123919964124, Int.negSucc 5077695474335598967, Int.ofNat 3224080362410245866, Int.negSucc 1192619781995461649, Int.negSucc 294048299400943177, Int.ofNat 885149509137024677,
    Int.negSucc 765014122333932363, Int.ofNat 380920299829538868, Int.negSucc 78430125101193352, Int.negSucc 44225266826425738, Int.ofNat 50469994978138578, Int.negSucc 24892065898038204, Int.ofNat 7331977484777102, Int.negSucc 1225902070311495,
    Int.ofNat 76134097185463, Int.ofNat 10367055740106, Int.negSucc 3931294981936, Int.negSucc 1282120821762, Int.ofNat 496070568560, Int.ofNat 1338453581094, Int.negSucc 1491145593340, Int.ofNat 2340080179718,
    Int.negSucc 1484827912003, Int.negSucc 146381618040, Int.ofNat 1304844999125, Int.negSucc 1941392258473, Int.ofNat 1423512970864, Int.negSucc 336111653828, Int.negSucc 1663147041983, Int.ofNat 2108522169350,
    Int.negSucc 106149390846, Int.negSucc 904022796222, Int.ofNat 1186485571554, Int.negSucc 941160351925, Int.negSucc 1019665340896, Int.ofNat 1529601823540, Int.ofNat 441201940794, Int.negSucc 1108256523940,
    Int.negSucc 47204426758, Int.ofNat 525639864979, Int.negSucc 88244670715, Int.negSucc 172252662480, Int.ofNat 87206622378, Int.ofNat 33158513932, Int.negSucc 51126510594, Int.ofNat 3197645701,
    Int.ofNat 21750114675, Int.negSucc 7884693560, Int.negSucc 5742765900, Int.ofNat 7269183130, Int.negSucc 969890008, Int.negSucc 7142811480, Int.ofNat 2068914504, Int.ofNat 6968706559,
    Int.ofNat 624800086, Int.negSucc 4628751171, Int.negSucc 3833224668, Int.negSucc 339654687, Int.ofNat 2261354013, Int.ofNat 2249863878, Int.ofNat 972360164, Int.negSucc 15749625,
    Int.negSucc 436084414, Int.negSucc 423907265, Int.negSucc 271813454, Int.negSucc 141136181, Int.negSucc 60629563, Int.negSucc 23300341, Int.negSucc 7811191, Int.negSucc 2419939,
    Int.negSucc 674700, Int.negSucc 177913, Int.negSucc 44030, Int.negSucc 10776, Int.negSucc 2669, Int.negSucc 686, Int.negSucc 183, Int.negSucc 48
],
  [
    Int.negSucc 2928026432129876110, Int.ofNat 5495147355318798089, Int.negSucc 4392188775394591731, Int.ofNat 2641100461606887454, Int.negSucc 669629760491704572, Int.negSucc 867169028172071884, Int.ofNat 1508400945175525013, Int.negSucc 1301939290098857384,
    Int.ofNat 698466342455382295, Int.negSucc 167130759753748767, Int.negSucc 87576773598107531, Int.ofNat 119790902580011400, Int.negSucc 68631961842592609, Int.ofNat 23667293639459953, Int.negSucc 4578653799691025, Int.ofNat 233413078329933,
    Int.ofNat 78188517749158, Int.negSucc 18095382551634, Int.ofNat 5456621946766, Int.negSucc 527772681224, Int.ofNat 448777187685, Int.ofNat 358872742119, Int.negSucc 1837580846070, Int.ofNat 2151132562708,
    Int.negSucc 1652505269932, Int.ofNat 1224840959653, Int.ofNat 782892337461, Int.negSucc 2445090769523, Int.ofNat 1691715335153, Int.negSucc 936800137003, Int.negSucc 691277084938, Int.ofNat 2460708565332,
    Int.negSucc 1700464242385, Int.negSucc 422101083277, Int.ofNat 2443711504526, Int.negSucc 1811838082073, Int.negSucc 1669530913036, Int.ofNat 2257773079030, Int.ofNat 693767319278, Int.negSucc 1525970112016,
    Int.negSucc 138463148126, Int.ofNat 707565597771, Int.negSucc 45187842433, Int.negSucc 234220220624, Int.ofNat 59883534212, Int.ofNat 49557073645, Int.negSucc 32916085258, Int.negSucc 536500332,
    Int.ofNat 10151195038, Int.negSucc 5890040323, Int.ofNat 1201958919, Int.ofNat 4633717582, Int.negSucc 4489627305, Int.negSucc 4424307203, Int.ofNat 3146768230, Int.ofNat 5422589877,
    Int.ofNat 696330890, Int.negSucc 4590804788, Int.negSucc 4035504820, Int.ofNat 142002712, Int.ofNat 2376209306, Int.ofNat 2118620279, Int.ofNat 921899496, Int.negSucc 94569252,
    Int.negSucc 450368554, Int.negSucc 413140895, Int.negSucc 262856786, Int.negSucc 131058473, Int.negSucc 56651326, Int.negSucc 21044513, Int.negSucc 7095774, Int.negSucc 2139768,
    Int.negSucc 597931, Int.negSucc 154892, Int.negSucc 38332, Int.negSucc 9367, Int.negSucc 2323, Int.negSucc 607, Int.negSucc 161, Int.negSucc 43
],
  [
    Int.ofNat 692924193062301236, Int.negSucc 1061876562003672129, Int.ofNat 179677149676583734, Int.ofNat 964613543406803889, Int.negSucc 1900319603932342603, Int.ofNat 2207100399975524731, Int.negSucc 1802644599479533047, Int.ofNat 1001177506416733903,
    Int.negSucc 259713234379186303, Int.negSucc 144528669302095704, Int.ofNat 222957172692121506, Int.negSucc 144922269951343810, Int.ofNat 57499753591547223, Int.negSucc 12898641115065606, Int.ofNat 613349079852808, Int.ofNat 393323137200255,
    Int.negSucc 44174980286556, Int.negSucc 6164509414491, Int.ofNat 50013397742, Int.negSucc 3646442196039, Int.ofNat 738271516852, Int.ofNat 718856319976, Int.negSucc 822242258170, Int.ofNat 2486830620339,
    Int.negSucc 1576873495516, Int.ofNat 225128433111, Int.ofNat 281643754488, Int.negSucc 1571780457081, Int.ofNat 1751152959875, Int.negSucc 730251314538, Int.negSucc 1010101093663, Int.ofNat 1627645068566,
    Int.negSucc 440133972246, Int.ofNat 110777949045, Int.ofNat 631268304526, Int.negSucc 1789633568023, Int.negSucc 69084271810, Int.ofNat 1964898074449, Int.negSucc 329096517044, Int.negSucc 1249016994706,
    Int.ofNat 374815792194, Int.ofNat 542296383963, Int.negSucc 259566027622, Int.negSucc 159844708585, Int.ofNat 139688840013, Int.ofNat 23116802298, Int.negSucc 62632308368, Int.ofNat 6811771601,
    Int.ofNat 23107614515, Int.negSucc 7769409975, Int.negSucc 5592385661, Int.ofNat 6025542725, Int.negSucc 1278143405, Int.negSucc 6183663025, Int.ofNat 2751856802, Int.ofNat 6833082450,
    Int.negSucc 334965864, Int.negSucc 5244997643, Int.negSucc 3309593308, Int.ofNat 340013833, Int.ofNat 2426212871, Int.ofNat 2115881350, Int.ofNat 759725430, Int.negSucc 149902377,
    Int.negSucc 462691631, Int.negSucc 407322083, Int.negSucc 246090976, Int.negSucc 122579321, Int.negSucc 51103453, Int.negSucc 18951756, Int.negSucc 6233175, Int.negSucc 1865656,
    Int.negSucc 514255, Int.negSucc 131555, Int.negSucc 32598, Int.negSucc 7884, Int.negSucc 1995, Int.negSucc 519, Int.negSucc 141, Int.negSucc 38
]
]

private def c2_LL_4_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1123846261862054370, Int.negSucc 2355328843049655935, Int.ofNat 2594560386210916149, Int.negSucc 2743601540921173705, Int.ofNat 2554407056764626407, Int.negSucc 1932578497351333391, Int.ofNat 1046791502236739195, Int.negSucc 233141872063986559,
    Int.negSucc 243285389752500485, Int.ofNat 350667951189331734, Int.negSucc 245818120743940791, Int.ofNat 108766515338836776, Int.negSucc 27697471623712221, Int.ofNat 1302738404252941, Int.ofNat 1366139691838754, Int.negSucc 184210855442752,
    Int.negSucc 79842622111684, Int.negSucc 2143789722776, Int.ofNat 7474346183736, Int.ofNat 808487701340, Int.ofNat 2174357001636, Int.negSucc 160382395284, Int.negSucc 1456252658246, Int.ofNat 1782135512605,
    Int.negSucc 2507337832798, Int.ofNat 1935135949981, Int.ofNat 547442437197, Int.negSucc 2210991880857, Int.ofNat 1873849856961, Int.negSucc 1715246494526, Int.negSucc 149299214041, Int.ofNat 2925901833346,
    Int.negSucc 2196135448460, Int.negSucc 549262527067, Int.ofNat 2347400032422, Int.negSucc 1711051514504, Int.negSucc 1220547844754, Int.ofNat 2085622590275, Int.ofNat 289591132156, Int.negSucc 1347513586459,
    Int.ofNat 76971272377, Int.ofNat 578502297566, Int.negSucc 119725005344, Int.negSucc 160130597208, Int.ofNat 72914465633, Int.ofNat 13319512292, Int.negSucc 29690898689, Int.ofNat 15025028757,
    Int.ofNat 5805837853, Int.negSucc 11604225582, Int.ofNat 4311146902, Int.ofNat 5996103220, Int.negSucc 6930677176, Int.negSucc 4054739066, Int.ofNat 5303982399, Int.ofNat 4886454567,
    Int.negSucc 963396266, Int.negSucc 4807123195, Int.negSucc 3380789122, Int.ofNat 783436226, Int.ofNat 2612850913, Int.ofNat 1914841355, Int.ofNat 663692012, Int.negSucc 224554226,
    Int.negSucc 480827210, Int.negSucc 388643552, Int.negSucc 232695110, Int.negSucc 110944775, Int.negSucc 45896696, Int.negSucc 16599765, Int.negSucc 5370754, Int.negSucc 1592071,
    Int.negSucc 427860, Int.negSucc 110137, Int.negSucc 26562, Int.negSucc 6595, Int.negSucc 1644, Int.negSucc 441, Int.negSucc 119, Int.negSucc 32
],
  [
    Int.negSucc 1364553734960149748, Int.ofNat 2673382980057936147, Int.negSucc 2474828836119326051, Int.ofNat 2068862050378143148, Int.negSucc 1435824288303451614, Int.ofNat 676011876347960722, Int.ofNat 2196887831482190, Int.negSucc 403777602661147874,
    Int.ofNat 479544917199557351, Int.negSucc 343079839855744637, Int.ofNat 163251067182960441, Int.negSucc 45685034757568148, Int.ofNat 1979245089868060, Int.ofNat 3331612179356197, Int.negSucc 590784256224547, Int.negSucc 319651941453068,
    Int.ofNat 66461016561243, Int.ofNat 39719349331037, Int.ofNat 347783612315, Int.negSucc 7275879100933, Int.negSucc 113710285775, Int.negSucc 763725189718, Int.ofNat 73270780059, Int.ofNat 2247673148919,
    Int.negSucc 1230091315441, Int.ofNat 1060598479982, Int.negSucc 1332775722890, Int.negSucc 1037185937962, Int.ofNat 1908692842790, Int.negSucc 1150972748748, Int.ofNat 311844810422, Int.ofNat 678525239866,
    Int.negSucc 1206265327448, Int.ofNat 1671885847035, Int.ofNat 84680659297, Int.negSucc 2927952888524, Int.ofNat 1056856459847, Int.ofNat 2462215517820, Int.negSucc 1245491803753, Int.negSucc 1368245440329,
    Int.ofNat 861431952396, Int.ofNat 535346088597, Int.negSucc 443613212527, Int.negSucc 137904461196, Int.ofNat 187085637020, Int.ofNat 11857137669, Int.negSucc 67650550067, Int.ofNat 8993012005,
    Int.ofNat 20637338814, Int.negSucc 5844045525, Int.negSucc 3878120136, Int.ofNat 3186863691, Int.negSucc 1985416901, Int.negSucc 4019421022, Int.ofNat 3531146624, Int.ofNat 6006902415,
    Int.negSucc 1527215142, Int.negSucc 5723491524, Int.negSucc 2519048597, Int.ofNat 1196166716, Int.ofNat 2536868784, Int.ofNat 1868162656, Int.ofNat 488106099, Int.negSucc 299840821,
    Int.negSucc 479441135, Int.negSucc 377468767, Int.negSucc 212498932, Int.negSucc 100139126, Int.negSucc 40227634, Int.negSucc 14208748, Int.negSucc 4564111, Int.negSucc 1303500,
    Int.negSucc 354576, Int.negSucc 87247, Int.negSucc 21748, Int.negSucc 5218, Int.negSucc 1364, Int.negSucc 361, Int.negSucc 99, Int.negSucc 26
],
  [
    Int.ofNat 602865743381081549, Int.negSucc 1119727009693877897, Int.ofNat 867507281057548748, Int.negSucc 478192657214274238, Int.ofNat 27076632307499901, Int.ofNat 363890602207056129, Int.negSucc 575023053920885734, Int.ofNat 563662101264762910,
    Int.negSucc 395837742477836589, Int.ofNat 195811608731197196, Int.negSucc 58048215231949706, Int.ofNat 1722582227849858, Int.ofNat 5983039446896657, Int.negSucc 1254823678789575, Int.negSucc 781247402509782, Int.ofNat 292135991890894,
    Int.ofNat 113782779033071, Int.negSucc 50963739728383, Int.negSucc 17783776383663, Int.ofNat 2242405487517, Int.ofNat 5943311226052, Int.ofNat 201034497228, Int.negSucc 364874390040, Int.ofNat 1134718324161,
    Int.negSucc 3304109330696, Int.ofNat 1913930615729, Int.ofNat 238756568601, Int.negSucc 1201159081638, Int.ofNat 1799608173920, Int.negSucc 2333508640340, Int.ofNat 221522154581, Int.ofNat 2923119887218,
    Int.negSucc 1879771107359, Int.negSucc 755394417978, Int.ofNat 1301902081542, Int.negSucc 1008557254996, Int.negSucc 110977387608, Int.ofNat 1251750828048, Int.negSucc 434449444782, Int.negSucc 726210819219,
    Int.ofNat 403305774112, Int.ofNat 233566602851, Int.negSucc 219081052852, Int.negSucc 4036779660, Int.ofNat 87148731243, Int.negSucc 47989699103, Int.negSucc 25035757891, Int.ofNat 36915193558,
    Int.ofNat 1301626977, Int.negSucc 18746272199, Int.ofNat 6867109253, Int.ofNat 7662905073, Int.negSucc 8962225664, Int.negSucc 3562221592, Int.ofNat 7540462758, Int.ofNat 3995266087,
    Int.negSucc 3077557412, Int.negSucc 4799507991, Int.negSucc 2303566620, Int.ofNat 1495328327, Int.ofNat 2746191588, Int.ofNat 1603023342, Int.ofNat 344088702, Int.negSucc 355363511,
    Int.negSucc 494154343, Int.negSucc 350706918, Int.negSucc 194814611, Int.negSucc 88156583, Int.negSucc 34423709, Int.negSucc 12062818, Int.negSucc 3695441, Int.negSucc 1074007,
    Int.negSucc 274538, Int.negSucc 70371, Int.negSucc 16532, Int.negSucc 4217, Int.negSucc 1071, Int.negSucc 296, Int.negSucc 81, Int.negSucc 21
],
  [
    Int.ofNat 102920786659250401, Int.negSucc 248456045640812175, Int.ofNat 362579488952689483, Int.negSucc 507447084569936922, Int.ofNat 621534751501968548, Int.negSucc 644242651096983111, Int.ofNat 550539886916091423, Int.negSucc 373464053015877074,
    Int.ofNat 187000605496643834, Int.negSucc 56519719667390052, Int.negSucc 100923404171523, Int.ofNat 8101555146379767, Int.negSucc 1752790103877402, Int.negSucc 1416009592386803, Int.ofNat 685634510339064, Int.ofNat 210887489830466,
    Int.negSucc 183359804679713, Int.negSucc 27704110850149, Int.ofNat 37234004508556, Int.ofNat 4832624824581, Int.negSucc 2400556990365, Int.negSucc 4358198903676, Int.ofNat 543788366643, Int.ofNat 1036025941222,
    Int.negSucc 471872406887, Int.ofNat 2607805799541, Int.negSucc 2987484547165, Int.negSucc 450681100739, Int.ofNat 1505572396116, Int.negSucc 1571804757130, Int.ofNat 2356320032202, Int.negSucc 456083361887,
    Int.negSucc 2538778809168, Int.ofNat 3251532070427, Int.negSucc 34042010166, Int.negSucc 3852283369641, Int.ofNat 1835750896153, Int.ofNat 2702114881729, Int.negSucc 1900431905369, Int.negSucc 1321068785594,
    Int.ofNat 1179754547517, Int.ofNat 458656992678, Int.negSucc 534724822304, Int.negSucc 98321106152, Int.ofNat 189092523160, Int.ofNat 457040683, Int.negSucc 52500455779, Int.ofNat 8294641769,
    Int.ofNat 9912954199, Int.negSucc 1455128838, Int.ofNat 820881988, Int.negSucc 1597213813, Int.negSucc 3437073626, Int.negSucc 254163385, Int.ofNat 4319535747, Int.ofNat 4038725149,
    Int.negSucc 2816369468, Int.negSucc 5720944779, Int.negSucc 1447987213, Int.ofNat 2111303078, Int.ofNat 2512871654, Int.ofNat 1478124386, Int.ofNat 180511293, Int.negSucc 438254574,
    Int.negSucc 475017143, Int.negSucc 331893482, Int.negSucc 173005327, Int.negSucc 76024776, Int.negSucc 29281880, Int.negSucc 9712084, Int.negSucc 3037725, Int.negSucc 817251,
    Int.negSucc 219426, Int.negSucc 51661, Int.negSucc 13075, Int.negSucc 3154, Int.negSucc 859, Int.negSucc 233, Int.negSucc 64, Int.negSucc 17
],
  [
    Int.negSucc 318602587924571127, Int.ofNat 638949152273605443, Int.negSucc 636942691430998799, Int.ofNat 612645581680775552, Int.negSucc 545981773381065501, Int.ofNat 429978019434800718, Int.negSucc 282151608256722720, Int.ofNat 140519469612930858,
    Int.negSucc 41708734852453967, Int.negSucc 2427689412357649, Int.ofNat 8169181278693437, Int.negSucc 1476835702175627, Int.negSucc 2035544528104024, Int.ofNat 1060683764179550, Int.ofNat 331291118264566, Int.negSucc 396580782481951,
    Int.negSucc 8333699272278, Int.ofNat 102520115247429, Int.negSucc 6375767555466, Int.negSucc 23659306306398, Int.ofNat 1797046748057, Int.ofNat 2774483151150, Int.ofNat 2488874049793, Int.ofNat 666320151498,
    Int.negSucc 2984233700752, Int.ofNat 434661192584, Int.negSucc 596444225573, Int.ofNat 729534146592, Int.ofNat 1358277552558, Int.negSucc 2050393960960, Int.ofNat 200324049166, Int.ofNat 1552798635619,
    Int.negSucc 191483986857, Int.negSucc 556498208396, Int.negSucc 1153617919992, Int.ofNat 193533216219, Int.ofNat 1860004613970, Int.negSucc 278565890802, Int.negSucc 1518452996673, Int.ofNat 367690331293,
    Int.ofNat 834850832439, Int.negSucc 328164639778, Int.negSucc 338021053280, Int.ofNat 222470009539, Int.ofNat 103090969808, Int.negSucc 123451294329, Int.negSucc 21529433765, Int.ofNat 58592231529,
    Int.negSucc 847955889, Int.negSucc 24339587376, Int.ofNat 6887658644, Int.ofNat 8651698624, Int.negSucc 9143444609, Int.negSucc 2768922469, Int.ofNat 8965630146, Int.ofNat 2669024369,
    Int.negSucc 5293206762, Int.negSucc 4391765188, Int.negSucc 777377984, Int.ofNat 2156092479, Int.ofNat 2659707232, Int.ofNat 1179828000, Int.negSucc 3510512, Int.negSucc 461561323,
    Int.negSucc 477980796, Int.negSucc 299079136, Int.negSucc 151984314, Int.negSucc 64984374, Int.negSucc 23595989, Int.negSucc 7987247, Int.negSucc 2284152, Int.negSucc 650289,
    Int.negSucc 156635, Int.negSucc 40228, Int.negSucc 9292, Int.negSucc 2472, Int.negSucc 650, Int.negSucc 184, Int.negSucc 50, Int.negSucc 13
],
  [
    Int.ofNat 223884272856888966, Int.negSucc 436340753830543794, Int.ofNat 401101057942219007, Int.negSucc 340937136751012208, Int.ofNat 258934663573500268, Int.negSucc 166361368173190719, Int.ofNat 81805913439720443, Int.negSucc 23126487069613894,
    Int.negSucc 3237118859223836, Int.ofNat 5874869664693981, Int.negSucc 460935277808218, Int.negSucc 2260854422269820, Int.ofNat 1083469344035914, Int.ofNat 511029852717635, Int.negSucc 618008887894344, Int.ofNat 25933212325527,
    Int.ofNat 195156402605371, Int.negSucc 49929659696477, Int.negSucc 47227622289219, Int.ofNat 15465966668845, Int.ofNat 14332258770907, Int.negSucc 5101304296043, Int.negSucc 1103772370758, Int.negSucc 2030663211870,
    Int.negSucc 262321698609, Int.ofNat 4322480893668, Int.negSucc 3181188391478, Int.ofNat 223883172826, Int.ofNat 255820804547, Int.negSucc 2080640787657, Int.ofNat 4310808727883, Int.negSucc 829132848418,
    Int.negSucc 3925337949953, Int.ofNat 3432624553550, Int.ofNat 618897230171, Int.negSucc 3400801783579, Int.ofNat 1514954842420, Int.ofNat 2035626818050, Int.negSucc 1654073242584, Int.negSucc 840743928227,
    Int.ofNat 966988068160, Int.ofNat 230336327684, Int.negSucc 377964120619, Int.negSucc 23138831286, Int.ofNat 93395841825, Int.negSucc 13770142665, Int.negSucc 2855870187, Int.ofNat 5617461505,
    Int.negSucc 12429366097, Int.ofNat 4334967295, Int.ofNat 9349649962, Int.negSucc 7507260275, Int.negSucc 5852731026, Int.ofNat 4857897218, Int.ofNat 4998483067, Int.ofNat 697259014,
    Int.negSucc 3982630181, Int.negSucc 4858694658, Int.negSucc 156165017, Int.ofNat 2879194800, Int.ofNat 2282302257, Int.ofNat 951394576, Int.negSucc 125145151, Int.negSucc 534015461,
    Int.negSucc 441567574, Int.negSucc 271858612, Int.negSucc 130958065, Int.negSucc 52834558, Int.negSucc 19461223, Int.negSucc 5968881, Int.negSucc 1815746, Int.negSucc 454481,
    Int.negSucc 120846, Int.negSucc 27298, Int.negSucc 7127, Int.negSucc 1772, Int.negSucc 503, Int.negSucc 141, Int.negSucc 38, Int.negSucc 10
],
  [
    Int.negSucc 92384801089387823, Int.ofNat 176376360261090105, Int.negSucc 152308579124371615, Int.ofNat 116215826324252148, Int.negSucc 74702291606652804, Int.ofNat 36562599409978933, Int.negSucc 9876920212100557, Int.negSucc 2065359867369982,
    Int.ofNat 2729020128680787, Int.ofNat 458126542496105, Int.negSucc 1814881488218964, Int.ofNat 646453942023576, Int.ofNat 688120522293603, Int.negSucc 696009768384051, Int.ofNat 4844303728973, Int.ofNat 298269566629036,
    Int.negSucc 110098052387669, Int.negSucc 73597812355617, Int.ofNat 51839477687999, Int.ofNat 15798893543051, Int.negSucc 14794274486985, Int.negSucc 6410713154778, Int.ofNat 5036397613661, Int.ofNat 1627623398247,
    Int.ofNat 406039296365, Int.negSucc 1863951880469, Int.negSucc 2484923673479, Int.ofNat 2633490921315, Int.ofNat 363652550204, Int.negSucc 23201296316, Int.ofNat 151043010544, Int.negSucc 1932730648364,
    Int.ofNat 2334523227158, Int.ofNat 869555346580, Int.negSucc 4377663720596, Int.ofNat 1047613185730, Int.ofNat 4150714841192, Int.negSucc 1815575851640, Int.negSucc 2637453028007, Int.ofNat 1492011639841,
    Int.ofNat 1231135284320, Int.negSucc 873768886634, Int.negSucc 435059637896, Int.ofNat 413596379515, Int.ofNat 115288271556, Int.negSucc 169631853369, Int.negSucc 21741296687, Int.ofNat 63258078046,
    Int.ofNat 2115095096, Int.negSucc 22170540965, Int.ofNat 2301149870, Int.ofNat 6930853525, Int.negSucc 5814606962, Int.negSucc 1256137420, Int.ofNat 8315728758, Int.ofNat 872621568,
    Int.negSucc 6902875273, Int.negSucc 3442706031, Int.ofNat 1040401315, Int.ofNat 2607632609, Int.ofNat 2261474756, Int.ofNat 673776517, Int.negSucc 324483472, Int.negSucc 518960548,
    Int.negSucc 426156928, Int.negSucc 237044861, Int.negSucc 108556136, Int.negSucc 43798065, Int.negSucc 14547707, Int.negSucc 4752668, Int.negSucc 1250300, Int.negSucc 349238,
    Int.negSucc 78947, Int.negSucc 20580, Int.negSucc 4799, Int.negSucc 1349, Int.negSucc 374, Int.negSucc 106, Int.negSucc 29, Int.negSucc 7
],
  [
    Int.ofNat 25106407540373927, Int.negSucc 46862469260675114, Int.ofNat 37684643586496667, Int.negSucc 25141521280769703, Int.ofNat 12682886604027481, Int.negSucc 3578834285783773, Int.negSucc 568910591120359, Int.ofNat 683016342742492,
    Int.ofNat 558698279602138, Int.negSucc 882537543105203, Int.ofNat 42749684038827, Int.ofNat 713845535332624, Int.negSucc 546391069383793, Int.negSucc 91267542536652, Int.ofNat 357940093819179, Int.negSucc 133327260502329,
    Int.negSucc 108602066093854, Int.ofNat 97979718047741, Int.ofNat 12651471626420, Int.negSucc 37717902122881, Int.ofNat 1926012403644, Int.ofNat 9428068572252, Int.ofNat 3504283215622, Int.negSucc 5572747619212,
    Int.negSucc 2658257192156, Int.ofNat 3485460172239, Int.negSucc 589690890623, Int.ofNat 1430028387273, Int.negSucc 1160435292752, Int.negSucc 2539877866607, Int.ofNat 3905928266177, Int.ofNat 524733310249,
    Int.negSucc 3539614578101, Int.ofNat 608026087822, Int.ofNat 1509700429061, Int.negSucc 292642616695, Int.negSucc 156607949830, Int.negSucc 207116060517, Int.negSucc 137774173963, Int.ofNat 329333748196,
    Int.ofNat 4859995624, Int.negSucc 227287476645, Int.ofNat 106426299344, Int.ofNat 109258942716, Int.negSucc 115074169690, Int.negSucc 38933229577, Int.ofNat 78355997545, Int.ofNat 6121060218,
    Int.negSucc 42409484078, Int.ofNat 7556513012, Int.ofNat 19824442466, Int.negSucc 11750433300, Int.negSucc 8689702793, Int.ofNat 9801142451, Int.ofNat 5315120128, Int.negSucc 3616382175,
    Int.negSucc 4719414492, Int.negSucc 2911846257, Int.ofNat 1191741081, Int.ofNat 3234056516, Int.ofNat 1811510666, Int.ofNat 347958480, Int.negSucc 380236327, Int.negSucc 561095140,
    Int.negSucc 378163044, Int.negSucc 203257103, Int.negSucc 90643962, Int.negSucc 33004620, Int.negSucc 11626137, Int.negSucc 3243940, Int.negSucc 960680, Int.negSucc 221600,
    Int.negSucc 58866, Int.negSucc 13017, Int.negSucc 3583, Int.negSucc 949, Int.negSucc 277, Int.negSucc 80, Int.negSucc 20, Int.negSucc 5
]
]

private def c2_LL_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 4655733103497831, Int.ofNat 8440631490454818, Int.negSucc 6168051518852709, Int.ofNat 3371419524288832, Int.negSucc 1072754128624244, Int.negSucc 79719876065260, Int.ofNat 168927060554304, Int.ofNat 113560486233267,
    Int.negSucc 97239365808186, Int.negSucc 265121644005792, Int.ofNat 480472094820226, Int.negSucc 227084735406008, Int.negSucc 209838854387321, Int.ofNat 336034378401572, Int.negSucc 95913544576029, Int.negSucc 139731639751432,
    Int.ofNat 122825149436596, Int.ofNat 16448368400639, Int.negSucc 64095435452488, Int.ofNat 14359282027451, Int.ofNat 20892504082794, Int.negSucc 7461463627834, Int.negSucc 5731416330634, Int.negSucc 1734435874814,
    Int.ofNat 6949510041576, Int.negSucc 1206349470378, Int.negSucc 4092580871882, Int.ofNat 2460663502195, Int.negSucc 1722073455756, Int.ofNat 3135963124953, Int.ofNat 1362920047352, Int.negSucc 6213804635820,
    Int.ofNat 3128874929538, Int.ofNat 3498111684847, Int.negSucc 5624230077231, Int.ofNat 345396511446, Int.ofNat 4826360061581, Int.negSucc 1949720591605, Int.negSucc 2796335403768, Int.ofNat 1669979983255,
    Int.ofNat 1201736195815, Int.negSucc 904815158629, Int.negSucc 392771696675, Int.ofNat 365164078030, Int.ofNat 97552787977, Int.negSucc 115279915599, Int.negSucc 21465387352, Int.ofNat 28241402466,
    Int.ofNat 9436779692, Int.negSucc 5021443075, Int.negSucc 6785502886, Int.ofNat 159690021, Int.ofNat 1606871146, Int.ofNat 1494419820, Int.ofNat 4536007859, Int.negSucc 1329999175,
    Int.negSucc 6966567463, Int.negSucc 1918658206, Int.ofNat 2744027056, Int.ofNat 2689894081, Int.ofNat 1543638050, Int.ofNat 151222303, Int.negSucc 554076809, Int.negSucc 512334559,
    Int.negSucc 342837825, Int.negSucc 171352284, Int.negSucc 69533147, Int.negSucc 26517633, Int.negSucc 7915720, Int.negSucc 2499152, Int.negSucc 596766, Int.negSucc 164420,
    Int.negSucc 35234, Int.negSucc 9539, Int.negSucc 2356, Int.negSucc 699, Int.negSucc 205, Int.negSucc 55, Int.negSucc 15, Int.negSucc 3
],
  [
    Int.ofNat 518814042663399, Int.negSucc 883091711126244, Int.ofNat 502450127904754, Int.negSucc 98628521034624, Int.negSucc 144588843055219, Int.ofNat 180168897053532, Int.negSucc 122812037368105, Int.ofNat 112909552275333,
    Int.negSucc 159461052900357, Int.ofNat 129356698151880, Int.ofNat 46995155432229, Int.negSucc 229275485823700, Int.ofNat 210021794343714, Int.negSucc 437339196615, Int.negSucc 161077655027286, Int.ofNat 117138449840283,
    Int.ofNat 26809596974768, Int.negSucc 79131193004432, Int.ofNat 21070765281745, Int.ofNat 31860580075927, Int.negSucc 19306220486534, Int.negSucc 10021697890910, Int.ofNat 9151553756317, Int.ofNat 3411058724226,
    Int.negSucc 3543712189210, Int.negSucc 3522366930144, Int.ofNat 2308857674865, Int.ofNat 2799455970997, Int.negSucc 649659071342, Int.negSucc 1444767136916, Int.negSucc 1173998619203, Int.ofNat 2411730948585,
    Int.ofNat 861929855062, Int.negSucc 4387571917560, Int.ofNat 809045614783, Int.ofNat 4819051630597, Int.negSucc 1882798141480, Int.negSucc 3568164565115, Int.ofNat 1838087335866, Int.ofNat 1945316573170,
    Int.negSucc 1254846279866, Int.negSucc 822697446608, Int.ofNat 690359712749, Int.ofNat 279424027285, Int.negSucc 330116829380, Int.negSucc 78069314886, Int.ofNat 144832750476, Int.ofNat 16342418714,
    Int.negSucc 61093086071, Int.ofNat 2560398137, Int.ofNat 25266735508, Int.negSucc 10009224209, Int.negSucc 9872479611, Int.ofNat 11689506814, Int.ofNat 4727054587, Int.negSucc 7523348072,
    Int.negSucc 4658288386, Int.negSucc 87889083, Int.ofNat 2322391680, Int.ofNat 2952984215, Int.ofNat 1136634159, Int.negSucc 217120266, Int.negSucc 537856173, Int.negSucc 510259404,
    Int.negSucc 292631659, Int.negSucc 135542807, Int.negSucc 56246893, Int.negSucc 18139591, Int.negSucc 6126306, Int.negSucc 1530231, Int.negSucc 442740, Int.negSucc 94145,
    Int.negSucc 25453, Int.negSucc 5799, Int.negSucc 1712, Int.negSucc 495, Int.negSucc 143, Int.negSucc 41, Int.negSucc 10, Int.negSucc 2
],
  [
    Int.ofNat 2162348812651, Int.negSucc 20728970546576, Int.ofNat 55220904318889, Int.negSucc 77220110063772, Int.ofNat 67536948527312, Int.negSucc 35282990893305, Int.ofNat 4251378213770, Int.ofNat 19070323126439,
    Int.negSucc 52102949281694, Int.ofNat 98748965782986, Int.negSucc 112255944829544, Int.ofNat 41474036867908, Int.ofNat 80904394085274, Int.negSucc 137173551208359, Int.ofNat 64523770725373, Int.ofNat 54006046321045,
    Int.negSucc 86971104189764, Int.ofNat 22552941581597, Int.ofNat 36736138661555, Int.negSucc 26375339687135, Int.negSucc 11934872438644, Int.ofNat 17363594748181, Int.ofNat 3516542009022, Int.negSucc 12383498367660,
    Int.ofNat 2964949800624, Int.ofNat 3390073386064, Int.negSucc 498898406249, Int.ofNat 435839985513, Int.negSucc 4599511162919, Int.ofNat 3311086556819, Int.ofNat 4081861903646, Int.negSucc 6064155959010,
    Int.negSucc 544816590518, Int.ofNat 4486179647000, Int.negSucc 1440384196310, Int.negSucc 1671850179576, Int.ofNat 1402643362437, Int.ofNat 131206470073, Int.negSucc 731718779070, Int.ofNat 164209181628,
    Int.ofNat 250287984199, Int.negSucc 38768859892, Int.negSucc 50803322462, Int.negSucc 61133808597, Int.ofNat 2560446223, Int.ofNat 74163276543, Int.negSucc 4197988635, Int.negSucc 50982776289,
    Int.ofNat 12557484738, Int.ofNat 26732683018, Int.negSucc 15198520044, Int.negSucc 11515249690, Int.ofNat 10685765376, Int.ofNat 5393388784, Int.negSucc 2064772393, Int.negSucc 3631666068,
    Int.negSucc 4795401136, Int.ofNat 17229514, Int.ofNat 3748962728, Int.ofNat 2304026205, Int.ofNat 632815269, Int.negSucc 293642375, Int.negSucc 642099824, Int.negSucc 442811152,
    Int.negSucc 243062446, Int.negSucc 110535871, Int.negSucc 38994191, Int.negSucc 14122483, Int.negSucc 3720761, Int.negSucc 1139115, Int.negSucc 245127, Int.negSucc 67450,
    Int.negSucc 14294, Int.negSucc 4148, Int.negSucc 1144, Int.negSucc 346, Int.negSucc 105, Int.negSucc 26, Int.negSucc 7, Int.negSucc 1
],
  [
    Int.ofNat 8715075067434, Int.negSucc 17550641699444, Int.ofNat 18217400052756, Int.negSucc 22861785148540, Int.ofNat 29511068205571, Int.negSucc 35067377111113, Int.ofNat 34624219959754, Int.negSucc 29331209036393,
    Int.ofNat 17533598635547, Int.ofNat 5529690353351, Int.negSucc 42910664217578, Int.ofNat 72935983899229, Int.negSucc 58462606413525, Int.negSucc 7908104492385, Int.ofNat 72315385217673, Int.negSucc 68079675655845,
    Int.ofNat 2985645878318, Int.ofNat 47624016584416, Int.negSucc 32747974100085, Int.negSucc 10077481535605, Int.ofNat 21567321374986, Int.ofNat 815208608849, Int.negSucc 16017798372376, Int.ofNat 4772968734984,
    Int.ofNat 8305975253860, Int.negSucc 7005669710804, Int.ofNat 446664894148, Int.ofNat 185467994492, Int.ofNat 1753568461827, Int.ofNat 3778614793252, Int.negSucc 7773795089922, Int.ofNat 477177891100,
    Int.ofNat 7400231708115, Int.negSucc 5916910557123, Int.negSucc 2483523499504, Int.ofNat 7149098993506, Int.negSucc 1235119853115, Int.negSucc 5136083871417, Int.ofNat 2111437809382, Int.ofNat 2660605083781,
    Int.negSucc 1507018245884, Int.negSucc 1069169085459, Int.ofNat 758129661319, Int.ofNat 349589051842, Int.negSucc 306698325287, Int.negSucc 101495106687, Int.ofNat 108713454667, Int.ofNat 32237674264,
    Int.negSucc 38045428666, Int.negSucc 11757135008, Int.ofNat 15123259085, Int.ofNat 284813169, Int.negSucc 6096684852, Int.ofNat 7626996900, Int.ofNat 2459654834, Int.negSucc 8895270882,
    Int.negSucc 3467019716, Int.ofNat 2783833624, Int.ofNat 2905440662, Int.ofNat 2013785616, Int.ofNat 379500696, Int.negSucc 608570868, Int.negSucc 571194979, Int.negSucc 397158964,
    Int.negSucc 200083665, Int.negSucc 78521479, Int.negSucc 30569093, Int.negSucc 8562734, Int.negSucc 2785473, Int.negSucc 615281, Int.negSucc 175250, Int.negSucc 35305,
    Int.negSucc 10055, Int.negSucc 2564, Int.negSucc 800, Int.negSucc 249, Int.negSucc 67, Int.negSucc 19, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.ofNat 2419652297244, Int.negSucc 5289527824654, Int.ofNat 6167511783762, Int.negSucc 7904807750026, Int.ofNat 10641833928140, Int.negSucc 14765048777970, Int.ofNat 19936737524252, Int.negSucc 24379771834269,
    Int.ofNat 27371763301928, Int.negSucc 25366935460257, Int.ofNat 15095082756384, Int.ofNat 9506832384340, Int.negSucc 38435435584890, Int.ofNat 50073309126307, Int.negSucc 22682002753108, Int.negSucc 24909672205789,
    Int.ofNat 48063538421348, Int.negSucc 22534578071701, Int.negSucc 19767941065996, Int.ofNat 29188970387452, Int.negSucc 4737629885689, Int.negSucc 16760376005718, Int.ofNat 9297467753778, Int.ofNat 6998000533840,
    Int.negSucc 7527323021714, Int.negSucc 1769488901719, Int.ofNat 4963324616643, Int.ofNat 1436037387581, Int.negSucc 2690519850110, Int.negSucc 3393810163119, Int.ofNat 3168063013960, Int.ofNat 3122881019763,
    Int.negSucc 5474557933018, Int.negSucc 435989393764, Int.ofNat 6459057975646, Int.negSucc 1907624930300, Int.negSucc 5218693099661, Int.ofNat 2527422988384, Int.ofNat 3113215621109, Int.negSucc 1978643588718,
    Int.negSucc 1448692802050, Int.ofNat 1187810240686, Int.ofNat 547973362730, Int.negSucc 605470360234, Int.negSucc 173622437942, Int.ofNat 279663339599, Int.ofNat 43816366322, Int.negSucc 123268130123,
    Int.negSucc 1297118025, Int.ofNat 53122087058, Int.negSucc 13242561471, Int.negSucc 21502738572, Int.ofNat 15261711553, Int.ofNat 8594910994, Int.negSucc 8757952050, Int.negSucc 5258910159,
    Int.negSucc 707860609, Int.ofNat 1929776863, Int.ofNat 3570647946, Int.ofNat 1489100971, Int.negSucc 220176193, Int.negSucc 569199479, Int.negSucc 581464746, Int.negSucc 330421723,
    Int.negSucc 147775605, Int.negSucc 62027172, Int.negSucc 18638618, Int.negSucc 6455748, Int.negSucc 1478265, Int.negSucc 441163, Int.negSucc 86648, Int.negSucc 24486,
    Int.negSucc 5650, Int.negSucc 1785, Int.negSucc 557, Int.negSucc 161, Int.negSucc 48, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 4514826027837, Int.ofNat 9072765075327, Int.negSucc 7989937670393, Int.ofNat 6905176465253, Int.negSucc 4535246423537, Int.ofNat 1860622192282, Int.ofNat 2495834176381, Int.negSucc 7523348719190,
    Int.ofNat 13904605160633, Int.negSucc 19888522049257, Int.ofNat 24304549052728, Int.negSucc 22740070225731, Int.ofNat 10602424967660, Int.ofNat 11370107390562, Int.negSucc 30316761940723, Int.ofNat 26684113308003,
    Int.ofNat 1234968088489, Int.negSucc 28915888988491, Int.ofNat 26398747376457, Int.ofNat 2427253302319, Int.negSucc 24073313760786, Int.ofNat 16758460075906, Int.ofNat 4117893592010, Int.negSucc 10934298906216,
    Int.ofNat 2292715985742, Int.ofNat 2987333134207, Int.ofNat 2552000747049, Int.negSucc 5896450503265, Int.negSucc 1467928429091, Int.ofNat 8812397589536, Int.negSucc 4279174513509, Int.negSucc 5753812556121,
    Int.ofNat 6397789589611, Int.ofNat 1208238494091, Int.negSucc 4374617858399, Int.ofNat 1020259260044, Int.ofNat 1830736462420, Int.negSucc 1175324144833, Int.negSucc 530522825681, Int.ofNat 676988985382,
    Int.ofNat 175952424645, Int.negSucc 278610337500, Int.negSucc 129248122634, Int.ofNat 95776404105, Int.ofNat 107400305310, Int.negSucc 39359015770, Int.negSucc 70917656965, Int.ofNat 28160409559,
    Int.ofNat 36481840636, Int.negSucc 23734660125, Int.negSucc 13840024907, Int.ofNat 14519963672, Int.ofNat 4023714124, Int.negSucc 2185823825, Int.negSucc 1742185219, Int.negSucc 6133994458,
    Int.negSucc 1104804732, Int.ofNat 4459934810, Int.ofNat 2685219964, Int.ofNat 708808708, Int.negSucc 274619944, Int.negSucc 737924940, Int.negSucc 489576072, Int.negSucc 258953541,
    Int.negSucc 117686752, Int.negSucc 38366501, Int.negSucc 14163191, Int.negSucc 3386594, Int.negSucc 1066787, Int.negSucc 208770, Int.negSucc 59590, Int.negSucc 12432,
    Int.negSucc 3892, Int.negSucc 1180, Int.negSucc 365, Int.negSucc 116, Int.negSucc 27, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 8180892169069, Int.ofNat 16196718472887, Int.negSucc 16313784494935, Int.ofNat 16000006694190, Int.negSucc 15643044826820, Int.ofNat 14564340223505, Int.negSucc 12789393046058, Int.ofNat 9849289481298,
    Int.negSucc 5347983492564, Int.negSucc 444074695343, Int.ofNat 7866622402572, Int.negSucc 14683166068492, Int.ofNat 19265113505245, Int.negSucc 15428509539763, Int.ofNat 2252393324849, Int.ofNat 16213428360854,
    Int.negSucc 23815362662275, Int.ofNat 10758564799777, Int.ofNat 13990701408671, Int.negSucc 26726787218553, Int.ofNat 13015453627517, Int.ofNat 9528439999198, Int.negSucc 18012385272202, Int.ofNat 7060705911030,
    Int.ofNat 4306503146973, Int.negSucc 2041428951629, Int.negSucc 2316558948861, Int.negSucc 1143580660714, Int.ofNat 8810532561461, Int.negSucc 6721880526295, Int.negSucc 6881207253441, Int.ofNat 11633981540405,
    Int.negSucc 1798785025524, Int.negSucc 7871873644725, Int.ofNat 7406134147976, Int.ofNat 1782372649652, Int.negSucc 7285575094428, Int.ofNat 1441218974135, Int.ofNat 4574534779851, Int.negSucc 1818971196290,
    Int.negSucc 2153177531196, Int.ofNat 1158769665671, Int.ofNat 820212501394, Int.negSucc 549426428732, Int.negSucc 273071953550, Int.ofNat 222157073371, Int.ofNat 89311161271, Int.negSucc 87156126170,
    Int.negSucc 29788499966, Int.ofNat 37874214880, Int.ofNat 4195323253, Int.negSucc 17412723463, Int.ofNat 9070697515, Int.ofNat 7403516738, Int.negSucc 11039118586, Int.negSucc 4984293710,
    Int.ofNat 3530844001, Int.ofNat 3142661745, Int.ofNat 2223668365, Int.ofNat 469634884, Int.negSucc 748319700, Int.negSucc 629903068, Int.negSucc 419952232, Int.negSucc 207965897,
    Int.negSucc 74666091, Int.negSucc 29395672, Int.negSucc 7386717, Int.negSucc 2465207, Int.negSucc 488286, Int.negSucc 143340, Int.negSucc 27505, Int.negSucc 8426,
    Int.negSucc 2384, Int.negSucc 781, Int.negSucc 260, Int.negSucc 66, Int.negSucc 19, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 4286601103877, Int.ofNat 9484802877048, Int.negSucc 9446712947444, Int.ofNat 11173974455631, Int.negSucc 11728221239872, Int.ofNat 13782353781987, Int.negSucc 14132299470009, Int.ofNat 15294424167444,
    Int.negSucc 13882003377888, Int.ofNat 12070263122496, Int.negSucc 6919997104647, Int.ofNat 370184014385, Int.ofNat 8323596918078, Int.negSucc 16180097198503, Int.ofNat 18609176985819, Int.negSucc 12340573066612,
    Int.negSucc 4227500067554, Int.ofNat 18544795163033, Int.negSucc 20432131242953, Int.ofNat 4033962397199, Int.ofNat 14198320800007, Int.negSucc 16664458197468, Int.ofNat 3672607360250, Int.ofNat 9734773173799,
    Int.negSucc 6662629392641, Int.negSucc 2626516135004, Int.ofNat 3792455002616, Int.ofNat 3184075738164, Int.negSucc 7044835663961, Int.negSucc 2243495406981, Int.ofNat 10132116574591, Int.negSucc 3605719744361,
    Int.negSucc 6946534825811, Int.ofNat 8530940685364, Int.ofNat 1098543618967, Int.negSucc 8778373353020, Int.ofNat 2459890606231, Int.ofNat 6007024230129, Int.negSucc 2990213334830, Int.negSucc 3088013615959,
    Int.ofNat 2114838487978, Int.ofNat 1269551208344, Int.negSucc 1158648578895, Int.negSucc 434978548440, Int.ofNat 548752369801, Int.ofNat 124112859243, Int.negSucc 241712779802, Int.negSucc 20532493466,
    Int.ofNat 103260648629, Int.negSucc 13074734413, Int.negSucc 41408051752, Int.ofNat 19634034615, Int.ofNat 14765839214, Int.negSucc 11897141969, Int.negSucc 6199593737, Int.negSucc 83942738,
    Int.ofNat 1777893528, Int.ofNat 4049426319, Int.ofNat 1678714375, Int.negSucc 433632386, Int.negSucc 650210536, Int.negSucc 623888085, Int.negSucc 340056604, Int.negSucc 137292421,
    Int.negSucc 57689141, Int.negSucc 15338050, Int.negSucc 5430261, Int.negSucc 1099643, Int.negSucc 336773, Int.negSucc 61058, Int.negSucc 18307, Int.negSucc 4666,
    Int.negSucc 1590, Int.negSucc 548, Int.negSucc 152, Int.negSucc 46, Int.negSucc 9, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_4_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 2261419490702, Int.negSucc 4171580374130, Int.ofNat 3347576048794, Int.negSucc 1825679958796, Int.negSucc 337043023449, Int.ofNat 3088370608340, Int.negSucc 6615655455560, Int.ofNat 10213903285275,
    Int.negSucc 14253939052573, Int.ofNat 16996570616861, Int.negSucc 18891113183129, Int.ofNat 17226086027897, Int.negSucc 12860971945675, Int.ofNat 3628371806032, Int.ofNat 7371402618188, Int.negSucc 17795426931900,
    Int.ofNat 20815649414324, Int.negSucc 12877637158790, Int.negSucc 2259107681083, Int.ofNat 14332327140611, Int.negSucc 12026297068238, Int.negSucc 105867415441, Int.ofNat 8876498098597, Int.negSucc 4014845528405,
    Int.negSucc 7063808788274, Int.ofNat 8045929176528, Int.ofNat 2531795221159, Int.negSucc 11202849653293, Int.ofNat 5551511058448, Int.ofNat 7186437215474, Int.negSucc 9533174364755, Int.negSucc 293361814046,
    Int.ofNat 7847317246949, Int.negSucc 3485933856657, Int.negSucc 4322449821724, Int.ofNat 3699474794254, Int.ofNat 1743196173142, Int.negSucc 2544918244762, Int.negSucc 511693181659, Int.ofNat 1464987436214,
    Int.ofNat 85789252581, Int.negSucc 782623561163, Int.ofNat 21497906578, Int.ofNat 400366877648, Int.negSucc 41209306027, Int.negSucc 193784094514, Int.ofNat 43430943773, Int.ofNat 84478678905,
    Int.negSucc 38137654223, Int.negSucc 29079354127, Int.ofNat 24243045126, Int.ofNat 5915484862, Int.negSucc 6202335147, Int.negSucc 346986419, Int.negSucc 6148881139, Int.negSucc 1990183452,
    Int.ofNat 5467197918, Int.ofNat 3029819568, Int.ofNat 407295109, Int.negSucc 393109567, Int.negSucc 833669672, Int.negSucc 508867608, Int.negSucc 238197885, Int.negSucc 106963079,
    Int.negSucc 30337458, Int.negSucc 11392122, Int.negSucc 2373260, Int.negSucc 765430, Int.negSucc 134692, Int.negSucc 40044, Int.negSucc 8978, Int.negSucc 3111,
    Int.negSucc 1084, Int.negSucc 328, Int.negSucc 108, Int.negSucc 22, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 9434050206373, Int.negSucc 18745707864405, Int.ofNat 18796569064918, Int.negSucc 18436558637881, Int.ofNat 18024679296319, Int.negSucc 16712682976006, Int.ofNat 14927940506734, Int.negSucc 11563129050627,
    Int.ofNat 7353344719715, Int.negSucc 1233183884441, Int.negSucc 5328647029200, Int.ofNat 12652986412206, Int.negSucc 18221071150182, Int.ofNat 21077800347001, Int.negSucc 18733077846571, Int.ofNat 10581567208088,
    Int.ofNat 1292915692093, Int.negSucc 12723168363339, Int.ofNat 15873832659951, Int.negSucc 9778298790057, Int.negSucc 1575934353436, Int.ofNat 6827191288421, Int.negSucc 1259065222197, Int.negSucc 6401974549173,
    Int.ofNat 5939807660509, Int.ofNat 6082204014097, Int.negSucc 14647685688014, Int.ofNat 7208992925837, Int.ofNat 8368671786409, Int.negSucc 16125060953301, Int.ofNat 5551953313893, Int.ofNat 10217815851503,
    Int.negSucc 10742879961139, Int.ofNat 288866020579, Int.ofNat 6910371924795, Int.negSucc 5507167395009, Int.negSucc 1869743970954, Int.ofNat 5228985217313, Int.negSucc 531437757254, Int.negSucc 3109197864930,
    Int.ofNat 867775484205, Int.ofNat 1415237139536, Int.negSucc 548621928817, Int.negSucc 547675562816, Int.ofNat 258849646482, Int.ofNat 200626759435, Int.negSucc 113781006307, Int.negSucc 74077926721,
    Int.ofNat 55883133580, Int.ofNat 20752427969, Int.negSucc 29566495757, Int.ofNat 5613494807, Int.ofNat 13687955206, Int.negSucc 12824057203, Int.negSucc 7037785680, Int.ofNat 5392977846,
    Int.ofNat 3706435947, Int.ofNat 1904733204, Int.ofNat 319216598, Int.negSucc 965133146, Int.negSucc 682853504, Int.negSucc 389018936, Int.negSucc 187089696, Int.negSucc 57206431,
    Int.negSucc 22763555, Int.negSucc 4898518, Int.negSucc 1672320, Int.negSucc 291644, Int.negSucc 87668, Int.negSucc 17266, Int.negSucc 5920, Int.negSucc 2020,
    Int.negSucc 666, Int.negSucc 233, Int.negSucc 52, Int.negSucc 15, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2478405417713, Int.negSucc 4831932126249, Int.ofNat 6101088757593, Int.negSucc 7153604413684, Int.ofNat 9371039003581, Int.negSucc 11401251527216, Int.ofNat 13953380172588, Int.negSucc 16159973952908,
    Int.ofNat 17583203218235, Int.negSucc 18187403540043, Int.ofNat 16149464958090, Int.negSucc 12921241704842, Int.ofNat 5875174056067, Int.ofNat 1142200480739, Int.negSucc 9975587734006, Int.ofNat 14608666681159,
    Int.negSucc 15505638850047, Int.ofNat 9471763306988, Int.ofNat 456916626655, Int.negSucc 7557480001219, Int.ofNat 8731171447766, Int.negSucc 311665175165, Int.negSucc 5912956972393, Int.ofNat 4319451609885,
    Int.ofNat 5416523361014, Int.negSucc 13245828366359, Int.ofNat 5070958935611, Int.ofNat 9508483477279, Int.negSucc 16423846494633, Int.ofNat 6578952933549, Int.ofNat 12142969537473, Int.negSucc 14888328315769,
    Int.ofNat 1281729489026, Int.ofNat 10182804640093, Int.negSucc 9705821357973, Int.negSucc 2108107032544, Int.ofNat 9837245417634, Int.negSucc 2228135815844, Int.negSucc 6248493219126, Int.ofNat 2771341948404,
    Int.ofNat 2981358685765, Int.negSucc 1862578606908, Int.negSucc 1155837080846, Int.ofNat 967761451742, Int.ofNat 380293144990, Int.negSucc 442335133085, Int.negSucc 100637309101, Int.ofNat 191964322440,
    Int.ofNat 6193078788, Int.negSucc 78966399730, Int.ofNat 20626869823, Int.ofNat 28257043860, Int.negSucc 17113166365, Int.negSucc 9564218749, Int.ofNat 2760595608, Int.ofNat 2469615611,
    Int.ofNat 3980900299, Int.ofNat 1587750092, Int.negSucc 877067376, Int.negSucc 786964952, Int.negSucc 595751127, Int.negSucc 307905443, Int.negSucc 102923998, Int.negSucc 43346379,
    Int.negSucc 9667142, Int.negSucc 3500137, Int.negSucc 613131, Int.negSucc 190026, Int.negSucc 33537, Int.negSucc 11128, Int.negSucc 3567, Int.negSucc 1275,
    Int.negSucc 474, Int.negSucc 116, Int.negSucc 35, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6003000839015, Int.ofNat 11093395438390, Int.negSucc 11589728805961, Int.ofNat 10145799882098, Int.negSucc 10011766775804, Int.ofNat 7657235282180, Int.negSucc 6457130335514, Int.ofNat 2841451522415,
    Int.negSucc 336536909113, Int.negSucc 4169069171744, Int.ofNat 7176220496577, Int.negSucc 10547325242165, Int.ofNat 11535155635224, Int.negSucc 10302084408114, Int.ofNat 6591411939725, Int.ofNat 264971248017,
    Int.negSucc 6011423844590, Int.ofNat 10864549117915, Int.negSucc 8459563845723, Int.ofNat 1827848975389, Int.ofNat 7375035239904, Int.negSucc 11433039913501, Int.ofNat 4782215898525, Int.ofNat 6075420407620,
    Int.negSucc 13817285898783, Int.ofNat 7236758362967, Int.ofNat 7482741122920, Int.negSucc 14538161213270, Int.ofNat 7518507275919, Int.ofNat 8748036760572, Int.negSucc 14370442268879, Int.ofNat 2737637840036,
    Int.ofNat 9529763855099, Int.negSucc 9530958161217, Int.negSucc 1558004101758, Int.ofNat 9355843615886, Int.negSucc 2896379728039, Int.negSucc 5957948402515, Int.ofNat 3491401902867, Int.ofNat 2835399397934,
    Int.negSucc 2441029321134, Int.negSucc 1058413268646, Int.ofNat 1326552980681, Int.ofNat 300158558550, Int.negSucc 619774442180, Int.negSucc 38116822602, Int.ofNat 259269264642, Int.negSucc 33555914292,
    Int.negSucc 93430953306, Int.ofNat 36739907323, Int.ofNat 24683651166, Int.negSucc 16353047603, Int.negSucc 3548816243, Int.negSucc 2867696722, Int.negSucc 1833885225, Int.ofNat 6220625068,
    Int.ofNat 3272586416, Int.negSucc 380537523, Int.negSucc 689422616, Int.negSucc 850161554, Int.negSucc 474749585, Int.negSucc 176789889, Int.negSucc 78708826, Int.negSucc 18255473,
    Int.negSucc 7008270, Int.negSucc 1242073, Int.negSucc 403086, Int.negSucc 65845, Int.negSucc 20951, Int.negSucc 6021, Int.negSucc 2304, Int.negSucc 904,
    Int.negSucc 246, Int.negSucc 80, Int.negSucc 12, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2734447038672, Int.ofNat 5591553043083, Int.negSucc 5799854752563, Int.ofNat 6241268064369, Int.negSucc 6560261583287, Int.ofNat 7046500125251, Int.negSucc 6963216637788, Int.ofNat 6881472914104,
    Int.negSucc 5599455042288, Int.ofNat 4138898509009, Int.negSucc 1049114976862, Int.negSucc 1976119929424, Int.ofNat 5990013770073, Int.negSucc 8608212319974, Int.ofNat 9881294864138, Int.negSucc 7816782682895,
    Int.ofNat 2321550436814, Int.ofNat 5326161524902, Int.negSucc 12918502795222, Int.ofNat 15058748282036, Int.negSucc 9727774057452, Int.negSucc 2942012642890, Int.ofNat 15591889571323, Int.negSucc 18486162563843,
    Int.ofNat 8231344559623, Int.ofNat 9110083123675, Int.negSucc 18630235261618, Int.ofNat 11390130821123, Int.ofNat 5096863718512, Int.negSucc 14801737416589, Int.ofNat 8566258419980, Int.ofNat 5420068091189,
    Int.negSucc 10139113206543, Int.ofNat 2270923550161, Int.ofNat 5278956372786, Int.negSucc 4082485133316, Int.negSucc 1130199272441, Int.ofNat 2924052391723, Int.negSucc 502893865594, Int.negSucc 1515864972146,
    Int.ofNat 668294277428, Int.ofNat 661374491165, Int.negSucc 440571213492, Int.negSucc 254349697396, Int.ofNat 242459840630, Int.ofNat 76185392034, Int.negSucc 126183410031, Int.negSucc 1852294357,
    Int.ofNat 55403310487, Int.negSucc 20095640285, Int.negSucc 9743610064, Int.ofNat 16223390345, Int.negSucc 10798351465, Int.negSucc 9240161912, Int.ofNat 7840377916, Int.ofNat 4796310630,
    Int.ofNat 720478571, Int.negSucc 203916807, Int.negSucc 1118727282, Int.negSucc 680856018, Int.negSucc 290006807, Int.negSucc 136366958, Int.negSucc 33031638, Int.negSucc 13423735,
    Int.negSucc 2414126, Int.negSucc 828960, Int.negSucc 129529, Int.negSucc 39861, Int.negSucc 9850, Int.negSucc 3947, Int.negSucc 1619, Int.negSucc 490,
    Int.negSucc 171, Int.negSucc 30, Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 984931114416, Int.ofNat 1895145361484, Int.negSucc 2586659718970, Int.ofNat 3075998968406, Int.negSucc 4418203646994, Int.ofNat 5356453803112, Int.negSucc 7206561338006, Int.ofNat 8183506849107,
    Int.negSucc 9879903123073, Int.ofNat 9870357050905, Int.negSucc 9942218823022, Int.ofNat 7368193642958, Int.negSucc 4075885548835, Int.negSucc 1758608865482, Int.ofNat 7998451236916, Int.negSucc 13770000640235,
    Int.ofNat 17207287283765, Int.negSucc 14731801085794, Int.ofNat 7543122923444, Int.ofNat 5750079093271, Int.negSucc 17506278151577, Int.ofNat 22952400047494, Int.negSucc 16520829706938, Int.negSucc 1425176378189,
    Int.ofNat 17971472559984, Int.negSucc 24126557617136, Int.ofNat 11952145867987, Int.ofNat 9099294791100, Int.negSucc 19506596922003, Int.ofNat 13973546358221, Int.ofNat 3545001775001, Int.negSucc 15023997855493,
    Int.ofNat 8128460059343, Int.ofNat 3194318411206, Int.negSucc 7519017291817, Int.ofNat 5025556573947, Int.ofNat 2655259288361, Int.negSucc 6129753388405, Int.ofNat 373945687742, Int.ofNat 4038535660116,
    Int.negSucc 1080444535173, Int.negSucc 1977487327440, Int.ofNat 820022019013, Int.ofNat 806069418739, Int.negSucc 463978463195, Int.negSucc 286315523097, Int.ofNat 238195598414, Int.ofNat 77192813747,
    Int.negSucc 115586303128, Int.ofNat 1985862579, Int.ofNat 48510832258, Int.negSucc 19312171603, Int.negSucc 17321782923, Int.ofNat 7848083393, Int.ofNat 5000296731, Int.ofNat 2553769716,
    Int.ofNat 878779160, Int.negSucc 1331839124, Int.negSucc 896753433, Int.negSucc 454331631, Int.negSucc 225529804, Int.negSucc 57355593, Int.negSucc 24613311, Int.negSucc 4493636,
    Int.negSucc 1642585, Int.negSucc 251895, Int.negSucc 76600, Int.negSucc 15917, Int.negSucc 6449, Int.negSucc 2716, Int.negSucc 920, Int.negSucc 344,
    Int.negSucc 66, Int.negSucc 19, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5999752846900, Int.negSucc 12650059815041, Int.ofNat 11681033051627, Int.negSucc 11848031778702, Int.ofNat 10384902959157, Int.negSucc 9558821836058, Int.ofNat 7178857144513, Int.negSucc 4657538194517,
    Int.ofNat 1013410811221, Int.ofNat 3542773482809, Int.negSucc 7947715664877, Int.ofNat 13385313402985, Int.negSucc 16138159195706, Int.ofNat 18794057761419, Int.negSucc 15738112507442, Int.ofNat 11028321329872,
    Int.negSucc 521818176304, Int.negSucc 10336686393426, Int.ofNat 19814157536420, Int.negSucc 23880974274312, Int.ofNat 16655993516712, Int.negSucc 3365815874547, Int.negSucc 15424125761222, Int.ofNat 25363753904217,
    Int.negSucc 20888364049371, Int.ofNat 4239700866442, Int.ofNat 17605623842473, Int.negSucc 23474384858662, Int.ofNat 12087935937699, Int.ofNat 7049360497822, Int.negSucc 20147104880615, Int.ofNat 11325533290400,
    Int.ofNat 5684771382751, Int.negSucc 12064548231139, Int.ofNat 7810413987208, Int.ofNat 4024404622456, Int.negSucc 10723026780355, Int.ofNat 1703907052378, Int.ofNat 7487480839824, Int.negSucc 3026940383709,
    Int.negSucc 3734671111465, Int.ofNat 2240805339489, Int.ofNat 1465534731371, Int.negSucc 1227194883281, Int.negSucc 455315702911, Int.ofNat 571314183204, Int.ofNat 86156181690, Int.negSucc 234103481807,
    Int.ofNat 20292433744, Int.ofNat 79228755617, Int.negSucc 26737335124, Int.negSucc 20100945915, Int.ofNat 5422533271, Int.ofNat 2174399158, Int.ofNat 5083146854, Int.ofNat 2719842174,
    Int.negSucc 1378114281, Int.negSucc 1058308818, Int.negSucc 679536704, Int.negSucc 356140829, Int.negSucc 95718492, Int.negSucc 43246756, Int.negSucc 8008996, Int.negSucc 3125340,
    Int.negSucc 478075, Int.negSucc 147389, Int.negSucc 25939, Int.negSucc 10149, Int.negSucc 4268, Int.negSucc 1628, Int.negSucc 653, Int.negSucc 139,
    Int.negSucc 43, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3841572178071, Int.negSucc 7006223411633, Int.ofNat 8895837537012, Int.negSucc 9322455472270, Int.ofNat 12341192708991, Int.negSucc 13530511356042, Int.ofNat 17167577908964, Int.negSucc 18274968658545,
    Int.ofNat 21187414479349, Int.negSucc 20593491295963, Int.ofNat 20462198075285, Int.negSucc 16142914032948, Int.ofNat 10729004489870, Int.negSucc 2200657613242, Int.negSucc 7600484182291, Int.ofNat 16021730918800,
    Int.negSucc 23027197346733, Int.ofNat 22096849479915, Int.negSucc 16655108480067, Int.ofNat 2622100875327, Int.ofNat 11991699129806, Int.negSucc 22666232014471, Int.ofNat 23951754862995, Int.negSucc 10649306909675,
    Int.negSucc 6678998783586, Int.ofNat 21734723730949, Int.negSucc 21545743622552, Int.ofNat 5004805909117, Int.ofNat 12170729070610, Int.negSucc 20078982654522, Int.ofNat 9612702361793, Int.ofNat 9042311013873,
    Int.negSucc 14413539270580, Int.ofNat 6249958522981, Int.ofNat 6126942947238, Int.negSucc 11357245168954, Int.ofNat 1573528362434, Int.ofNat 8621444799812, Int.negSucc 3983381048205, Int.negSucc 4414738588104,
    Int.ofNat 3193807697909, Int.ofNat 1672824376555, Int.negSucc 1790093878537, Int.negSucc 441977882923, Int.ofNat 805774414202, Int.ofNat 28477955681, Int.negSucc 295659519041, Int.ofNat 55238268654,
    Int.ofNat 78014255435, Int.negSucc 33322268917, Int.negSucc 8006756772, Int.ofNat 416923386, Int.negSucc 5638382329, Int.ofNat 8027810084, Int.ofNat 5325452803, Int.negSucc 1109790685,
    Int.negSucc 1056908849, Int.negSucc 969710408, Int.negSucc 537023019, Int.negSucc 153748073, Int.negSucc 72900698, Int.negSucc 13678152, Int.negSucc 5702103, Int.negSucc 877128,
    Int.negSucc 280431, Int.negSucc 43254, Int.negSucc 15617, Int.negSucc 6285, Int.negSucc 2710, Int.negSucc 1167, Int.negSucc 279, Int.negSucc 92,
    Int.negSucc 9, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 12824565417289, Int.ofNat 25821784122776, Int.negSucc 25231770647613, Int.ofNat 24771620269207, Int.negSucc 23442168382840, Int.ofNat 21621942877986, Int.negSucc 18809516781695, Int.ofNat 14634769682689,
    Int.negSucc 9601867510564, Int.ofNat 2553333747797, Int.ofNat 4433080446976, Int.negSucc 13011311387228, Int.ofNat 19307433417684, Int.negSucc 24990222994630, Int.ofNat 25425828376801, Int.negSucc 22255562606440,
    Int.ofNat 13138827077947, Int.negSucc 480034641351, Int.negSucc 12430739054096, Int.ofNat 22673903256496, Int.negSucc 23556336708690, Int.ofNat 16176545920845, Int.negSucc 546750015808, Int.negSucc 14918508044598,
    Int.ofNat 21415917394386, Int.negSucc 15997987920978, Int.negSucc 399019602626, Int.ofNat 14653962428608, Int.negSucc 16642697865571, Int.ofNat 6044198530798, Int.ofNat 8981541478374, Int.negSucc 13376753662783,
    Int.ofNat 4237156842886, Int.ofNat 6665843975252, Int.negSucc 8684101704425, Int.ofNat 887804966126, Int.ofNat 6248249964134, Int.negSucc 3580166275169, Int.negSucc 2743414636329, Int.ofNat 2970632153955,
    Int.ofNat 680242676500, Int.negSucc 1621186388995, Int.ofNat 69801134548, Int.ofNat 657204110788, Int.negSucc 197537903865, Int.negSucc 177772655804, Int.ofNat 130863858489, Int.ofNat 1627916325,
    Int.negSucc 43043589757, Int.ofNat 30525954707, Int.negSucc 6237889908, Int.negSucc 20057018048, Int.ofNat 10845543860, Int.ofNat 8428644508, Int.negSucc 363960647, Int.negSucc 736818256,
    Int.negSucc 1318922877, Int.negSucc 773155143, Int.negSucc 237997007, Int.negSucc 118035533, Int.negSucc 22411507, Int.negSucc 9974517, Int.negSucc 1546755, Int.negSucc 521368,
    Int.negSucc 73908, Int.negSucc 23939, Int.negSucc 8696, Int.negSucc 4236, Int.negSucc 1964, Int.negSucc 530, Int.negSucc 186, Int.negSucc 21,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2250452289538, Int.ofNat 4675614246369, Int.negSucc 6262543257184, Int.ofNat 8197069112107, Int.negSucc 11376993554879, Int.ofNat 14822535697310, Int.negSucc 18995787251476, Int.ofNat 23068083901229,
    Int.negSucc 26727690320611, Int.ofNat 29440036269819, Int.negSucc 29930195193106, Int.ofNat 28331696254618, Int.negSucc 22802953994611, Int.ofNat 14816113410963, Int.negSucc 3270464439994, Int.negSucc 8579214331251,
    Int.ofNat 19615031129102, Int.negSucc 26149979704950, Int.ofNat 25580759915523, Int.negSucc 18024381618922, Int.ofNat 3550890416686, Int.ofNat 11035122040648, Int.negSucc 21181485778588, Int.ofNat 21191451349530,
    Int.negSucc 9987526756586, Int.negSucc 4663398124446, Int.ofNat 16059547010295, Int.negSucc 15514178484904, Int.ofNat 3878653390420, Int.ofNat 7438561970629, Int.negSucc 11757697741740, Int.ofNat 5442922420532,
    Int.ofNat 5085173623296, Int.negSucc 6728526578159, Int.ofNat 1477593990073, Int.ofNat 1955502130756, Int.negSucc 2844480379272, Int.ofNat 1380323150752, Int.ofNat 1644641968044, Int.negSucc 1994455902517,
    Int.negSucc 443684164495, Int.ofNat 1396727856801, Int.negSucc 114769360083, Int.negSucc 720473144097, Int.ofNat 242529384715, Int.ofNat 284103464922, Int.negSucc 194214407374, Int.negSucc 64083183899,
    Int.ofNat 105867344342, Int.negSucc 12497881706, Int.negSucc 41647448626, Int.ofNat 12820143513, Int.ofNat 11406942953, Int.ofNat 1000006343, Int.ofNat 94999297, Int.negSucc 1707395766,
    Int.negSucc 1062470057, Int.negSucc 355440774, Int.negSucc 183772764, Int.negSucc 35277247, Int.negSucc 16739165, Int.negSucc 2614413, Int.negSucc 938785, Int.negSucc 127861,
    Int.negSucc 37231, Int.negSucc 11374, Int.negSucc 6204, Int.negSucc 3104, Int.negSucc 957, Int.negSucc 358, Int.negSucc 44, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16873870633598, Int.negSucc 32817602795101, Int.ofNat 33513803133818, Int.negSucc 32219117619723, Int.ofNat 32182484073282, Int.negSucc 29816461385121, Int.ofNat 27978226691923, Int.negSucc 23486508155022,
    Int.ofNat 18578470608195, Int.negSucc 11235947038097, Int.ofNat 2806717745105, Int.ofNat 6462364037996, Int.negSucc 16400281140645, Int.ofNat 23667997411134, Int.negSucc 29666096451307, Int.ofNat 28826036582599,
    Int.negSucc 24651192384640, Int.ofNat 13071396228513, Int.ofNat 557970870215, Int.negSucc 14253776894141, Int.ofNat 24214724355441, Int.negSucc 23601170189514, Int.ofNat 16466878060923, Int.negSucc 609818631451,
    Int.negSucc 13297586227739, Int.ofNat 18773632381079, Int.negSucc 15647236059257, Int.ofNat 1183894629037, Int.ofNat 9988324052334, Int.negSucc 12414191571289, Int.ofNat 8021899491763, Int.ofNat 3951076953496,
    Int.negSucc 8777454150252, Int.ofNat 3789276879536, Int.negSucc 618936076075, Int.negSucc 3397731671652, Int.ofNat 6275614433609, Int.ofNat 252538000765, Int.negSucc 6046904402797, Int.ofNat 1451126088659,
    Int.ofNat 3641581363539, Int.negSucc 1533884611937, Int.negSucc 1637778825269, Int.ofNat 1025481863412, Int.ofNat 553691783399, Int.negSucc 537150038334, Int.negSucc 107036216741, Int.ofNat 223324872341,
    Int.negSucc 15693773155, Int.negSucc 69370397108, Int.ofNat 13257615986, Int.ofNat 13293404188, Int.ofNat 3053504644, Int.ofNat 1643227041, Int.negSucc 2099822279, Int.negSucc 1392991124,
    Int.negSucc 512646915, Int.negSucc 275417586, Int.negSucc 53415058, Int.negSucc 26975970, Int.negSucc 4232576, Int.negSucc 1628088, Int.negSucc 219905, Int.negSucc 59348,
    Int.negSucc 14282, Int.negSucc 8487, Int.negSucc 4592, Int.negSucc 1641, Int.negSucc 654, Int.negSucc 90, Int.negSucc 27, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20555492213, Int.negSucc 1245271203556, Int.ofNat 1808651382315, Int.negSucc 4898385213955, Int.ofNat 7025328723374, Int.negSucc 11929141367312, Int.ofNat 15117453538057, Int.negSucc 21155261281460,
    Int.ofNat 24175985921532, Int.negSucc 29491961402944, Int.ofNat 30093568226452, Int.negSucc 31521364866018, Int.ofNat 27046303652289, Int.negSucc 21477789312142, Int.ofNat 11241523477429, Int.ofNat 863019849340,
    Int.negSucc 12199755930271, Int.ofNat 23429415018445, Int.negSucc 26094723372123, Int.ofNat 25378590532774, Int.negSucc 14082903059033, Int.ofNat 212330600677, Int.ofNat 13154878981789, Int.negSucc 22836784211403,
    Int.ofNat 18520376960176, Int.negSucc 9384273769022, Int.negSucc 5725536258309, Int.ofNat 16750556280212, Int.negSucc 13518272900141, Int.ofNat 6269776353781, Int.ofNat 6166075337018, Int.negSucc 13465730576051,
    Int.ofNat 5751366786848, Int.ofNat 1302755194315, Int.negSucc 5812759303167, Int.ofNat 9183978426247, Int.ofNat 165758239433, Int.negSucc 10226333670050, Int.ofNat 3210175244293, Int.ofNat 6506346716124,
    Int.negSucc 3303960207101, Int.negSucc 2940630819454, Int.ofNat 2112510471363, Int.ofNat 960900990186, Int.negSucc 1021101781471, Int.negSucc 180992071476, Int.ofNat 380091083321, Int.negSucc 13448191395,
    Int.negSucc 100515904770, Int.ofNat 11741842455, Int.ofNat 12925242527, Int.ofNat 5755929778, Int.ofNat 4083586216, Int.negSucc 2447569384, Int.negSucc 1741444686, Int.negSucc 714638928,
    Int.negSucc 397716847, Int.negSucc 77890114, Int.negSucc 41791103, Int.negSucc 6566266, Int.negSucc 2711654, Int.negSucc 369766, Int.negSucc 96674, Int.negSucc 17713,
    Int.negSucc 10799, Int.negSucc 6333, Int.negSucc 2666, Int.negSucc 1136, Int.negSucc 176, Int.negSucc 56, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15256877758061, Int.ofNat 29014778577238, Int.negSucc 30438438299130, Int.ofNat 28831955133160, Int.negSucc 29674729649723, Int.ofNat 27450415628247, Int.negSucc 26676990816949, Int.ofNat 23010439176533,
    Int.negSucc 19306791573313, Int.ofNat 13536619356355, Int.negSucc 6118471590407, Int.negSucc 1278437377704, Int.ofNat 11196679650211, Int.negSucc 17479945369360, Int.ofNat 25427945807820, Int.negSucc 25842479229805,
    Int.ofNat 25444038074917, Int.negSucc 16997200877024, Int.ofNat 6035654461652, Int.ofNat 6190534969090, Int.negSucc 18873948983977, Int.ofNat 21739774857625, Int.negSucc 21099192691221, Int.ofNat 9111051959746,
    Int.ofNat 5025520861299, Int.negSucc 14521144786569, Int.ofNat 19999098592234, Int.negSucc 10138804411020, Int.negSucc 2116354012901, Int.ofNat 10952681150347, Int.negSucc 15582686525529, Int.ofNat 4494950014834,
    Int.ofNat 7004042851585, Int.negSucc 8698897098780, Int.ofNat 8040615868939, Int.ofNat 2023700557234, Int.negSucc 12798855748344, Int.ofNat 3830975647880, Int.ofNat 9280454447344, Int.negSucc 4864775144368,
    Int.negSucc 4463056203869, Int.ofNat 3310158410516, Int.ofNat 1490042267892, Int.negSucc 1597555317753, Int.negSucc 288927118084, Int.ofNat 564365923128, Int.negSucc 4662321888, Int.negSucc 131300565544,
    Int.ofNat 8354003599, Int.ofNat 9232269431, Int.ofNat 8933176561, Int.ofNat 7513788482, Int.negSucc 2695865843, Int.negSucc 2074497248, Int.negSucc 963557980, Int.negSucc 553911795,
    Int.negSucc 109491481, Int.negSucc 62301964, Int.negSucc 9772032, Int.negSucc 4333018, Int.negSucc 600851, Int.negSucc 158680, Int.negSucc 22623, Int.negSucc 12718,
    Int.negSucc 8088, Int.negSucc 4104, Int.negSucc 1872, Int.negSucc 330, Int.negSucc 111, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 798448298478, Int.negSucc 194542019045, Int.ofNat 275720923029, Int.ofNat 2591958574532, Int.negSucc 3658125277597, Int.ofNat 8013697721689, Int.negSucc 9888529918803, Int.ofNat 15303144680219,
    Int.negSucc 17186144081591, Int.ofNat 22309431950915, Int.negSucc 22696924128506, Int.ofNat 25042491129802, Int.negSucc 22048509376858, Int.ofNat 18838947459605, Int.negSucc 11697250306416, Int.ofNat 2437663263131,
    Int.ofNat 6113309535324, Int.negSucc 16533698859178, Int.ofNat 19773048247187, Int.negSucc 22079060111683, Int.ofNat 14989222189610, Int.negSucc 4950015769320, Int.negSucc 6139625303897, Int.ofNat 17400664010808,
    Int.negSucc 17177976986059, Int.ofNat 13096956463268, Int.negSucc 959147234059, Int.negSucc 12046181428333, Int.ofNat 13730635460521, Int.negSucc 11200077847298, Int.negSucc 560781566632, Int.ofNat 12493909144788,
    Int.negSucc 9593999809091, Int.ofNat 3038593250859, Int.ofNat 5077621197647, Int.negSucc 12460049613812, Int.ofNat 2765744173602, Int.ofNat 11072111261367, Int.negSucc 5612753242249, Int.negSucc 5895457164751,
    Int.ofNat 4332559993332, Int.ofNat 2079341926945, Int.negSucc 2180389822231, Int.negSucc 424542849055, Int.ofNat 757124434014, Int.ofNat 9899852886, Int.negSucc 158003858447, Int.ofNat 3751000702,
    Int.ofNat 1606652747, Int.ofNat 12290776072, Int.ofNat 11907585429, Int.negSucc 2795648310, Int.negSucc 2353303749, Int.negSucc 1257310373, Int.negSucc 744721997, Int.negSucc 148496311,
    Int.negSucc 89461149, Int.negSucc 13968983, Int.negSucc 6643407, Int.negSucc 937440, Int.negSucc 257853, Int.negSucc 30916, Int.negSucc 13787, Int.negSucc 9462,
    Int.negSucc 5969, Int.negSucc 2924, Int.negSucc 594, Int.negSucc 209, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10428927555348, Int.negSucc 19604523621825, Int.ofNat 20838593166770, Int.negSucc 19577172953516, Int.ofNat 20426775581254, Int.negSucc 18859326904505, Int.ofNat 18595627408944, Int.negSucc 16212590307814,
    Int.ofNat 13887241252338, Int.negSucc 10244600928732, Int.ofNat 5204947075111, Int.negSucc 508652102226, Int.negSucc 6607460585263, Int.ofNat 10775791719897, Int.negSucc 17057386449877, Int.ofNat 17740510912042,
    Int.negSucc 18576966034456, Int.ofNat 13541009740983, Int.negSucc 6451726767722, Int.negSucc 1805578111977, Int.ofNat 11810279822805, Int.negSucc 15039770891748, Int.ofNat 16709881149878, Int.negSucc 9608674070461,
    Int.negSucc 553949064446, Int.ofNat 8613255027488, Int.negSucc 15615649152655, Int.ofNat 10664262972129, Int.negSucc 1852621990449, Int.negSucc 6556619302842, Int.ofNat 13622534243331, Int.negSucc 7036520835502,
    Int.negSucc 3309548457030, Int.ofNat 7559254355688, Int.negSucc 9133809070024, Int.ofNat 318219068190, Int.ofNat 11197734468304, Int.negSucc 5186578606599, Int.negSucc 6873429642988, Int.ofNat 4893414125216,
    Int.ofNat 2629549593333, Int.negSucc 2664293518318, Int.negSucc 572238437975, Int.ofNat 935833015166, Int.ofNat 27757259717, Int.negSucc 178206162274, Int.negSucc 958325480, Int.negSucc 9759953015,
    Int.ofNat 15463960420, Int.ofNat 17085509194, Int.negSucc 2717785537, Int.negSucc 2541109369, Int.negSucc 1588459703, Int.negSucc 967456605, Int.negSucc 194439461, Int.negSucc 123831871,
    Int.negSucc 19204634, Int.negSucc 9780026, Int.negSucc 1400559, Int.negSucc 408583, Int.negSucc 45490, Int.negSucc 13719, Int.negSucc 9962, Int.negSucc 8178,
    Int.negSucc 4326, Int.negSucc 1024, Int.negSucc 380, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 548224391765, Int.ofNat 111220105479, Int.negSucc 310961826446, Int.negSucc 1558696358028, Int.ofNat 2035020793695, Int.negSucc 4818428906259, Int.ofNat 5779321484977, Int.negSucc 9236850116576,
    Int.ofNat 10242064033913, Int.negSucc 13575742719634, Int.ofNat 13788870673339, Int.negSucc 15485563936155, Int.ofNat 13819442269929, Int.negSucc 12101542105351, Int.ofNat 8015068909894, Int.negSucc 2350890178442,
    Int.negSucc 2787535234956, Int.ofNat 9671321406913, Int.negSucc 12081233376528, Int.ofNat 14338132914531, Int.negSucc 10669402721472, Int.ofNat 4707908170035, Int.ofNat 2252993951130, Int.negSucc 10430481216223,
    Int.ofNat 11556566402545, Int.negSucc 10178580645516, Int.ofNat 2918536885576, Int.ofNat 6617056237812, Int.negSucc 9431477983597, Int.ofNat 9379570196923, Int.negSucc 1957089937447, Int.negSucc 7766461361089,
    Int.ofNat 7870962133120, Int.negSucc 4097370557069, Int.negSucc 2464175020467, Int.ofNat 9522649736065, Int.negSucc 3662215982221, Int.negSucc 7110369816883, Int.ofNat 4811848037570, Int.ofNat 3029621942521,
    Int.negSucc 2951491573789, Int.negSucc 710497036448, Int.ofNat 1078678571014, Int.ofNat 45565223487, Int.negSucc 191550640383, Int.negSucc 4517536186, Int.negSucc 23706909585, Int.ofNat 18092251004,
    Int.ofNat 22713465499, Int.negSucc 2465617073, Int.negSucc 2612440507, Int.negSucc 1943658359, Int.negSucc 1215467128, Int.negSucc 245940969, Int.negSucc 165346612, Int.negSucc 25420802,
    Int.negSucc 13837179, Int.negSucc 2003244, Int.negSucc 624848, Int.negSucc 69881, Int.negSucc 12638, Int.negSucc 9124, Int.negSucc 10506, Int.negSucc 6045,
    Int.negSucc 1694, Int.negSucc 659, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 5742654880452, Int.ofNat 10796500611674, Int.negSucc 11467065990194, Int.ofNat 10774166692912, Int.negSucc 11223620018998, Int.ofNat 10376708778601, Int.negSucc 10206823050683, Int.ofNat 8941606512268,
    Int.negSucc 7633479000206, Int.ofNat 5710282744006, Int.negSucc 2897121934746, Int.ofNat 397928457341, Int.ofNat 3598362322181, Int.negSucc 5885425745311, Int.ofNat 9496057704218, Int.negSucc 10026176341279,
    Int.ofNat 10668061241138, Int.negSucc 8141308924740, Int.ofNat 4227483175171, Int.ofNat 312358864531, Int.negSucc 6274801397682, Int.ofNat 8549024978699, Int.negSucc 10072965062544, Int.ofNat 6630348553377,
    Int.negSucc 776517475866, Int.negSucc 4223371221428, Int.ofNat 9264850161741, Int.negSucc 7434848389025, Int.ofNat 2499774103330, Int.ofNat 2917398256241, Int.negSucc 8434411353484, Int.ofNat 5695947183577,
    Int.ofNat 688218170598, Int.negSucc 4362452406814, Int.ofNat 6551590268323, Int.negSucc 1540323926031, Int.negSucc 6513146933793, Int.ofNat 4085888652027, Int.ofNat 3190374378598, Int.negSucc 2978417615659,
    Int.negSucc 817397388785, Int.ofNat 1168000289800, Int.ofNat 60292505358, Int.negSucc 199608258336, Int.negSucc 5903119343, Int.negSucc 38204938099, Int.ofNat 19894752401, Int.ofNat 28333681398,
    Int.negSucc 2081031943, Int.negSucc 2561380123, Int.negSucc 2303890366, Int.negSucc 1478119104, Int.negSucc 300645403, Int.negSucc 213098279, Int.negSucc 32427405, Int.negSucc 18833453,
    Int.negSucc 2746094, Int.negSucc 916924, Int.negSucc 107430, Int.negSucc 11295, Int.negSucc 6701, Int.negSucc 12563, Int.negSucc 7951, Int.negSucc 2689,
    Int.negSucc 1099, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 99580955370, Int.ofNat 306694840186, Int.negSucc 191560810752, Int.ofNat 1132838790369, Int.negSucc 1355986435934, Int.ofNat 2739955804549, Int.negSucc 3208094540679, Int.ofNat 4907713481793,
    Int.negSucc 5407489890408, Int.ofNat 7021517161190, Int.negSucc 7147033514907, Int.ofNat 7923907795587, Int.negSucc 7138438365698, Int.ofNat 6193469435411, Int.negSucc 4198803902214, Int.ofNat 1252676242171,
    Int.ofNat 1350162759548, Int.negSucc 4953667579387, Int.ofNat 6347290938891, Int.negSucc 7618967356445, Int.ofNat 6003417018513, Int.negSucc 2912965638528, Int.negSucc 688002114446, Int.ofNat 5273544168962,
    Int.negSucc 6363793897706, Int.ofNat 5996083663284, Int.negSucc 2478745594400, Int.negSucc 2938228083382, Int.ofNat 5123898883417, Int.negSucc 5759097637185, Int.ofNat 2178899219911, Int.ofNat 3613773496248,
    Int.negSucc 4657083639924, Int.ofNat 3208064816658, Int.ofNat 475956195632, Int.negSucc 5223943893527, Int.ofNat 2899220216774, Int.ofNat 3072806345033, Int.negSucc 2733978881849, Int.negSucc 876124462612,
    Int.ofNat 1192420731403, Int.ofNat 70178695979, Int.negSucc 204842481748, Int.negSucc 4638401751, Int.negSucc 50745005364, Int.ofNat 20720673236, Int.ofNat 33423823677, Int.negSucc 1640381386,
    Int.negSucc 2406052748, Int.negSucc 2645699666, Int.negSucc 1741373021, Int.negSucc 355314666, Int.negSucc 265221531, Int.negSucc 39893303, Int.negSucc 24680442, Int.negSucc 3613906,
    Int.negSucc 1287774, Int.negSucc 160140, Int.negSucc 11106, Int.negSucc 2865, Int.negSucc 13815, Int.negSucc 9791, Int.negSucc 4101, Int.negSucc 1759,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2676070587204, Int.negSucc 5097821368114, Int.ofNat 5327044532093, Int.negSucc 5054529582474, Int.ofNat 5166901194989, Int.negSucc 4808367659216, Int.ofNat 4626731984513, Int.negSucc 4062126617527,
    Int.ofNat 3360840870675, Int.negSucc 2480633434152, Int.ofNat 1110641199976, Int.ofNat 50718751684, Int.negSucc 1921192461428, Int.ofNat 3009929434374, Int.negSucc 4647397152159, Int.ofNat 4954573087032,
    Int.negSucc 5166924957145, Int.ofNat 4054082353307, Int.negSucc 2103793743294, Int.negSucc 48004180133, Int.ofNat 2996481392582, Int.negSucc 4266671999117, Int.ofNat 5095532426989, Int.negSucc 3674624615133,
    Int.ofNat 770992305390, Int.ofNat 1793379133994, Int.negSucc 4587432854294, Int.ofNat 4174995257734, Int.negSucc 1867706409908, Int.negSucc 913700071133, Int.ofNat 4163732681500, Int.negSucc 3469085372917,
    Int.ofNat 425096800891, Int.ofNat 1794511762023, Int.negSucc 3567404332401, Int.ofNat 1556336503715, Int.ofNat 2700022438428, Int.negSucc 2263693752024, Int.negSucc 878615500952, Int.ofNat 1147987374827,
    Int.ofNat 75066080366, Int.negSucc 209142493378, Int.negSucc 925762878, Int.negSucc 58928711125, Int.ofNat 20559669245, Int.ofNat 37472581763, Int.negSucc 1239418551, Int.negSucc 2187098962,
    Int.negSucc 2943404676, Int.negSucc 1988949161, Int.negSucc 406090859, Int.negSucc 318915423, Int.negSucc 47361973, Int.negSucc 31160518, Int.negSucc 4573892, Int.negSucc 1730110,
    Int.negSucc 227590, Int.negSucc 13923, Int.ofNat 1672, Int.negSucc 13655, Int.negSucc 11197, Int.negSucc 6006, Int.negSucc 2703, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 148926923283, Int.negSucc 507047659372, Int.ofNat 467981061873, Int.negSucc 859527768489, Int.ofNat 970903166898, Int.negSucc 1537287805692, Int.ofNat 1758129071187, Int.negSucc 2432715086152,
    Int.ofNat 2667734496335, Int.negSucc 3269825640646, Int.ofNat 3339580287058, Int.negSucc 3549340814401, Int.ofNat 3216826830295, Int.negSucc 2674302910582, Int.ofNat 1800933049502, Int.negSucc 420141795732,
    Int.negSucc 750779442950, Int.ofNat 2356809928996, Int.negSucc 3043749477103, Int.ofNat 3560178531776, Int.negSucc 2925998146732, Int.ofNat 1455227966007, Int.ofNat 185247205604, Int.negSucc 2377434686838,
    Int.ofNat 3089768862096, Int.negSucc 3021080681506, Int.ofNat 1567269092948, Int.ofNat 1046521463238, Int.negSucc 2353216363823, Int.ofNat 2953100496754, Int.negSucc 1584802236386, Int.negSucc 1227666762084,
    Int.ofNat 2171860530372, Int.negSucc 1929382846400, Int.ofNat 373718898866, Int.ofNat 2148821733622, Int.negSucc 1658151695847, Int.negSucc 826513827627, Int.ofNat 1038828264773, Int.ofNat 76042150155,
    Int.negSucc 212654187477, Int.ofNat 4439094142, Int.negSucc 61088291424, Int.ofNat 19513972822, Int.ofNat 40056264995, Int.negSucc 970349150, Int.negSucc 1959580502, Int.negSucc 3172078906,
    Int.negSucc 2203936051, Int.negSucc 448912602, Int.negSucc 370635514, Int.negSucc 54294786, Int.negSucc 37921973, Int.negSucc 5575762, Int.negSucc 2225003, Int.negSucc 306383,
    Int.negSucc 21516, Int.ofNat 5719, Int.negSucc 11545, Int.negSucc 11721, Int.negSucc 8454, Int.negSucc 3991, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1112092610487, Int.ofNat 2172556269875, Int.negSucc 2199578135514, Int.ofNat 2125402242999, Int.negSucc 2092189103671, Int.ofNat 1967076382868, Int.negSucc 1806644565857, Int.ofNat 1581316670294,
    Int.negSucc 1213339000991, Int.ofNat 844379178039, Int.negSucc 227295404573, Int.negSucc 267517385169, Int.ofNat 1042651155766, Int.negSucc 1512584271538, Int.ofNat 2132400097008, Int.negSucc 2277674853220,
    Int.ofNat 2263126983189, Int.negSucc 1803589374771, Int.ofNat 885172819989, Int.ofNat 51394095184, Int.negSucc 1353263715777, Int.ofNat 1982081439851, Int.negSucc 2339681164968, Int.ofNat 1823867627624,
    Int.negSucc 521415039873, Int.negSucc 656873376797, Int.ofNat 2005812283052, Int.negSucc 2068738580668, Int.ofNat 1154157729872, Int.ofNat 67178496824, Int.negSucc 1696717754269, Int.ofNat 1759744905814,
    Int.negSucc 624723156197, Int.negSucc 425942946166, Int.ofNat 1525298138787, Int.negSucc 1028937939530, Int.negSucc 729716903959, Int.ofNat 877328116654, Int.ofNat 74666542511, Int.negSucc 213519829349,
    Int.ofNat 10319522722, Int.negSucc 56738651218, Int.ofNat 17750040470, Int.ofNat 40901779407, Int.negSucc 897445622, Int.negSucc 1779946995, Int.negSucc 3310862611, Int.negSucc 2370615809,
    Int.negSucc 480032638, Int.negSucc 416448670, Int.negSucc 60137023, Int.negSucc 44498438, Int.negSucc 6554067, Int.negSucc 2742625, Int.negSucc 390453, Int.negSucc 34873,
    Int.ofNat 7868, Int.negSucc 7178, Int.negSucc 10930, Int.negSucc 11438, Int.negSucc 5662, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 200012161681, Int.ofNat 475236591125, Int.negSucc 468444166704, Int.ofNat 612285354046, Int.negSucc 667652851530, Int.ofNat 869866588577, Int.negSucc 969683185976, Int.ofNat 1195581379621,
    Int.negSucc 1298189437025, Int.ofNat 1470660085957, Int.negSucc 1499981372598, Int.ofNat 1495436234383, Int.negSucc 1353384947419, Int.ofNat 1045992607838, Int.negSucc 675600581950, Int.ofNat 59491824191,
    Int.ofNat 442032302267, Int.negSucc 1098028859299, Int.ofNat 1412602707653, Int.negSucc 1580487545331, Int.ofNat 1347397299016, Int.negSucc 684786445120, Int.negSucc 20059791971, Int.ofNat 985459383527,
    Int.negSucc 1395593666598, Int.ofNat 1420381398385, Int.negSucc 898846971126, Int.negSucc 227701886414, Int.ofNat 917511921212, Int.negSucc 1338674741341, Int.ofNat 961423650494, Int.ofNat 189296285541,
    Int.negSucc 772945415053, Int.ofNat 934375187580, Int.negSucc 479283052921, Int.negSucc 603453591747, Int.ofNat 683195395313, Int.ofNat 72205207403, Int.negSucc 208685528778, Int.ofNat 15552459843,
    Int.negSucc 46712013249, Int.ofNat 15453323515, Int.ofNat 39925531005, Int.negSucc 1038971304, Int.negSucc 1691602204, Int.negSucc 3346026511, Int.negSucc 2476239625, Int.negSucc 496553214,
    Int.negSucc 452505879, Int.negSucc 64394208, Int.negSucc 50355176, Int.negSucc 7433305, Int.negSucc 3245059, Int.negSucc 472232, Int.negSucc 53575, Int.ofNat 6942,
    Int.negSucc 643, Int.negSucc 8519, Int.negSucc 14877, Int.negSucc 7720, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 446939969353, Int.negSucc 898936099604, Int.ofNat 875157062402, Int.negSucc 861701257099, Int.ofNat 806548115459, Int.negSucc 763074063104, Int.ofNat 653703149192, Int.negSucc 561143832483,
    Int.ofNat 373248472936, Int.negSucc 216390369720, Int.negSucc 54918683956, Int.ofNat 265081716306, Int.negSucc 571493977762, Int.ofNat 769988308886, Int.negSucc 982347061544, Int.ofNat 1044849445505,
    Int.negSucc 983452003733, Int.ofNat 792085274124, Int.negSucc 372779939733, Int.negSucc 31740871673, Int.ofNat 584431159993, Int.negSucc 893093506191, Int.ofNat 1048721932247, Int.negSucc 890727088558,
    Int.ofNat 352887051041, Int.ofNat 162509458412, Int.negSucc 778919147767, Int.ofNat 943683408274, Int.negSucc 661581876392, Int.ofNat 201446622124, Int.ofNat 525957119621, Int.negSucc 743837796589,
    Int.ofNat 454115659810, Int.negSucc 78810545530, Int.negSucc 464903102474, Int.ofNat 480719151003, Int.ofNat 69206704237, Int.negSucc 195391845673, Int.ofNat 19220123802, Int.negSucc 32931168181,
    Int.ofNat 12803108207, Int.ofNat 37243199868, Int.negSucc 1361568739, Int.negSucc 1713416690, Int.negSucc 3273186941, Int.negSucc 2512497454, Int.negSucc 496877126, Int.negSucc 475557648,
    Int.negSucc 66702368, Int.negSucc 54958005, Int.negSucc 8136130, Int.negSucc 3690655, Int.negSucc 544263, Int.negSucc 75520, Int.ofNat 2478, Int.ofNat 7486,
    Int.negSucc 4440, Int.negSucc 18607, Int.negSucc 10122, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 159617357341, Int.negSucc 343719332817, Int.ofNat 346912218518, Int.negSucc 397212025405, Int.ofNat 425873038624, Int.negSucc 494592591484, Int.ofNat 540331039827, Int.negSucc 609907379054,
    Int.ofNat 653582567630, Int.negSucc 691092759528, Int.ofNat 699575764184, Int.negSucc 657962512636, Int.ofNat 590351043048, Int.negSucc 427932500056, Int.ofNat 261463643790, Int.ofNat 11895166978,
    Int.negSucc 237065343843, Int.ofNat 506689717981, Int.negSucc 659889590284, Int.ofNat 719483406111, Int.negSucc 643933847408, Int.ofNat 364367276754, Int.negSucc 62915703311, Int.negSucc 353325461168,
    Int.ofNat 590049507542, Int.negSucc 652522906555, Int.ofNat 508942579397, Int.negSucc 75877837672, Int.negSucc 258460421302, Int.ofNat 518313992018, Int.negSucc 501172639953, Int.ofNat 122272939709,
    Int.ofNat 149458034237, Int.negSucc 330112906801, Int.ofNat 294254348536, Int.ofNat 65523964514, Int.negSucc 172623481805, Int.ofNat 20813549717, Int.negSucc 17898821925, Int.ofNat 9969823042,
    Int.ofNat 33150233762, Int.negSucc 1789207312, Int.negSucc 1834810982, Int.negSucc 3098191874, Int.negSucc 2476479635, Int.negSucc 480975724, Int.negSucc 483420850, Int.negSucc 66877366,
    Int.negSucc 57853244, Int.negSucc 8594177, Int.negSucc 4039164, Int.negSucc 600640, Int.negSucc 97198, Int.negSucc 4957, Int.ofNat 16178, Int.ofNat 1016,
    Int.negSucc 22384, Int.negSucc 12763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 199021916777, Int.ofNat 406010574605, Int.negSucc 386239988557, Int.ofNat 382035039904, Int.negSucc 345988635196, Int.ofNat 324577232099, Int.negSucc 264352647511, Int.ofNat 218003912346,
    Int.negSucc 126397586524, Int.ofNat 49823739585, Int.ofNat 71173751463, Int.negSucc 171399067199, Int.ofNat 298289804264, Int.negSucc 392623808957, Int.ofNat 472051510254, Int.negSucc 506161484277,
    Int.ofNat 469130063374, Int.negSucc 390005123694, Int.ofNat 207596828724, Int.negSucc 24323657548, Int.negSucc 214559831703, Int.ofNat 380703041840, Int.negSucc 469456821269, Int.ofNat 449351689475,
    Int.negSucc 256332488302, Int.ofNat 42437303459, Int.ofNat 229898649791, Int.negSucc 376850522755, Int.ofNat 340124482137, Int.negSucc 214539755186, Int.negSucc 63038901694, Int.ofNat 226327699874,
    Int.negSucc 211671987445, Int.ofNat 143082966534, Int.ofNat 60659677455, Int.negSucc 141835392524, Int.ofNat 20272949113, Int.negSucc 4070794617, Int.ofNat 7123722390, Int.ofNat 28076826856,
    Int.negSucc 2223811174, Int.negSucc 2018967120, Int.negSucc 2836441136, Int.negSucc 2371008083, Int.negSucc 450406309, Int.negSucc 475309055, Int.negSucc 64934761, Int.negSucc 58741811,
    Int.negSucc 8759648, Int.negSucc 4256883, Int.negSucc 637731, Int.negSucc 114529, Int.negSucc 13781, Int.ofNat 24100, Int.ofNat 7207, Int.negSucc 25901,
    Int.negSucc 15479, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98342683401, Int.ofNat 202887574150, Int.negSucc 209423260248, Int.ofNat 227223024122, Int.negSucc 245324866232, Int.ofNat 270802403684, Int.negSucc 296041979483, Int.ofNat 320854628593,
    Int.negSucc 343690868801, Int.ofNat 353435642600, Int.negSucc 358109288772, Int.ofNat 333459126774, Int.negSucc 300985386267, Int.ofNat 225872173760, Int.negSucc 145168742798, Int.ofNat 24540474873,
    Int.ofNat 88615777464, Int.negSucc 209163639147, Int.ofNat 299005946542, Int.negSucc 338023923206, Int.ofNat 330605460272, Int.negSucc 231482502719, Int.ofNat 107532040643, Int.ofNat 66573674480,
    Int.negSucc 204976261553, Int.ofNat 271325531275, Int.negSucc 269853307235, Int.ofNat 137268232347, Int.ofNat 49355048, Int.negSucc 131898522590, Int.ofNat 200643944422, Int.negSucc 117376756400,
    Int.ofNat 37472529206, Int.ofNat 54202127736, Int.negSucc 106652652376, Int.ofNat 17926225630, Int.ofNat 6693223784, Int.ofNat 4439045824, Int.ofNat 22524474887, Int.negSucc 2570802329,
    Int.negSucc 2213079385, Int.negSucc 2510721457, Int.negSucc 2204302802, Int.negSucc 408066796, Int.negSucc 451960375, Int.negSucc 61079456, Int.negSucc 57530185, Int.negSucc 8614684,
    Int.negSucc 4321210, Int.negSucc 654041, Int.negSucc 124002, Int.negSucc 21786, Int.ofNat 29900, Int.ofNat 13227, Int.negSucc 28834, Int.negSucc 18058,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110523084586, Int.negSucc 222710289837, Int.ofNat 215056674003, Int.negSucc 210155573362, Int.ofNat 194822272483, Int.negSucc 180610611346, Int.ofNat 154297907979, Int.negSucc 126837609513,
    Int.ofNat 86448672476, Int.negSucc 43045563996, Int.negSucc 10770966590, Int.ofNat 67238348556, Int.negSucc 125116309199, Int.ofNat 181081698379, Int.negSucc 221520080613, Int.ofNat 251321075147,
    Int.negSucc 245667105037, Int.ofNat 221580376100, Int.negSucc 154409002219, Int.ofNat 72058021577, Int.ofNat 29067155397, Int.negSucc 125058106830, Int.ofNat 184154311993, Int.negSucc 214398379232,
    Int.ofNat 168385643169, Int.negSucc 97050686118, Int.negSucc 7051339672, Int.ofNat 101697749240, Int.negSucc 126589996756, Int.ofNat 128122774203, Int.negSucc 49960196156, Int.negSucc 22549242437,
    Int.ofNat 46139821956, Int.negSucc 71737244633, Int.ofNat 14362031863, Int.ofNat 13451419958, Int.ofNat 2083385507, Int.ofNat 16994220063, Int.negSucc 2761527012, Int.negSucc 2362337288,
    Int.negSucc 2147954859, Int.negSucc 1989032954, Int.negSucc 357739608, Int.negSucc 415534133, Int.negSucc 55670541, Int.negSucc 54345939, Int.negSucc 8175447, Int.negSucc 4224088,
    Int.negSucc 649521, Int.negSucc 123743, Int.negSucc 26825, Int.ofNat 32515, Int.ofNat 18087, Int.negSucc 30883, Int.negSucc 20270, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43225811055, Int.negSucc 85274700482, Int.ofNat 93476146600, Int.negSucc 98996884200, Int.ofNat 113515046531, Int.negSucc 124242558030, Int.ofNat 142795779881, Int.negSucc 155369234955,
    Int.ofNat 173123246413, Int.negSucc 181504581706, Int.ofNat 190396107343, Int.negSucc 186056939245, Int.ofNat 175907151881, Int.negSucc 150709753233, Int.ofNat 113994752971, Int.negSucc 66931502750,
    Int.ofNat 7502125602, Int.ofNat 47067999848, Int.negSucc 106262317822, Int.ofNat 137913381747, Int.negSucc 159968245099, Int.ofNat 141036781389, Int.negSucc 102881701118, Int.ofNat 43167194689,
    Int.ofNat 29173168433, Int.negSucc 71641851852, Int.ofNat 109458984334, Int.negSucc 87248325637, Int.ofNat 53466406656, Int.negSucc 7779668514, Int.negSucc 45342363499, Int.ofNat 36947701829,
    Int.negSucc 41364332489, Int.ofNat 10274581003, Int.ofNat 16214951835, Int.ofNat 193444332, Int.ofNat 11918847798, Int.negSucc 2766252247, Int.negSucc 2423358244, Int.negSucc 1775495242,
    Int.negSucc 1740875626, Int.negSucc 303527482, Int.negSucc 369293294, Int.negSucc 49169608, Int.negSucc 49514547, Int.negSucc 7489263, Int.negSucc 3973772, Int.negSucc 624896,
    Int.negSucc 114077, Int.negSucc 27518, Int.ofNat 31440, Int.ofNat 20931, Int.negSucc 31826, Int.negSucc 21891, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 69430396680, Int.ofNat 137241994880, Int.negSucc 137028955899, Int.ofNat 132910042269, Int.negSucc 130285615378, Int.ofNat 121815205052, Int.negSucc 115158203094, Int.ofNat 99731356903,
    Int.negSucc 87018917823, Int.ofNat 62386488542, Int.negSucc 42557450395, Int.ofNat 8904644401, Int.ofNat 16022637139, Int.negSucc 53354031746, Int.ofNat 76330601243, Int.negSucc 105261668561,
    Int.ofNat 114864039441, Int.negSucc 119598558187, Int.ofNat 106268400315, Int.negSucc 77688572596, Int.ofNat 44827185241, Int.ofNat 5649797643, Int.negSucc 35745212432, Int.ofNat 73972815527,
    Int.negSucc 74931847547, Int.ofNat 69054707715, Int.negSucc 43012219865, Int.ofNat 1436224396, Int.ofNat 13821394260, Int.negSucc 43692487416, Int.ofNat 27455926514, Int.negSucc 18300845825,
    Int.ofNat 6313733948, Int.ofNat 15736092108, Int.negSucc 1151882402, Int.ofNat 7611313216, Int.negSucc 2595211204, Int.negSucc 2373331261, Int.negSucc 1417692457, Int.negSucc 1476769205,
    Int.negSucc 249302719, Int.negSucc 317133547, Int.negSucc 42081220, Int.negSucc 43503901, Int.negSucc 6625471, Int.negSucc 3594355, Int.negSucc 581474, Int.negSucc 97398,
    Int.negSucc 23724, Int.ofNat 26857, Int.ofNat 21253, Int.negSucc 31558, Int.negSucc 22750, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4158803915, Int.ofNat 3086624691, Int.negSucc 12289560655, Int.ofNat 11051514891, Int.negSucc 23954581591, Int.ofNat 26489529265, Int.negSucc 42211075403, Int.ofNat 47741148059,
    Int.negSucc 64164833370, Int.ofNat 70852345769, Int.negSucc 84032970490, Int.ofNat 88667389119, Int.negSucc 92927672398, Int.ofNat 91472296275, Int.negSucc 81155373673, Int.ofNat 70827298027,
    Int.negSucc 44271520142, Int.ofNat 26847460906, Int.ofNat 8810186935, Int.negSucc 25060064226, Int.ofNat 52926905298, Int.negSucc 57100164877, Int.ofNat 59183305710, Int.negSucc 48427834137,
    Int.ofNat 22444324103, Int.negSucc 9506003195, Int.negSucc 22430262593, Int.ofNat 20885520125, Int.negSucc 30458872572, Int.ofNat 18593927644, Int.negSucc 3354302120, Int.ofNat 2969155040,
    Int.ofNat 13158682682, Int.negSucc 1947648175, Int.ofNat 4238568607, Int.negSucc 2289352590, Int.negSucc 2212860666, Int.negSucc 1093344399, Int.negSucc 1213097030, Int.negSucc 198273915,
    Int.negSucc 263050819, Int.negSucc 34893812, Int.negSucc 36850135, Int.negSucc 5662818, Int.negSucc 3122727, Int.negSucc 521499, Int.negSucc 77374, Int.negSucc 16577,
    Int.ofNat 19593, Int.ofNat 19019, Int.negSucc 30109, Int.negSucc 22750, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 36420216043, Int.negSucc 72181072250, Int.ofNat 73323995167, Int.negSucc 72471944802, Int.ofNat 74138032285, Int.negSucc 71787410133, Int.ofNat 73400512069, Int.negSucc 67721794871,
    Int.ofNat 68196210702, Int.negSucc 57230946233, Int.ofNat 55315456408, Int.negSucc 37885996572, Int.ofNat 32880169993, Int.negSucc 10042981223, Int.ofNat 2757914820, Int.ofNat 20775093247,
    Int.negSucc 27493100782, Int.ofNat 43447544682, Int.negSucc 45781720664, Int.ofNat 45748074576, Int.negSucc 42063392801, Int.ofNat 24198807761, Int.negSucc 18138411443, Int.negSucc 7580999020,
    Int.ofNat 8920137301, Int.negSucc 24894207734, Int.ofNat 19361627449, Int.negSucc 15402459086, Int.ofNat 11128448617, Int.ofNat 4382466401, Int.ofNat 509065152, Int.ofNat 9659938334,
    Int.negSucc 2260016817, Int.ofNat 1824000257, Int.negSucc 1905374524, Int.negSucc 1962659849, Int.negSucc 814403461, Int.negSucc 964058233, Int.negSucc 152730752, Int.negSucc 210647661,
    Int.negSucc 28028923, Int.negSucc 30081035, Int.negSucc 4677100, Int.negSucc 2603175, Int.negSucc 448699, Int.negSucc 57832, Int.negSucc 8077, Int.ofNat 10910,
    Int.ofNat 14672, Int.negSucc 27640, Int.negSucc 21891, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12587668282, Int.ofNat 31133875225, Int.negSucc 22419280468, Int.ofNat 25881117458, Int.negSucc 14125077762, Int.ofNat 15284733570, Int.negSucc 438061755, Int.negSucc 416662073,
    Int.ofNat 17689407606, Int.negSucc 19885261603, Int.ofNat 37626067057, Int.negSucc 39835877577, Int.ofNat 54442674144, Int.negSucc 54745791826, Int.ofNat 61441910604, Int.negSucc 58077057485,
    Int.ofNat 52794560144, Int.negSucc 45636053293, Int.ofNat 28157904885, Int.negSucc 20007861007, Int.negSucc 3473069801, Int.ofNat 7678228241, Int.negSucc 25893560816, Int.ofNat 23101187383,
    Int.negSucc 26676293164, Int.ofNat 20122150900, Int.negSucc 9819838623, Int.ofNat 7217353177, Int.ofNat 5992497178, Int.negSucc 1769348357, Int.ofNat 7654035700, Int.negSucc 3015891840,
    Int.ofNat 1483619411, Int.negSucc 1788944142, Int.negSucc 1225523362, Int.negSucc 645813661, Int.negSucc 653571856, Int.negSucc 118424195, Int.negSucc 151294373, Int.negSucc 21090262,
    Int.negSucc 22713320, Int.negSucc 3577409, Int.negSucc 2040117, Int.negSucc 376468, Int.negSucc 44716, Int.ofNat 5699, Int.negSucc 6373, Int.ofNat 24498,
    Int.negSucc 24412, Int.negSucc 20270, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r1_e0_M : List (List Int) := c2_LL_4_r1_e0_p0 ++ c2_LL_4_r1_e0_p1 ++ c2_LL_4_r1_e0_p2 ++ c2_LL_4_r1_e0_p3 ++ c2_LL_4_r1_e0_p4 ++ c2_LL_4_r1_e0_p5 ++ c2_LL_4_r1_e0_p6
private def c2_LL_4_r1_e0 : List (List Int) × Nat := (c2_LL_4_r1_e0_M, 24784400821181208)
private def c2_LL_4_r1 : List (List (List Int) × Nat) := [c2_LL_4_r1_e0]

private def c2_LL_4_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 641669724399979910, Int.negSucc 798401951767425372, Int.negSucc 300257691731338838, Int.ofNat 1248649758814350765, Int.negSucc 1493546027078205247, Int.ofNat 1056163380319349577, Int.negSucc 377857262324477086, Int.negSucc 107798605265751733,
    Int.ofNat 257619627136209490, Int.negSucc 186374734283236493, Int.ofNat 69075608602320099, Int.ofNat 136131959485936, Int.negSucc 17235795896759733, Int.ofNat 11746158066081115, Int.negSucc 4591332069563549, Int.ofNat 1194226001375811,
    Int.negSucc 215063726919126, Int.ofNat 24818812732268, Int.negSucc 677217967532, Int.ofNat 806239253526, Int.negSucc 1115184100186, Int.ofNat 568795428944, Int.negSucc 435975731323, Int.ofNat 30998026200,
    Int.ofNat 775412528751, Int.negSucc 774291349532, Int.ofNat 700388443365, Int.negSucc 230867402038, Int.negSucc 538287700971, Int.ofNat 761627300481, Int.negSucc 742034925358, Int.negSucc 55845615239,
    Int.ofNat 813846490172, Int.negSucc 597968472619, Int.ofNat 234134631124, Int.ofNat 569827405364, Int.negSucc 1055063165123, Int.negSucc 228586673261, Int.ofNat 1131285410617, Int.negSucc 20711180532,
    Int.negSucc 786699778220, Int.ofNat 97829048210, Int.ofNat 419063077593, Int.negSucc 82784817950, Int.negSucc 183001801767, Int.ofNat 49003536584, Int.ofNat 67412329627, Int.negSucc 24754834611,
    Int.negSucc 20802105412, Int.ofNat 12100781100, Int.ofNat 4906894205, Int.negSucc 6333125730, Int.negSucc 354464891, Int.ofNat 3696431006, Int.negSucc 524317702, Int.negSucc 2389979089,
    Int.ofNat 49522838, Int.ofNat 1497287778, Int.ofNat 861843143, Int.negSucc 292187815, Int.negSucc 809854639, Int.negSucc 474867426, Int.negSucc 23203290, Int.ofNat 156748605,
    Int.ofNat 156302312, Int.ofNat 83367780, Int.ofNat 28405658, Int.ofNat 4673987, Int.negSucc 2292322, Int.negSucc 2119657, Int.negSucc 1163309, Int.negSucc 443815,
    Int.negSucc 147885, Int.negSucc 40483, Int.negSucc 10167, Int.negSucc 2279, Int.negSucc 508, Int.negSucc 119, Int.negSucc 31, Int.negSucc 8
],
  [
    Int.ofNat 182976706607241644, Int.negSucc 979675559680713051, Int.ofNat 2290639217438698710, Int.negSucc 3191443737728843973, Int.ofNat 2962010743495971148, Int.negSucc 1791661694884482274, Int.ofNat 463540709100973977, Int.ofNat 356278841267087551,
    Int.negSucc 532869952237622808, Int.ofNat 342167436278335102, Int.negSucc 110017949820634319, Int.negSucc 12342960422418989, Int.ofNat 36080034247566741, Int.negSucc 22071196485547687, Int.ofNat 8048788134961958, Int.negSucc 1944999423517248,
    Int.ofNat 318113949253803, Int.negSucc 29974241003098, Int.negSucc 2750903920354, Int.ofNat 1029682850799, Int.negSucc 1419123764411, Int.ofNat 1882540551493, Int.negSucc 568139121908, Int.negSucc 260832255114,
    Int.ofNat 1251854730816, Int.negSucc 1544148650464, Int.ofNat 1467105828486, Int.negSucc 231931058139, Int.negSucc 1250851887502, Int.ofNat 1380208086624, Int.negSucc 1308159360902, Int.negSucc 108070481152,
    Int.ofNat 1752490033831, Int.negSucc 1255485288733, Int.ofNat 64401715104, Int.ofNat 1338840644872, Int.negSucc 1665803909865, Int.negSucc 711364903777, Int.ofNat 1941635763712, Int.ofNat 166621741484,
    Int.negSucc 1394928752074, Int.ofNat 67366525058, Int.ofNat 754189896747, Int.negSucc 100536601305, Int.negSucc 329513872139, Int.ofNat 68702100087, Int.ofNat 118823026411, Int.negSucc 36452230689,
    Int.negSucc 34252174242, Int.ofNat 17587128487, Int.ofNat 6619904142, Int.negSucc 8655575011, Int.ofNat 24249083, Int.ofNat 5028184927, Int.negSucc 451073128, Int.negSucc 3925414658,
    Int.negSucc 646112179, Int.ofNat 3100452262, Int.ofNat 1968078461, Int.negSucc 816096445, Int.negSucc 1559151268, Int.negSucc 915958769, Int.negSucc 81265316, Int.ofNat 337611301,
    Int.ofNat 305127163, Int.ofNat 165541910, Int.ofNat 57918459, Int.ofNat 7867389, Int.negSucc 4010292, Int.negSucc 4479464, Int.negSucc 2230881, Int.negSucc 905064,
    Int.negSucc 286631, Int.negSucc 81475, Int.negSucc 19792, Int.negSucc 4540, Int.negSucc 1000, Int.negSucc 235, Int.negSucc 62, Int.negSucc 17
],
  [
    Int.negSucc 2785014781195964850, Int.ofNat 5419761985976177417, Int.negSucc 4859335272092584737, Int.ofNat 3740406091898127429, Int.negSucc 2190957843486729051, Int.ofNat 666663240979209022, Int.ofNat 348252982596602873, Int.negSucc 681850796474155855,
    Int.ofNat 531355435279602060, Int.negSucc 236883686132944567, Int.ofNat 29946964615944895, Int.ofNat 42528516385750218, Int.negSucc 38027968821806779, Int.ofNat 17234514602962082, Int.negSucc 4800074263879135, Int.ofNat 774192998971280,
    Int.negSucc 44573407443540, Int.negSucc 13333123020846, Int.ofNat 4758508213007, Int.ofNat 1798767590062, Int.negSucc 2121338047844, Int.ofNat 1153950502998, Int.negSucc 1017912862998, Int.ofNat 114918277850,
    Int.ofNat 1510989472534, Int.negSucc 1525360684419, Int.ofNat 1459914859410, Int.negSucc 571311216792, Int.negSucc 1032315084639, Int.ofNat 1533353894135, Int.negSucc 1528790227520, Int.negSucc 14609425367,
    Int.ofNat 1589862233458, Int.negSucc 1263111276128, Int.ofNat 552182794933, Int.ofNat 1114454363373, Int.negSucc 2179670300804, Int.negSucc 380357611504, Int.ofNat 2297839829263, Int.negSucc 114170018856,
    Int.negSucc 1584289328698, Int.ofNat 241675452177, Int.ofNat 838731428510, Int.negSucc 187971444715, Int.negSucc 364301315040, Int.ofNat 106803640597, Int.ofNat 133459617535, Int.negSucc 52269701802,
    Int.negSucc 40888221514, Int.ofNat 24820463375, Int.ofNat 9501436545, Int.negSucc 12718576792, Int.negSucc 568383506, Int.ofNat 7381334864, Int.negSucc 1154827606, Int.negSucc 4807917437,
    Int.ofNat 211138535, Int.ofNat 3057799077, Int.ofNat 1650338937, Int.negSucc 647275019, Int.negSucc 1616948703, Int.negSucc 927071422, Int.negSucc 26343547, Int.ofNat 320065047,
    Int.ofNat 309520606, Int.ofNat 163064420, Int.ofNat 54417961, Int.ofNat 8415714, Int.negSucc 4747974, Int.negSucc 4220462, Int.negSucc 2272374, Int.negSucc 861467,
    Int.negSucc 284097, Int.negSucc 77428, Int.negSucc 19287, Int.negSucc 4316, Int.negSucc 960, Int.negSucc 227, Int.negSucc 59, Int.negSucc 17
],
  [
    Int.ofNat 3283827188556431884, Int.negSucc 5864158578293706323, Int.ofNat 4030425264951530789, Int.negSucc 1766172883392414184, Int.negSucc 139430605362899100, Int.ofNat 1177528320425007013, Int.negSucc 1314683816871265507, Int.ofNat 901004906931025307,
    Int.negSucc 382123466866851653, Int.ofNat 39165496956920962, Int.ofNat 82009963523669421, Int.negSucc 73137831099493245, Int.ofNat 33312910830157020, Int.negSucc 8145419289133467, Int.ofNat 138986487430251, Int.ofNat 620359751550214,
    Int.negSucc 215101245014432, Int.ofNat 41702139656969, Int.negSucc 6341866299940, Int.negSucc 242897747082, Int.negSucc 1624876479998, Int.ofNat 2023813075648, Int.negSucc 563863934076, Int.ofNat 16102345811,
    Int.ofNat 1086655445500, Int.negSucc 1573499618683, Int.ofNat 1518050486687, Int.negSucc 399269083651, Int.negSucc 1069612371492, Int.ofNat 1318749295914, Int.negSucc 1418235316049, Int.ofNat 96652790606,
    Int.ofNat 1673273732210, Int.negSucc 1282645452255, Int.ofNat 190273385906, Int.ofNat 1129882255449, Int.negSucc 1720827603882, Int.negSucc 425139276897, Int.ofNat 1927381565630, Int.negSucc 59255920566,
    Int.negSucc 1357350569488, Int.ofNat 198643371048, Int.ofNat 722895559360, Int.negSucc 162067309482, Int.negSucc 311117859361, Int.ofNat 93089594830, Int.ofNat 109813719715, Int.negSucc 44820783581,
    Int.negSucc 30150028228, Int.ofNat 20053308418, Int.ofNat 4679913598, Int.negSucc 9195592035, Int.ofNat 1043313094, Int.ofNat 5006517126, Int.negSucc 1022061608, Int.negSucc 3822948156,
    Int.negSucc 336827367, Int.ofNat 3112976132, Int.ofNat 1849784047, Int.negSucc 919330327, Int.negSucc 1575901664, Int.negSucc 860395715, Int.negSucc 40983036, Int.ofNat 347036995,
    Int.ofNat 300851776, Int.ofNat 157439081, Int.ofNat 53282328, Int.ofNat 6150430, Int.negSucc 4404440, Int.negSucc 4390681, Int.negSucc 2141168, Int.negSucc 847216,
    Int.negSucc 265637, Int.negSucc 74130, Int.negSucc 17874, Int.negSucc 4050, Int.negSucc 895, Int.negSucc 211, Int.negSucc 56, Int.negSucc 15
],
  [
    Int.negSucc 774150880632946941, Int.ofNat 866022846243183732, Int.ofNat 757172123158142467, Int.negSucc 2355213446655590317, Int.ofNat 3085748996459832793, Int.negSucc 2734887178320307005, Int.ofNat 1717376226663960408, Int.negSucc 667527740323714381,
    Int.ofNat 5310133714430142, Int.ofNat 216687725510517030, Int.negSucc 179061059699055048, Int.ofNat 79435828498115267, Int.negSucc 15704541616176144, Int.negSucc 4342632040604401, Int.ofNat 4438498423562851, Int.negSucc 1568556180985725,
    Int.ofNat 294757001226875, Int.negSucc 32987772474177, Int.negSucc 130988241033, Int.ofNat 3702301504729, Int.negSucc 1494484022064, Int.ofNat 1267319663058, Int.negSucc 1434455102851, Int.ofNat 234982801003,
    Int.ofNat 1342910140339, Int.negSucc 1429029494134, Int.ofNat 1626315263046, Int.negSucc 879635464492, Int.negSucc 892956792465, Int.ofNat 1529606928946, Int.negSucc 1633259250398, Int.ofNat 280173388486,
    Int.ofNat 1457650571885, Int.negSucc 1447153561811, Int.ofNat 780066314435, Int.ofNat 1026948265513, Int.negSucc 2338949331906, Int.negSucc 151168459785, Int.ofNat 2357613001503, Int.negSucc 324729733688,
    Int.negSucc 1587181445347, Int.ofNat 372447515275, Int.ofNat 825442679730, Int.negSucc 250605536967, Int.negSucc 352801811851, Int.ofNat 130893640274, Int.ofNat 127018601273, Int.negSucc 59522485736,
    Int.negSucc 37978148085, Int.ofNat 26225904369, Int.ofNat 8350734248, Int.negSucc 12661230789, Int.negSucc 108440820, Int.ofNat 7236060347, Int.negSucc 1463600486, Int.negSucc 4835712973,
    Int.ofNat 537736111, Int.ofNat 3223970753, Int.ofNat 1426662664, Int.negSucc 831668773, Int.negSucc 1600932606, Int.negSucc 855908580, Int.ofNat 31388161, Int.ofNat 337674328,
    Int.ofNat 299492988, Int.ofNat 152007549, Int.ofNat 47541921, Int.ofNat 5805613, Int.negSucc 5159716, Int.negSucc 4142162, Int.negSucc 2111617, Int.negSucc 785646,
    Int.negSucc 251253, Int.negSucc 67570, Int.negSucc 16428, Int.negSucc 3655, Int.negSucc 810, Int.negSucc 195, Int.negSucc 51, Int.negSucc 15
],
  [
    Int.negSucc 2450784144000393165, Int.ofNat 5142491759236803153, Int.negSucc 5541187167644839398, Int.ofNat 5430504197121167511, Int.negSucc 4418879007981646207, Int.ofNat 2740604685325304093, Int.negSucc 1053182000439456424, Int.negSucc 69776687039248112,
    Int.ofNat 481096648351188809, Int.negSucc 413693593162805503, Int.ofNat 199931373721185642, Int.negSucc 44646190027551955, Int.negSucc 13086139631546847, Int.ofNat 16075369778528512, Int.negSucc 6856590672907396, Int.ofNat 1534650093069269,
    Int.negSucc 146898727511644, Int.negSucc 815045590320, Int.ofNat 4078757658902, Int.negSucc 2008721096762, Int.negSucc 2633804883923, Int.ofNat 2025785329297, Int.negSucc 564462865584, Int.ofNat 643336299836,
    Int.ofNat 775598719167, Int.negSucc 1578638181131, Int.ofNat 1547628206830, Int.negSucc 749155428317, Int.negSucc 656033209155, Int.ofNat 1170814944593, Int.negSucc 1603478316935, Int.ofNat 499856015718,
    Int.ofNat 1449384417620, Int.negSucc 1291146256872, Int.ofNat 468141764994, Int.ofNat 662608918702, Int.negSucc 1811565980868, Int.ofNat 177542652628, Int.ofNat 1864028402421, Int.negSucc 522886885336,
    Int.negSucc 1254416332138, Int.ofNat 463569183148, Int.ofNat 644834626657, Int.negSucc 284532038052, Int.negSucc 267667142214, Int.ofNat 141021044570, Int.ofNat 89561227566, Int.negSucc 61076749491,
    Int.negSucc 21424890521, Int.ofNat 24796934676, Int.ofNat 771946360, Int.negSucc 10224880712, Int.ofNat 3042806445, Int.ofNat 4946007723, Int.negSucc 2158062750, Int.negSucc 3588295320,
    Int.ofNat 303901257, Int.ofNat 3101503677, Int.ofNat 1584791173, Int.negSucc 1107637384, Int.negSucc 1591973258, Int.negSucc 747436573, Int.ofNat 36491382, Int.ofNat 361557774,
    Int.ofNat 290449242, Int.ofNat 141497579, Int.ofNat 44497959, Int.ofNat 3105579, Int.negSucc 5034184, Int.negSucc 4182502, Int.negSucc 1960932, Int.negSucc 739193,
    Int.negSucc 227139, Int.negSucc 61117, Int.negSucc 14520, Int.negSucc 3216, Int.negSucc 717, Int.negSucc 173, Int.negSucc 47, Int.negSucc 13
],
  [
    Int.ofNat 3627284683142089386, Int.negSucc 7061919115879535100, Int.ofNat 6360967430059444660, Int.negSucc 4978697334541095305, Int.ofNat 3045592832636247256, Int.negSucc 1080150796047499777, Int.negSucc 320827243134104568, Int.ofNat 884607227060170553,
    Int.negSucc 784266861408441584, Int.ofNat 420646234739079655, Int.negSucc 116729597119139670, Int.negSucc 20695405834531315, Int.ofNat 40110673613888041, Int.negSucc 21039850810493020, Int.ofNat 5796783402907683, Int.negSucc 627718028813675,
    Int.negSucc 61325866677342, Int.ofNat 10776527044850, Int.negSucc 4834491705540, Int.ofNat 3133079454407, Int.ofNat 359549033427, Int.ofNat 1865163545965, Int.negSucc 1951660933295, Int.ofNat 319595161678,
    Int.ofNat 890471709539, Int.negSucc 1204595239922, Int.ofNat 1851548258511, Int.negSucc 1299370773991, Int.negSucc 636980618452, Int.ofNat 1404935141628, Int.negSucc 1707151389333, Int.ofNat 766967127058,
    Int.ofNat 1183790058774, Int.negSucc 1678659081077, Int.ofNat 1065281362860, Int.ofNat 836070361854, Int.negSucc 2427231726374, Int.ofNat 222994294470, Int.ofNat 2296669821304, Int.negSucc 644305223993,
    Int.negSucc 1489858978752, Int.ofNat 561994340444, Int.ofNat 752128219959, Int.negSucc 337669740676, Int.negSucc 312211255647, Int.ofNat 162580667380, Int.ofNat 108492068588, Int.negSucc 67966667839,
    Int.negSucc 30609800890, Int.ofNat 27036720322, Int.ofNat 5722855530, Int.negSucc 11862380635, Int.ofNat 790473598, Int.ofNat 6631084954, Int.negSucc 1946509311, Int.negSucc 4692624103,
    Int.ofNat 1045540435, Int.ofNat 3417059333, Int.ofNat 1046452694, Int.negSucc 1120368028, Int.negSucc 1550052921, Int.negSucc 728412802, Int.ofNat 118989788, Int.ofNat 360106909,
    Int.ofNat 280561749, Int.ofNat 133617345, Int.ofNat 37099656, Int.ofNat 2054974, Int.negSucc 5611911, Int.negSucc 3950576, Int.negSucc 1852862, Int.negSucc 668545,
    Int.negSucc 203323, Int.negSucc 53457, Int.negSucc 12496, Int.negSucc 2760, Int.negSucc 611, Int.negSucc 152, Int.negSucc 42, Int.negSucc 12
],
  [
    Int.negSucc 2296289747464970992, Int.ofNat 4256744649210170924, Int.negSucc 3277681364092873590, Int.ofNat 1814524903903469478, Int.negSucc 246165913590131913, Int.negSucc 934562196992243863, Int.ofNat 1403651581407855801, Int.negSucc 1208620616245672785,
    Int.ofNat 692749322131327306, Int.negSucc 223418796668579158, Int.negSucc 23720276006155996, Int.ofNat 77831575370573174, Int.negSucc 48861761162228538, Int.ofNat 16212662729778308, Int.negSucc 2163300600115196, Int.negSucc 350721199470258,
    Int.ofNat 104659223915780, Int.ofNat 14205923448580, Int.ofNat 5544548059026, Int.negSucc 939076151627, Int.negSucc 4124707222158, Int.ofNat 1051698508595, Int.negSucc 790383162770, Int.ofNat 1656775019112,
    Int.ofNat 413152536006, Int.negSucc 1410446283606, Int.ofNat 1424491452627, Int.negSucc 1301062630029, Int.ofNat 38348577581, Int.ofNat 906487565452, Int.negSucc 1767906571916, Int.ofNat 1059773279564,
    Int.ofNat 964388913627, Int.negSucc 1203717449178, Int.ofNat 930518681358, Int.negSucc 105553823584, Int.negSucc 1896389073511, Int.ofNat 1094452556937, Int.ofNat 1691476456801, Int.negSucc 1202785254997,
    Int.negSucc 1041990768109, Int.ofNat 842093436666, Int.ofNat 496957337556, Int.negSucc 455616285617, Int.negSucc 189985762352, Int.ofNat 206530389660, Int.ofNat 55430748887, Int.negSucc 82795494169,
    Int.negSucc 7782436595, Int.ofNat 30988484895, Int.negSucc 4847794286, Int.negSucc 11522617790, Int.ofNat 5800388428, Int.ofNat 4796976377, Int.negSucc 3775212732, Int.negSucc 3171525931,
    Int.ofNat 1287650147, Int.ofNat 2998414139, Int.ofNat 1127095009, Int.negSucc 1342371976, Int.negSucc 1573111446, Int.negSucc 576618293, Int.ofNat 143335165, Int.ofNat 373201942,
    Int.ofNat 270854423, Int.ofNat 118533325, Int.ofNat 32599245, Int.negSucc 563327, Int.negSucc 5628919, Int.negSucc 3814576, Int.negSucc 1694724, Int.negSucc 595985,
    Int.negSucc 177598, Int.negSucc 45280, Int.negSucc 10527, Int.negSucc 2266, Int.negSucc 516, Int.negSucc 129, Int.negSucc 37, Int.negSucc 11
]
]

private def c2_LL_4_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 173031277501728516, Int.negSucc 124996640280026277, Int.negSucc 463362901373227441, Int.ofNat 1195698830978584857, Int.negSucc 1752111290429699310, Int.ofNat 1868304002496476698, Int.negSucc 1505773698062930082, Int.ofNat 879963132611750506,
    Int.negSucc 300693335812168263, Int.negSucc 35636391049964117, Int.ofNat 127251529952718349, Int.negSucc 90166855558423880, Int.ofNat 34663501310722443, Int.negSucc 5637279650819359, Int.negSucc 1071250064569646, Int.ofNat 514528746680699,
    Int.ofNat 69109292060441, Int.negSucc 34271532111404, Int.negSucc 15154572925324, Int.negSucc 640978046236, Int.ofNat 2329782258640, Int.ofNat 3559180968642, Int.negSucc 1856978355986, Int.ofNat 342632477376,
    Int.negSucc 87028875206, Int.negSucc 856943374336, Int.ofNat 1990115457263, Int.negSucc 1619011253211, Int.negSucc 217722007262, Int.ofNat 986473036274, Int.negSucc 1608174946350, Int.ofNat 1378439254337,
    Int.ofNat 720783785559, Int.negSucc 1792254717185, Int.ofNat 1231109041185, Int.ofNat 459152318852, Int.negSucc 2160890002973, Int.ofNat 720204173428, Int.ofNat 1871474396193, Int.negSucc 1010570490219,
    Int.negSucc 1142521358894, Int.ofNat 757165717142, Int.ofNat 545719838015, Int.negSucc 418149264676, Int.negSucc 212655693634, Int.ofNat 187445738092, Int.ofNat 67245509295, Int.negSucc 71805685528,
    Int.negSucc 15392072038, Int.ofNat 25031709298, Int.ofNat 650909651, Int.negSucc 9377907242, Int.ofNat 2321816255, Int.ofNat 5076536604, Int.negSucc 2558369770, Int.negSucc 4100972550,
    Int.ofNat 1667290433, Int.ofNat 3497694839, Int.ofNat 514262207, Int.negSucc 1471805974, Int.negSucc 1434151307, Int.negSucc 537316550, Int.ofNat 222487302, Int.ofNat 377478834,
    Int.ofNat 250628494, Int.ofNat 108530031, Int.ofNat 24595566, Int.negSucc 2028106, Int.negSucc 5841261, Int.negSucc 3589968, Int.negSucc 1516800, Int.negSucc 524644,
    Int.negSucc 148962, Int.negSucc 37914, Int.negSucc 8413, Int.negSucc 1850, Int.negSucc 415, Int.negSucc 109, Int.negSucc 31, Int.negSucc 9
],
  [
    Int.ofNat 1014781957964572209, Int.negSucc 2075618148757087814, Int.ofNat 2163119352083444286, Int.negSucc 2163085527780142937, Int.ofNat 1941269194047501282, Int.negSucc 1459828335278450471, Int.ofNat 832028312256163104, Int.negSucc 263932278283297683,
    Int.negSucc 81972302901554746, Int.ofNat 183162296127029026, Int.negSucc 136028597912136402, Int.ofNat 57835646120429520, Int.negSucc 10826863248756983, Int.negSucc 2376216045660641, Int.ofNat 1560873724648499, Int.ofNat 98431568625810,
    Int.negSucc 197628420547995, Int.negSucc 20337949160600, Int.ofNat 27631573111326, Int.ofNat 8063595294730, Int.negSucc 3607636492609, Int.negSucc 1483980874811, Int.negSucc 2035905620001, Int.ofNat 2640292465139,
    Int.ofNat 174006850679, Int.negSucc 767604849515, Int.ofNat 1047373908165, Int.negSucc 2025399722328, Int.ofNat 929613529900, Int.ofNat 519721831194, Int.negSucc 1718636006657, Int.ofNat 1653281845849,
    Int.ofNat 111232995711, Int.negSucc 957100421948, Int.ofNat 1554445270031, Int.negSucc 1085476864201, Int.negSucc 1897466769847, Int.ofNat 2159904104314, Int.ofNat 1344029807059, Int.negSucc 1952590889931,
    Int.negSucc 684855937560, Int.ofNat 1242723508899, Int.ofNat 266125405926, Int.negSucc 629719049623, Int.negSucc 75376890806, Int.ofNat 270367761031, Int.ofNat 8216044798, Int.negSucc 102850462542,
    Int.ofNat 9379843465, Int.ofNat 36299509982, Int.negSucc 11070911706, Int.negSucc 12459497934, Int.ofNat 8653806533, Int.ofNat 4438783572, Int.negSucc 5578326278, Int.negSucc 2519393499,
    Int.ofNat 2548179559, Int.ofNat 2718821005, Int.ofNat 439109220, Int.negSucc 1562746918, Int.negSucc 1472264278, Int.negSucc 354461641, Int.ofNat 264548616, Int.ofNat 371994878,
    Int.ofNat 239091571, Int.ofNat 90330986, Int.ofNat 19200257, Int.negSucc 3992193, Int.negSucc 5893161, Int.negSucc 3269019, Int.negSucc 1360793, Int.negSucc 438290,
    Int.negSucc 125226, Int.negSucc 29763, Int.negSucc 6735, Int.negSucc 1416, Int.negSucc 336, Int.negSucc 90, Int.negSucc 26, Int.negSucc 8
],
  [
    Int.negSucc 962514854856275071, Int.ofNat 1876942324593439786, Int.negSucc 1719066363259681955, Int.ofNat 1426729161410619567, Int.negSucc 1004344366656790618, Int.ofNat 519961006513483870, Int.negSucc 94054682118163297, Int.negSucc 165360007610888279,
    Int.ofNat 231746924029621878, Int.negSucc 169434027151306777, Int.ofNat 76061876696177416, Int.negSucc 15270822113750875, Int.negSucc 4239029128388276, Int.ofNat 3238838363620375, Int.ofNat 48085248192724, Int.negSucc 574791085118992,
    Int.ofNat 57065865936166, Int.ofNat 98081333538533, Int.negSucc 8384413365985, Int.negSucc 19643734216362, Int.negSucc 1491020900471, Int.ofNat 5447716753177, Int.ofNat 239766554001, Int.ofNat 858626817100,
    Int.negSucc 1617716694402, Int.negSucc 568837572340, Int.ofNat 1678293621714, Int.negSucc 1510691421444, Int.ofNat 451356096190, Int.ofNat 124422703663, Int.negSucc 1188133389175, Int.ofNat 1901104918603,
    Int.ofNat 64605938518, Int.negSucc 1493283879792, Int.ofNat 1032949653386, Int.negSucc 225585032185, Int.negSucc 1207557510327, Int.ofNat 1293712533167, Int.ofNat 817858609408, Int.negSucc 1321965566356,
    Int.negSucc 391473753446, Int.ofNat 876718615964, Int.ofNat 134846282551, Int.negSucc 446922121342, Int.negSucc 26354721408, Int.ofNat 185724761755, Int.negSucc 6125486639, Int.negSucc 63810825297,
    Int.ofNat 10557345589, Int.ofNat 17838915234, Int.negSucc 7695120826, Int.negSucc 4344095164, Int.ofNat 4663858189, Int.ofNat 2104868460, Int.negSucc 3233484646, Int.negSucc 2737747167,
    Int.ofNat 2291989893, Int.ofNat 3265675676, Int.negSucc 135720708, Int.negSucc 1806560347, Int.negSucc 1224593829, Int.negSucc 284643706, Int.ofNat 321727606, Int.ofNat 377771896,
    Int.ofNat 208965088, Int.ofNat 78560930, Int.ofNat 11977300, Int.negSucc 5524493, Int.negSucc 5631450, Int.negSucc 3039946, Int.negSucc 1139809, Int.negSucc 373459,
    Int.negSucc 97272, Int.negSucc 23722, Int.negSucc 4963, Int.negSucc 1101, Int.negSucc 260, Int.negSucc 73, Int.negSucc 22, Int.negSucc 6
],
  [
    Int.ofNat 397814445019568571, Int.negSucc 743516813414604903, Int.ofNat 592780900372167107, Int.negSucc 365068958764090757, Int.ofNat 106404229310854358, Int.ofNat 116366555823381382, Int.negSucc 241584486923082238, Int.ofNat 248792682848468834,
    Int.negSucc 172919765201093614, Int.ofNat 78628167700311426, Int.negSucc 15520739119563582, Int.negSucc 6305486120896872, Int.ofNat 4901614517217275, Int.negSucc 1552988590001, Int.negSucc 1140800375388259, Int.ofNat 256469375999228,
    Int.ofNat 217630034510122, Int.negSucc 89036292636954, Int.negSucc 38458774762524, Int.ofNat 17903911480076, Int.ofNat 10194434231933, Int.negSucc 1867159088867, Int.negSucc 4927459738046, Int.ofNat 2004601779025,
    Int.negSucc 85525613503, Int.ofNat 674011345977, Int.ofNat 573705308227, Int.negSucc 2668474954351, Int.ofNat 1630079276603, Int.ofNat 29345245477, Int.negSucc 1184944747779, Int.ofNat 2047360846860,
    Int.negSucc 1052005873644, Int.negSucc 583420378792, Int.ofNat 2132536298583, Int.negSucc 1893907373731, Int.negSucc 1665373680077, Int.ofNat 2889410607612, Int.ofNat 774687197824, Int.negSucc 2398471248367,
    Int.negSucc 192202513103, Int.ofNat 1449935759928, Int.negSucc 26324576193, Int.negSucc 705718970107, Int.ofNat 60136005134, Int.ofNat 291894627753, Int.negSucc 42992029835, Int.negSucc 106742736733,
    Int.ofNat 25333486797, Int.ofNat 36055912783, Int.negSucc 15406584782, Int.negSucc 11733574421, Int.ofNat 10275704060, Int.ofNat 3623134100, Int.negSucc 6920511189, Int.negSucc 1595486761,
    Int.ofNat 3851040230, Int.ofNat 2186324741, Int.negSucc 463444753, Int.negSucc 1690172076, Int.negSucc 1241699002, Int.negSucc 100510894, Int.ofNat 376569985, Int.ofNat 348780482,
    Int.ofNat 194120105, Int.ofNat 59900146, Int.ofNat 6371172, Int.negSucc 6383023, Int.negSucc 5615981, Int.negSucc 2577490, Int.negSucc 995253, Int.negSucc 288737,
    Int.negSucc 78092, Int.negSucc 17061, Int.negSucc 3759, Int.negSucc 793, Int.negSucc 203, Int.negSucc 59, Int.negSucc 17, Int.negSucc 5
],
  [
    Int.ofNat 6537733454458742, Int.negSucc 35664768676869899, Int.ofNat 95999982031989119, Int.negSucc 172628102042009598, Int.ofNat 234598793323717405, Int.negSucc 252885371380266634, Int.ofNat 216428849924698725, Int.negSucc 141486237886379071,
    Int.ofNat 62864341623953824, Int.negSucc 10719577949326930, Int.negSucc 7619482148045050, Int.ofNat 5448500238509976, Int.ofNat 218671595972773, Int.negSucc 1745436179760834, Int.ofNat 519302443687800, Int.ofNat 359303806072360,
    Int.negSucc 238831105104230, Int.negSucc 48639042102237, Int.ofNat 70136870041770, Int.ofNat 4509583288982, Int.negSucc 15864581030087, Int.negSucc 2068421249409, Int.ofNat 3365835262500, Int.ofNat 3293702731862,
    Int.negSucc 2558778592784, Int.negSucc 507459211599, Int.ofNat 283249904503, Int.negSucc 807095823096, Int.ofNat 1432671403912, Int.negSucc 1058845319616, Int.negSucc 381613743019, Int.ofNat 1922184641427,
    Int.negSucc 713370001293, Int.negSucc 444854847174, Int.ofNat 327901145104, Int.negSucc 1295425500294, Int.ofNat 534613118355, Int.ofNat 1848245911286, Int.negSucc 902158917342, Int.negSucc 1452666433480,
    Int.ofNat 765098865607, Int.ofNat 833589671445, Int.negSucc 472242387618, Int.negSucc 380533411549, Int.ofNat 239613862701, Int.ofNat 140742932662, Int.negSucc 107731948034, Int.negSucc 39279153453,
    Int.ofNat 45612690985, Int.ofNat 4752858215, Int.negSucc 18821866551, Int.ofNat 3153869112, Int.ofNat 7701983256, Int.negSucc 2314022982, Int.negSucc 3858095865, Int.negSucc 407328671,
    Int.ofNat 2764353215, Int.ofNat 2506536584, Int.negSucc 822271666, Int.negSucc 2003523478, Int.negSucc 908939373, Int.ofNat 7899330, Int.ofNat 392822963, Int.ofNat 350125003,
    Int.ofNat 157694949, Int.ofNat 47055197, Int.ofNat 1288704, Int.negSucc 7645970, Int.negSucc 4908228, Int.negSucc 2342004, Int.negSucc 770157, Int.negSucc 235846,
    Int.negSucc 55410, Int.negSucc 12825, Int.negSucc 2551, Int.negSucc 590, Int.negSucc 156, Int.negSucc 47, Int.negSucc 15, Int.negSucc 4
],
  [
    Int.negSucc 108481945810048351, Int.ofNat 218629079785935651, Int.negSucc 220307838540341275, Int.ofNat 213627583414985150, Int.negSucc 189786269550308687, Int.ofNat 145993648411810128, Int.negSucc 89993018020708788, Int.ofNat 37820143025417131,
    Int.negSucc 4247004332912590, Int.negSucc 7008442415077870, Int.ofNat 4245467547638565, Int.ofNat 804240166845938, Int.negSucc 2096239716681428, Int.ofNat 635340946655824, Int.ofNat 526685533525508, Int.negSucc 429054317546297,
    Int.negSucc 33867601488954, Int.ofNat 143313235013908, Int.negSucc 19183715322716, Int.negSucc 39485552024720, Int.ofNat 10406756127122, Int.ofNat 10352620442474, Int.negSucc 3125109335843, Int.negSucc 1673980173704,
    Int.negSucc 1757839114933, Int.ofNat 2354180172518, Int.ofNat 533359065719, Int.negSucc 2427395768399, Int.ofNat 1495387488292, Int.negSucc 571384908965, Int.negSucc 27012877023, Int.ofNat 1930041039641,
    Int.negSucc 2057758859092, Int.negSucc 256638907609, Int.ofNat 2126929264514, Int.negSucc 1832405309461, Int.negSucc 943630193093, Int.ofNat 2489541346113, Int.negSucc 26102618628, Int.negSucc 1959938225627,
    Int.ofNat 356359854017, Int.ofNat 1141195023401, Int.negSucc 308287034101, Int.negSucc 536788213215, Int.ofNat 174911249510, Int.ofNat 213614770419, Int.negSucc 78921672014, Int.negSucc 74322589990,
    Int.ofNat 31953196543, Int.ofNat 23732786867, Int.negSucc 14253473665, Int.negSucc 7434814465, Int.ofNat 8823819146, Int.ofNat 1961965522, Int.negSucc 6803292240, Int.negSucc 402135217,
    Int.ofNat 4730433397, Int.ofNat 1370534476, Int.negSucc 1456130848, Int.negSucc 1644212718, Int.negSucc 856601652, Int.ofNat 149660826, Int.ofNat 449697976, Int.ofNat 298948597,
    Int.ofNat 138691638, Int.ofNat 31240180, Int.negSucc 3757608, Int.negSucc 7253064, Int.negSucc 4765572, Int.negSucc 1826125, Int.negSucc 646797, Int.negSucc 166303,
    Int.negSucc 41954, Int.negSucc 8362, Int.negSucc 1824, Int.negSucc 413, Int.negSucc 119, Int.negSucc 38, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.ofNat 68106986167688165, Int.negSucc 132456252407046501, Int.ofNat 120779912839575653, Int.negSucc 100695014197929713, Int.ofNat 73363028993561023, Int.negSucc 43065235163656757, Int.ofNat 16664279859535479, Int.negSucc 337326588905532,
    Int.negSucc 4454286351646758, Int.ofNat 1980648258921096, Int.ofNat 1336952806066732, Int.negSucc 1894336096167729, Int.ofNat 425035022901434, Int.ofNat 696738564051987, Int.negSucc 558854454844865, Int.negSucc 34320028843104,
    Int.ofNat 233027431264990, Int.negSucc 68975503109960, Int.negSucc 58835308244558, Int.ofNat 33912238294162, Int.ofNat 15191915305644, Int.negSucc 13236369221848, Int.negSucc 3408744450271, Int.ofNat 4971025149140,
    Int.negSucc 278904113477, Int.ofNat 345935481830, Int.negSucc 2377867926037, Int.negSucc 81062623508, Int.ofNat 2396467034022, Int.negSucc 1881244190369, Int.ofNat 720830814624, Int.ofNat 1004673397354,
    Int.negSucc 1477959316975, Int.ofNat 1350776298033, Int.negSucc 590521432892, Int.negSucc 2520184727442, Int.ofNat 2454192928745, Int.ofNat 2168139325484, Int.negSucc 2696178306067, Int.negSucc 1283653040080,
    Int.ofNat 1930653564501, Int.ofNat 583408207504, Int.negSucc 1067592292224, Int.negSucc 210041035322, Int.ofNat 493922290080, Int.ofNat 55145794010, Int.negSucc 202484175268, Int.negSucc 2783572770,
    Int.ofNat 77683135496, Int.negSucc 10590822314, Int.negSucc 29053683644, Int.ofNat 10910882631, Int.ofNat 10527100993, Int.negSucc 7180032324, Int.negSucc 4199829127, Int.ofNat 2659667036,
    Int.ofNat 2900493862, Int.ofNat 1110664163, Int.negSucc 1412639389, Int.negSucc 1923380056, Int.negSucc 506705380, Int.ofNat 292278108, Int.ofNat 414122572, Int.ofNat 289790270,
    Int.ofNat 102472077, Int.ofNat 18565038, Int.negSucc 5864608, Int.negSucc 8003955, Int.negSucc 3783331, Int.negSucc 1597984, Int.negSucc 455681, Int.negSucc 128280,
    Int.negSucc 26765, Int.negSucc 5863, Int.negSucc 1163, Int.negSucc 300, Int.negSucc 93, Int.negSucc 28, Int.negSucc 9, Int.negSucc 2
],
  [
    Int.negSucc 23100125914949135, Int.ofNat 43782308036167219, Int.negSucc 36887461005254901, Int.ofNat 26696352300962467, Int.negSucc 15340638851153785, Int.ofNat 5581068464163379, Int.ofNat 244312708546524, Int.negSucc 1589672402653437,
    Int.ofNat 174948321620417, Int.ofNat 1266692480264795, Int.negSucc 1148224840797885, Int.negSucc 14673854778119, Int.ofNat 767340961474443, Int.negSucc 520929117442477, Int.negSucc 90773429645527, Int.ofNat 308008895467450,
    Int.negSucc 108939980563199, Int.negSucc 83511154487095, Int.ofNat 73662389441297, Int.ofNat 8243056688577, Int.negSucc 26108292365301, Int.ofNat 501888324708, Int.ofNat 9503638930142, Int.negSucc 596743995207,
    Int.negSucc 4914314463197, Int.ofNat 1341182318263, Int.ofNat 741250631986, Int.negSucc 73452469031, Int.ofNat 362642101408, Int.negSucc 1245653199410, Int.ofNat 1314071738638, Int.ofNat 997526356010,
    Int.negSucc 1950938788939, Int.negSucc 127184424194, Int.ofNat 781422071795, Int.negSucc 355531741362, Int.ofNat 530907237094, Int.ofNat 379236104115, Int.negSucc 999731660017, Int.negSucc 231720138763,
    Int.ofNat 821293097676, Int.ofNat 99926474945, Int.negSucc 475735640968, Int.negSucc 27720167630, Int.ofNat 215662782213, Int.negSucc 612358451, Int.negSucc 78173549706, Int.ofNat 6905405585,
    Int.ofNat 21956830764, Int.negSucc 4913988309, Int.negSucc 5051369409, Int.ofNat 1879530512, Int.ofNat 2948655939, Int.negSucc 878238124, Int.negSucc 4253664875, Int.ofNat 983770030,
    Int.ofNat 4559239058, Int.ofNat 328937253, Int.negSucc 2274170532, Int.negSucc 1372095793, Int.negSucc 346146395, Int.ofNat 348692127, Int.ofNat 456690878, Int.ofNat 225841529,
    Int.ofNat 80150768, Int.ofNat 8431242, Int.negSucc 9641474, Int.negSucc 6609652, Int.negSucc 3519691, Int.negSucc 1130435, Int.negSucc 361795, Int.negSucc 81027,
    Int.negSucc 18772, Int.negSucc 3467, Int.negSucc 795, Int.negSucc 217, Int.negSucc 68, Int.negSucc 23, Int.negSucc 6, Int.negSucc 2
]
]

private def c2_LL_4_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 5018259134331392, Int.negSucc 9247600908392958, Int.ofNat 7119937782110392, Int.negSucc 4320561594764473, Int.ofNat 1753044808596875, Int.negSucc 197557973435429, Int.negSucc 117891269270357, Int.negSucc 306252723147364,
    Int.ofNat 603199887374970, Int.negSucc 281671252912398, Int.negSucc 357020603180954, Int.ofNat 633134439566181, Int.negSucc 306555123568888, Int.negSucc 187021638666742, Int.ofNat 327122115392076, Int.negSucc 104463261540494,
    Int.negSucc 111577812457132, Int.ofNat 106520786770326, Int.ofNat 4185699050560, Int.negSucc 47183581090343, Int.ofNat 14867434221564, Int.ofNat 12232568795926, Int.negSucc 6077583184247, Int.negSucc 4367051460448,
    Int.ofNat 1664265207308, Int.ofNat 3887033814471, Int.negSucc 3669803029465, Int.negSucc 360612663931, Int.ofNat 2023584847504, Int.negSucc 1433196474286, Int.ofNat 1826672916534, Int.negSucc 670051923917,
    Int.negSucc 2006530473831, Int.ofNat 2895699580218, Int.negSucc 832545134462, Int.negSucc 2980685457082, Int.ofNat 2999224893437, Int.ofNat 1806956772714, Int.negSucc 3160670334110, Int.negSucc 722506756674,
    Int.ofNat 2205173871790, Int.ofNat 167855878992, Int.negSucc 1194362410072, Int.ofNat 10241252600, Int.ofNat 541378796653, Int.negSucc 36286307347, Int.negSucc 216988765914, Int.ofNat 27568455642,
    Int.ofNat 81625239893, Int.negSucc 19080982885, Int.negSucc 30491418592, Int.ofNat 14195569141, Int.ofNat 11030991265, Int.negSucc 10126380084, Int.negSucc 3828933859, Int.ofNat 5515773821,
    Int.ofNat 2525003170, Int.negSucc 749585732, Int.negSucc 1743894595, Int.negSucc 1473030400, Int.negSucc 78224590, Int.ofNat 500069099, Int.ofNat 374904646, Int.ofNat 202959271,
    Int.ofNat 51567750, Int.negSucc 2396067, Int.negSucc 8860307, Int.negSucc 6781620, Int.negSucc 2515313, Int.negSucc 934459, Int.negSucc 227872, Int.negSucc 57722,
    Int.negSucc 10608, Int.negSucc 2259, Int.negSucc 512, Int.negSucc 156, Int.negSucc 55, Int.negSucc 16, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.negSucc 768481565276136, Int.ofNat 1370859811130150, Int.negSucc 949341928380775, Int.ofNat 461342900359175, Int.negSucc 111382704338007, Int.negSucc 9927023645673, Int.negSucc 13213309404028, Int.negSucc 8253661839450,
    Int.ofNat 168336251954897, Int.negSucc 343007187158037, Int.ofNat 307005376603306, Int.negSucc 26159446401328, Int.negSucc 253587809326960, Int.ofNat 267362745788315, Int.negSucc 47562529033524, Int.negSucc 135996570920756,
    Int.ofNat 117255770778942, Int.ofNat 7134489496953, Int.negSucc 63159467696708, Int.ofNat 25380978842277, Int.ofNat 19301098267399, Int.negSucc 18181252443667, Int.negSucc 1353631283027, Int.ofNat 5687422838281,
    Int.ofNat 119616968610, Int.negSucc 2659965962079, Int.negSucc 1505848001316, Int.ofNat 3594507737330, Int.negSucc 501787676407, Int.negSucc 1349821188090, Int.ofNat 1687495341134, Int.negSucc 904348484726,
    Int.negSucc 20123111849, Int.ofNat 91856015423, Int.negSucc 2008772111177, Int.ofNat 1865908496519, Int.ofNat 2532449376381, Int.negSucc 2668964138464, Int.negSucc 1891930879341, Int.ofNat 2199792503678,
    Int.ofNat 1041253225342, Int.negSucc 1336972882705, Int.negSucc 455310800376, Int.ofNat 663327275582, Int.ofNat 158854930397, Int.negSucc 287090417329, Int.negSucc 37782444553, Int.ofNat 114388769201,
    Int.negSucc 1954272996, Int.negSucc 43038072569, Int.ofNat 9602578497, Int.ofNat 14631732677, Int.negSucc 6249116982, Int.negSucc 4600781279, Int.ofNat 782564496, Int.ofNat 2334892054,
    Int.ofNat 2869037406, Int.negSucc 762374189, Int.negSucc 2565553637, Int.negSucc 885009381, Int.ofNat 185934854, Int.ofNat 451440789, Int.ofNat 386702749, Int.ofNat 141747308,
    Int.ofNat 28949082, Int.negSucc 5751780, Int.negSucc 10965880, Int.negSucc 4942885, Int.negSucc 2197845, Int.negSucc 589654, Int.negSucc 166799, Int.negSucc 31925,
    Int.negSucc 6752, Int.negSucc 1272, Int.negSucc 348, Int.negSucc 122, Int.negSucc 38, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 15974479302797, Int.negSucc 7678342554864, Int.negSucc 51038639488872, Int.ofNat 107738282527841, Int.negSucc 135662416256803, Int.ofNat 134039102534250, Int.negSucc 127082040180974, Int.ofNat 124365600915876,
    Int.negSucc 97293218235771, Int.ofNat 4999179547377, Int.ofNat 130283651497800, Int.negSucc 203897709952776, Int.ofNat 129461837725825, Int.ofNat 41118315771411, Int.negSucc 146238216924895, Int.ofNat 98624236773463,
    Int.ofNat 21046424462045, Int.negSucc 73008481916448, Int.ofNat 31167072316665, Int.ofNat 22231981751693, Int.negSucc 25185852153783, Int.negSucc 1749071054500, Int.ofNat 12990680266623, Int.negSucc 4449209841640,
    Int.negSucc 4471404527944, Int.ofNat 3517406374403, Int.ofNat 456750581274, Int.negSucc 196206055371, Int.negSucc 865081010854, Int.negSucc 72014163151, Int.ofNat 2102105211241, Int.negSucc 1614473309283,
    Int.negSucc 1705535102022, Int.ofNat 2125571204316, Int.ofNat 304330492633, Int.negSucc 1224453203691, Int.ofNat 725097365740, Int.ofNat 205500987828, Int.negSucc 960690414319, Int.ofNat 263544113007,
    Int.ofNat 727555308626, Int.negSucc 296005658257, Int.negSucc 413806692252, Int.ofNat 181777559498, Int.ofNat 193517742296, Int.negSucc 81252385974, Int.negSucc 79457114494, Int.ofNat 29108861710,
    Int.ofNat 31923328450, Int.negSucc 11032950674, Int.negSucc 14401271002, Int.ofNat 8061124411, Int.ofNat 6555408617, Int.negSucc 8221357877, Int.negSucc 2208229368, Int.ofNat 6580389393,
    Int.ofNat 1541433648, Int.negSucc 2497855083, Int.negSucc 1677668447, Int.negSucc 697204220, Int.ofNat 283904087, Int.ofNat 567988644, Int.ofNat 283100356, Int.ofNat 107853184,
    Int.ofNat 13155159, Int.negSucc 13211355, Int.negSucc 8312009, Int.negSucc 4672273, Int.negSucc 1395019, Int.negSucc 448132, Int.negSucc 91580, Int.negSucc 20346,
    Int.negSucc 3411, Int.negSucc 799, Int.negSucc 253, Int.negSucc 85, Int.negSucc 31, Int.negSucc 8, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 21853980099117, Int.negSucc 43887883758900, Int.ofNat 41957145336399, Int.negSucc 33791701568610, Int.ofNat 17173719526718, Int.ofNat 5223393261534, Int.negSucc 30192995468333, Int.ofNat 56953813911834,
    Int.negSucc 84172943821721, Int.ofNat 97285326972452, Int.negSucc 70246582915004, Int.negSucc 5955063841624, Int.ofNat 89700193027814, Int.negSucc 110153866624356, Int.ofNat 42859476975863, Int.ofNat 48615996322040,
    Int.negSucc 76051259166794, Int.ofNat 28172493102985, Int.ofNat 26609861216067, Int.negSucc 30947031868853, Int.ofNat 1722599448106, Int.ofNat 14604122796328, Int.negSucc 5394796208648, Int.negSucc 7630750914030,
    Int.ofNat 6997265341324, Int.ofNat 414761780242, Int.negSucc 4497288418792, Int.ofNat 3094922052774, Int.negSucc 354179562854, Int.ofNat 440895345619, Int.ofNat 672757695670, Int.negSucc 3174993589675,
    Int.ofNat 2397635196366, Int.ofNat 1054986279484, Int.negSucc 4182871975174, Int.ofNat 2414079511414, Int.ofNat 3545776000720, Int.negSucc 3846428675543, Int.negSucc 2012886439850, Int.ofNat 3239577900943,
    Int.ofNat 838379492603, Int.negSucc 1986060185168, Int.negSucc 257707383196, Int.ofNat 988670409353, Int.ofNat 47528438152, Int.negSucc 427295900441, Int.ofNat 9914832080, Int.ofNat 170071324002,
    Int.negSucc 20617442879, Int.negSucc 65275038773, Int.ofNat 19222517119, Int.ofNat 23600486919, Int.negSucc 13640599465, Int.negSucc 7524713262, Int.ofNat 6424896515, Int.ofNat 3172588553,
    Int.negSucc 112444946, Int.negSucc 1612638110, Int.negSucc 2075741798, Int.negSucc 282976341, Int.ofNat 580837296, Int.ofNat 435931333, Int.ofNat 257576887, Int.ofNat 64583279,
    Int.negSucc 5454134, Int.negSucc 11036733, Int.negSucc 8859862, Int.negSucc 2996838, Int.negSucc 1113575, Int.negSucc 246096, Int.negSucc 59498, Int.negSucc 9639,
    Int.negSucc 1980, Int.negSucc 506, Int.negSucc 175, Int.negSucc 71, Int.negSucc 20, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 18940389495295, Int.negSucc 38736112508493, Int.ofNat 39665421899863, Int.negSucc 41884689293863, Int.ofNat 42635119056431, Int.negSucc 41404895695341, Int.ofNat 34924126798938, Int.negSucc 22726016835308,
    Int.ofNat 2391114784330, Int.ofNat 25521554706336, Int.negSucc 54069882762302, Int.ofNat 65440151554140, Int.negSucc 40384799490902, Int.negSucc 13958552592937, Int.ofNat 59982485348776, Int.negSucc 54946718421012,
    Int.ofNat 6439311775932, Int.ofNat 36851951017860, Int.negSucc 34341290878244, Int.ofNat 1941837128254, Int.ofNat 17559906445425, Int.negSucc 10408106389170, Int.negSucc 5268147243598, Int.ofNat 6737911279879,
    Int.ofNat 998560830933, Int.negSucc 5401818901743, Int.ofNat 3081721542768, Int.ofNat 2540084816317, Int.negSucc 2833020266384, Int.ofNat 584886921970, Int.negSucc 167809949633, Int.negSucc 319064827288,
    Int.ofNat 507342655836, Int.negSucc 1790359917976, Int.ofNat 1602884759643, Int.ofNat 2848118534577, Int.negSucc 3091033216468, Int.negSucc 2396268017591, Int.ofNat 2915708952972, Int.ofNat 1421848355209,
    Int.negSucc 1920198654476, Int.negSucc 654842539475, Int.ofNat 998516714194, Int.ofNat 238509584199, Int.negSucc 440402021570, Int.negSucc 60887895903, Int.ofNat 173356167556, Int.ofNat 720392672,
    Int.negSucc 61691378043, Int.ofNat 11393423883, Int.ofNat 18020986182, Int.negSucc 6809566656, Int.negSucc 3347458948, Int.negSucc 536518842, Int.ofNat 771211574, Int.ofNat 4524464568,
    Int.ofNat 58010833, Int.negSucc 3296550331, Int.negSucc 1181199252, Int.ofNat 166496891, Int.ofNat 487108847, Int.ofNat 477287090, Int.ofNat 166270348, Int.ofNat 28672947,
    Int.negSucc 8230645, Int.negSucc 14588809, Int.negSucc 5782235, Int.negSucc 2550939, Int.negSucc 614212, Int.negSucc 165023, Int.negSucc 27431, Int.negSucc 5320,
    Int.negSucc 1030, Int.negSucc 335, Int.negSucc 144, Int.negSucc 45, Int.negSucc 16, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 3226855624989, Int.negSucc 6867280223600, Int.ofNat 9058667413886, Int.negSucc 12081404509020, Int.ofNat 16963027341374, Int.negSucc 22238949972528, Int.ofNat 28368175512768, Int.negSucc 32359185860945,
    Int.ofNat 33538502841384, Int.negSucc 27126653981883, Int.ofNat 12103301260148, Int.ofNat 12564230621472, Int.negSucc 35699106186940, Int.ofNat 42198393486002, Int.negSucc 20710793108836, Int.negSucc 15466374856654,
    Int.ofNat 36042666036402, Int.negSucc 23363968586981, Int.negSucc 7729766765403, Int.ofNat 23130188121626, Int.negSucc 12994560645734, Int.negSucc 5665520406672, Int.ofNat 11038515131738, Int.negSucc 3397959971869,
    Int.negSucc 3060829405768, Int.ofNat 2807763347045, Int.ofNat 1147850734514, Int.negSucc 1479650988741, Int.negSucc 1558798754112, Int.ofNat 2351383477919, Int.ofNat 140373270887, Int.negSucc 3011498854657,
    Int.ofNat 1598583711645, Int.ofNat 2078713010632, Int.negSucc 1896963722232, Int.negSucc 500109767776, Int.ofNat 1172427000685, Int.negSucc 539641788286, Int.negSucc 422744696470, Int.ofNat 793292300478,
    Int.ofNat 44333597247, Int.negSucc 613480402054, Int.ofNat 51529812703, Int.ofNat 356983764495, Int.negSucc 40704994764, Int.negSucc 176285344680, Int.ofNat 18979465249, Int.ofNat 81745337574,
    Int.negSucc 10588171272, Int.negSucc 38903884173, Int.ofNat 11150193156, Int.ofNat 18073659432, Int.negSucc 11978493421, Int.negSucc 6762929493, Int.ofNat 8979383058, Int.ofNat 2816706799,
    Int.negSucc 3100011289, Int.negSucc 1890482425, Int.negSucc 905695415, Int.ofNat 257608882, Int.ofNat 702081408, Int.ofNat 320791971, Int.ofNat 114646218, Int.ofNat 10444798,
    Int.negSucc 19531720, Int.negSucc 9811378, Int.negSucc 5366706, Int.negSucc 1417252, Int.negSucc 429417, Int.negSucc 75643, Int.negSucc 14932, Int.negSucc 2275,
    Int.negSucc 623, Int.negSucc 270, Int.negSucc 95, Int.negSucc 38, Int.negSucc 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 7866346422918, Int.ofNat 15460534838334, Int.negSucc 14702946778270, Int.ofNat 13178401773058, Int.negSucc 10741669214539, Int.ofNat 6938328914379, Int.negSucc 1594792716256, Int.negSucc 5467306640814,
    Int.ofNat 13657113200051, Int.negSucc 21659063025241, Int.ofNat 26745513200755, Int.negSucc 25046086697988, Int.ofNat 13629183409286, Int.ofNat 5744671886869, Int.negSucc 22690105585943, Int.ofNat 24552706311765,
    Int.negSucc 7502884847802, Int.negSucc 13836585649177, Int.ofNat 19974963974717, Int.negSucc 6330262663150, Int.negSucc 11130659183416, Int.ofNat 14385091433494, Int.negSucc 4625973798638, Int.negSucc 5804363419196,
    Int.ofNat 7134615559913, Int.negSucc 2507979804102, Int.negSucc 387530869931, Int.ofNat 747014038436, Int.ofNat 54956006085, Int.ofNat 1709598119610, Int.negSucc 4140708676602, Int.ofNat 966102669971,
    Int.ofNat 3932333337848, Int.negSucc 4513684939214, Int.ofNat 240417373570, Int.ofNat 5143512223998, Int.negSucc 3509713353723, Int.negSucc 3566992097228, Int.ofNat 4006324078961, Int.ofNat 1775659030551,
    Int.negSucc 2886305920489, Int.negSucc 670985523935, Int.ofNat 1601753375768, Int.ofNat 187205025713, Int.negSucc 748088418740, Int.negSucc 23577035802, Int.ofNat 313144414661, Int.negSucc 19813011747,
    Int.negSucc 122793468097, Int.ofNat 25691227196, Int.ofNat 44246292925, Int.negSucc 19220612939, Int.negSucc 13225277452, Int.ofNat 8877697814, Int.ofNat 3900256201, Int.negSucc 197789854,
    Int.negSucc 1457234359, Int.negSucc 2584847111, Int.negSucc 402005875, Int.ofNat 762673430, Int.ofNat 487448765, Int.ofNat 280631276, Int.ofNat 61599298, Int.negSucc 16671643,
    Int.negSucc 13959453, Int.negSucc 10304162, Int.negSucc 3011902, Int.negSucc 1043767, Int.negSucc 197667, Int.negSucc 41745, Int.negSucc 5590, Int.negSucc 1185,
    Int.negSucc 459, Int.negSucc 182, Int.negSucc 81, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7158961205942, Int.ofNat 14719355261713, Int.negSucc 14958737012863, Int.ofNat 15921031929250, Int.negSucc 16328330642590, Int.ofNat 17114049995426, Int.negSucc 16401960895006, Int.ofNat 15267872894188,
    Int.negSucc 11197465481909, Int.ofNat 5868315793191, Int.ofNat 2879520056483, Int.negSucc 11288052412358, Int.ofNat 18692802974734, Int.negSucc 18703091403667, Int.ofNat 10482471034414, Int.ofNat 3992551069370,
    Int.negSucc 15071736696627, Int.ofNat 13003501426047, Int.negSucc 794434793321, Int.negSucc 11793775784006, Int.ofNat 10722953665948, Int.negSucc 445895400797, Int.negSucc 8649397082123, Int.ofNat 8644604487926,
    Int.negSucc 866413737855, Int.negSucc 3639506353824, Int.ofNat 4198509749623, Int.negSucc 1314572493237, Int.negSucc 919627769431, Int.negSucc 929081071509, Int.negSucc 31996068584, Int.ofNat 2633790910906,
    Int.negSucc 2583621898662, Int.ofNat 110370884720, Int.ofNat 4481358934009, Int.negSucc 3505937522037, Int.negSucc 3995899523127, Int.ofNat 4440958696988, Int.ofNat 2421894327915, Int.negSucc 3385875403402,
    Int.negSucc 1099766106837, Int.ofNat 1923864731748, Int.ofNat 380380436199, Int.negSucc 891503710112, Int.negSucc 85595179376, Int.ofNat 355338114519, Int.negSucc 6739516673, Int.negSucc 123634535321,
    Int.ofNat 22047524214, Int.ofNat 34077532760, Int.negSucc 12943542606, Int.negSucc 4503918799, Int.ofNat 774889866, Int.negSucc 836678156, Int.ofNat 5532866385, Int.ofNat 906049042,
    Int.negSucc 4246303621, Int.negSucc 1406456302, Int.ofNat 383297391, Int.ofNat 553177990, Int.ofNat 538019694, Int.ofNat 164279891, Int.ofNat 8915483, Int.negSucc 14391723,
    Int.negSucc 17844654, Int.negSucc 5863811, Int.negSucc 2366258, Int.negSucc 484526, Int.negSucc 112453, Int.negSucc 14756, Int.negSucc 2484, Int.negSucc 717,
    Int.negSucc 317, Int.negSucc 159, Int.negSucc 46, Int.negSucc 17, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 344257692909, Int.ofNat 119016348351, Int.negSucc 227819526470, Int.ofNat 1948159243088, Int.negSucc 3052585341578, Int.ofNat 5648785027616, Int.negSucc 7629089156616, Int.ofNat 10505336626450,
    Int.negSucc 12308950288766, Int.ofNat 13424195303710, Int.negSucc 12318739001669, Int.ofNat 8267638555584, Int.negSucc 1708976211503, Int.negSucc 7180999797882, Int.ofNat 13235497576214, Int.negSucc 14530842950529,
    Int.ofNat 6741997721504, Int.ofNat 3895360276160, Int.negSucc 11266027460403, Int.ofNat 8762082121518, Int.ofNat 520404766227, Int.negSucc 6469677613970, Int.ofNat 5707095025354, Int.ofNat 1012375459790,
    Int.negSucc 4459575286544, Int.ofNat 2483013443678, Int.ofNat 1336936397553, Int.negSucc 3623363570437, Int.ofNat 468144300909, Int.ofNat 2686414478828, Int.negSucc 1638488565946, Int.negSucc 1185804438121,
    Int.ofNat 2625863309988, Int.ofNat 243423996826, Int.negSucc 2725854145455, Int.ofNat 86284314132, Int.ofNat 1875416462057, Int.negSucc 118840190304, Int.negSucc 829060859266, Int.ofNat 76234928727,
    Int.ofNat 159149473579, Int.negSucc 43141334462, Int.ofNat 93216060319, Int.ofNat 28015931519, Int.negSucc 123703222780, Int.negSucc 17902152641, Int.ofNat 90682981562, Int.ofNat 5485870581,
    Int.negSucc 56665025004, Int.ofNat 7159797563, Int.ofNat 30957959083, Int.negSucc 13852066051, Int.negSucc 12938693408, Int.ofNat 11891590687, Int.ofNat 4591961981, Int.negSucc 4599993587,
    Int.negSucc 2197162217, Int.negSucc 730799156, Int.ofNat 331917772, Int.ofNat 846627758, Int.ofNat 327236485, Int.ofNat 82367293, Int.negSucc 2532548, Int.negSucc 27215710,
    Int.negSucc 10359223, Int.negSucc 4999728, Int.negSucc 1109758, Int.negSucc 287087, Int.negSucc 39382, Int.negSucc 5924, Int.negSucc 1057, Int.negSucc 493,
    Int.negSucc 287, Int.negSucc 94, Int.negSucc 38, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3436319275097, Int.negSucc 6945420277143, Int.ofNat 6648865262464, Int.negSucc 6432127284679, Int.ofNat 5673096001714, Int.negSucc 4802898303632, Int.ofNat 3098651169285, Int.negSucc 1061574546733,
    Int.negSucc 1958750654397, Int.ofNat 5168275688914, Int.negSucc 8691629663615, Int.ofNat 11137885420946, Int.negSucc 11747938791598, Int.ofNat 9067545050770, Int.negSucc 2903271014121, Int.negSucc 5225904098380,
    Int.ofNat 11864380016198, Int.negSucc 12734326127230, Int.ofNat 6898109281396, Int.ofNat 1958266366573, Int.negSucc 7485141531527, Int.ofNat 6288661266695, Int.negSucc 1389632979025, Int.negSucc 1778270226867,
    Int.ofNat 999256736880, Int.ofNat 1623144751473, Int.negSucc 1430222149397, Int.negSucc 1918966285671, Int.ofNat 4603800453946, Int.negSucc 3048584473925, Int.negSucc 3148292489593, Int.ofNat 6413860233085,
    Int.negSucc 1895418424001, Int.negSucc 3991082235179, Int.ofNat 4992122305506, Int.negSucc 490650208432, Int.negSucc 4667040333139, Int.ofNat 2981442781680, Int.ofNat 2854293154753, Int.negSucc 3039560820639,
    Int.negSucc 1299474591067, Int.ofNat 2050042215819, Int.ofNat 456556464234, Int.negSucc 1096836607085, Int.negSucc 112649283566, Int.ofNat 507318335535, Int.negSucc 641077399, Int.negSucc 213835231792,
    Int.ofNat 29075615962, Int.ofNat 81604291621, Int.negSucc 27136979258, Int.negSucc 25472677410, Int.ofNat 14416588758, Int.ofNat 6393615161, Int.negSucc 2083832144, Int.negSucc 1689380772,
    Int.negSucc 2687541062, Int.negSucc 364395098, Int.ofNat 1072608696, Int.ofNat 524933129, Int.ofNat 237194144, Int.ofNat 36568161, Int.negSucc 34538970, Int.negSucc 16298290,
    Int.negSucc 9835297, Int.negSucc 2371916, Int.negSucc 690215, Int.negSucc 101757, Int.negSucc 15384, Int.negSucc 1628, Int.negSucc 665, Int.negSucc 465,
    Int.negSucc 181, Int.negSucc 79, Int.negSucc 17, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2752817355830, Int.negSucc 5110016576502, Int.ofNat 5872530389712, Int.negSucc 5811886385313, Int.ofNat 6814574651953, Int.negSucc 6873297351130, Int.ofNat 7699482854518, Int.negSucc 7326537854798,
    Int.ofNat 7091066846697, Int.negSucc 5351319551617, Int.ofNat 2913315501024, Int.ofNat 801746799210, Int.negSucc 5363862091363, Int.ofNat 9177922157827, Int.negSucc 11998479688734, Int.ofNat 10328174225887,
    Int.negSucc 5907637649836, Int.negSucc 2326083834604, Int.ofNat 8482651091662, Int.negSucc 10404516867140, Int.ofNat 6841489638048, Int.ofNat 23246591153, Int.negSucc 3264168993022, Int.ofNat 3969063889362,
    Int.negSucc 1231018133518, Int.ofNat 26495046021, Int.negSucc 1978237791517, Int.ofNat 2051488350297, Int.negSucc 921183128236, Int.negSucc 3815012203919, Int.ofNat 6709892098143, Int.negSucc 751202184432,
    Int.negSucc 5489097982518, Int.ofNat 6041439464969, Int.negSucc 666116928910, Int.negSucc 7080688846099, Int.ofNat 4923128220428, Int.ofNat 4944775516753, Int.negSucc 5263021947226, Int.negSucc 2456467442134,
    Int.ofNat 3598458580173, Int.ofNat 907274813974, Int.negSucc 1892060736237, Int.negSucc 226848682068, Int.ofNat 827257985328, Int.ofNat 4408649903, Int.negSucc 311329984155, Int.ofNat 40019117613,
    Int.ofNat 97138715107, Int.negSucc 29064896841, Int.negSucc 20194085423, Int.ofNat 8504334933, Int.ofNat 739371390, Int.ofNat 4174394171, Int.ofNat 1292654352, Int.negSucc 5129041744,
    Int.negSucc 1551619429, Int.ofNat 962801632, Int.ofNat 666802207, Int.ofNat 504898925, Int.ofNat 123470704, Int.negSucc 30080792, Int.negSucc 21899656, Int.negSucc 17971334,
    Int.negSucc 4727123, Int.negSucc 1560702, Int.negSucc 249210, Int.negSucc 40538, Int.negSucc 3067, Int.negSucc 730, Int.negSucc 660, Int.negSucc 317,
    Int.negSucc 157, Int.negSucc 37, Int.negSucc 13, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1559435555587, Int.ofNat 2819237049491, Int.negSucc 2767211163102, Int.ofNat 2000162617898, Int.negSucc 1583214124802, Int.ofNat 140353173301, Int.ofNat 695791919239, Int.negSucc 2916110919704,
    Int.ofNat 3997144690319, Int.negSucc 6543807517356, Int.ofNat 7016658337803, Int.negSucc 8381242283235, Int.ofNat 6612660904796, Int.negSucc 4742349864134, Int.ofNat 45993840685, Int.ofNat 4506836043730,
    Int.negSucc 8102678132815, Int.ofNat 9331076712076, Int.negSucc 5378095494402, Int.ofNat 624371736404, Int.ofNat 5467728145494, Int.negSucc 6230957118374, Int.ofNat 3623936094174, Int.ofNat 144538143053,
    Int.negSucc 3263275386564, Int.ofNat 940366187664, Int.ofNat 718188744443, Int.negSucc 1173187895707, Int.negSucc 632098955549, Int.ofNat 4142111190452, Int.negSucc 1169288370538, Int.negSucc 3675701846528,
    Int.ofNat 4147127408988, Int.negSucc 833901765272, Int.negSucc 5017235374478, Int.ofNat 4364600543361, Int.ofNat 3619074840704, Int.negSucc 4636606731248, Int.negSucc 1773262766383, Int.ofNat 3071847917917,
    Int.ofNat 585504147087, Int.negSucc 1488161157395, Int.negSucc 85462599753, Int.ofNat 547810972435, Int.negSucc 46708978353, Int.negSucc 138407538743, Int.ofNat 46019649456, Int.ofNat 1458234384,
    Int.negSucc 15868120574, Int.ofNat 25643518686, Int.negSucc 7094494726, Int.negSucc 17192039839, Int.ofNat 13197805135, Int.ofNat 6920784098, Int.negSucc 7028685111, Int.negSucc 2820049090,
    Int.ofNat 171905922, Int.ofNat 576056367, Int.ofNat 892560543, Int.ofNat 278189083, Int.ofNat 4873064, Int.negSucc 22239400, Int.negSucc 30362821, Int.negSucc 8772085,
    Int.negSucc 3321772, Int.negSucc 574240, Int.negSucc 103364, Int.negSucc 7383, Int.negSucc 554, Int.negSucc 760, Int.negSucc 504, Int.negSucc 286,
    Int.negSucc 78, Int.negSucc 30, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2345006048826, Int.ofNat 4144196594152, Int.negSucc 4951807837172, Int.ofNat 4656831588255, Int.negSucc 5581599870060, Int.ofNat 5370426031388, Int.negSucc 6049659094751, Int.ofNat 5560495288847,
    Int.negSucc 5389209392356, Int.ofNat 4149941264404, Int.negSucc 2557123967783, Int.ofNat 480750145762, Int.ofNat 2216652520592, Int.negSucc 3914653521834, Int.ofNat 5604648822297, Int.negSucc 4464016868594,
    Int.ofNat 2729563449265, Int.ofNat 1258250526855, Int.negSucc 4004953306551, Int.ofNat 4753273846016, Int.negSucc 2674136112796, Int.negSucc 1946070414905, Int.ofNat 4320411923560, Int.negSucc 4128229261997,
    Int.negSucc 146862503175, Int.ofNat 4421293778558, Int.negSucc 4455674905646, Int.ofNat 884165922640, Int.ofNat 4392068444012, Int.negSucc 4945860384165, Int.negSucc 12562505855, Int.ofNat 4302388598736,
    Int.negSucc 3738317455815, Int.negSucc 1237790447267, Int.ofNat 3975736541222, Int.negSucc 1034573461932, Int.negSucc 2012909026131, Int.ofNat 1599603213741, Int.ofNat 175209137186, Int.negSucc 1193966263711,
    Int.ofNat 623812399367, Int.ofNat 639379362266, Int.negSucc 667800428579, Int.negSucc 265262088603, Int.ofNat 456029384350, Int.ofNat 75283465106, Int.negSucc 253501507960, Int.ofNat 5126926345,
    Int.ofNat 120209276626, Int.negSucc 27954297162, Int.negSucc 45439866842, Int.ofNat 21626066314, Int.ofNat 12860280997, Int.negSucc 6777485197, Int.negSucc 3120441333, Int.negSucc 1625469710,
    Int.ofNat 6559250, Int.ofNat 1349347891, Int.ofNat 505680505, Int.ofNat 100142344, Int.negSucc 7316390, Int.negSucc 47025096, Int.negSucc 15110945, Int.negSucc 6664797,
    Int.negSucc 1243687, Int.negSucc 249713, Int.negSucc 19756, Int.negSucc 102, Int.negSucc 535, Int.negSucc 706, Int.negSucc 484, Int.negSucc 150,
    Int.negSucc 63, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2563412945992, Int.negSucc 4883893917351, Int.ofNat 4842366867562, Int.negSucc 4295237341662, Int.ofNat 3897758720049, Int.negSucc 2967282283408, Int.ofNat 2118924209863, Int.negSucc 804827860846,
    Int.negSucc 425851351599, Int.ofNat 1803579682981, Int.negSucc 2930886828731, Int.ofNat 3570262088823, Int.negSucc 3705812329136, Int.ofNat 2774729591108, Int.negSucc 1518042059742, Int.negSucc 383836003715,
    Int.ofNat 1471121508399, Int.negSucc 1574542197616, Int.ofNat 164028175378, Int.ofNat 2339481720944, Int.negSucc 3642622793210, Int.ofNat 3114707493401, Int.ofNat 697549279022, Int.negSucc 5176362482741,
    Int.ofNat 6845389705426, Int.negSucc 4311932235492, Int.negSucc 2863186217940, Int.ofNat 8196989233442, Int.negSucc 7047957194126, Int.ofNat 386710324635, Int.ofNat 7717702284883, Int.negSucc 7755746929088,
    Int.negSucc 315477812134, Int.ofNat 6003938254356, Int.negSucc 5510431415223, Int.negSucc 227990722476, Int.ofNat 6176215822116, Int.negSucc 3365633105211, Int.negSucc 4069222639422, Int.ofNat 3715434799841,
    Int.ofNat 1925320007774, Int.negSucc 2559336618573, Int.negSucc 673992590736, Int.ofNat 1367588535513, Int.ofNat 143477344600, Int.negSucc 612959055145, Int.ofNat 23016618418, Int.ofNat 232702143358,
    Int.negSucc 45824892298, Int.negSucc 68848935859, Int.ofNat 24633407074, Int.ofNat 13182387285, Int.negSucc 2707134691, Int.negSucc 793934533, Int.negSucc 4538797088, Int.negSucc 1270923237,
    Int.ofNat 1731021035, Int.ofNat 772168643, Int.ofNat 295552759, Int.ofNat 39610335, Int.negSucc 65656445, Int.negSucc 24019279, Int.negSucc 12625744, Int.negSucc 2535482,
    Int.negSucc 567997, Int.negSucc 51806, Int.ofNat 166, Int.ofNat 397, Int.negSucc 811, Int.negSucc 744, Int.negSucc 275, Int.negSucc 125,
    Int.negSucc 22, Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1488319986639, Int.negSucc 3754928138752, Int.ofNat 3189035187893, Int.negSucc 4161978223308, Int.ofNat 3713852713146, Int.negSucc 4722465386348, Int.ofNat 4194792385991, Int.negSucc 4909519895615,
    Int.ofNat 4054695106422, Int.negSucc 4051307919320, Int.ofNat 2783652395945, Int.negSucc 1866736028656, Int.ofNat 656636258144, Int.ofNat 653575348138, Int.negSucc 659156577792, Int.ofNat 1229828643680,
    Int.ofNat 579515924309, Int.negSucc 838763057434, Int.ofNat 2218831200009, Int.negSucc 1081176392536, Int.negSucc 1445061267650, Int.ofNat 3901501123254, Int.negSucc 6737309813821, Int.ofNat 3967401940765,
    Int.ofNat 443223634520, Int.negSucc 6630216300993, Int.ofNat 9885899747438, Int.negSucc 4288013385947, Int.negSucc 3182040372695, Int.ofNat 9983497334198, Int.negSucc 8718586330388, Int.negSucc 2636623949653,
    Int.ofNat 8949466554722, Int.negSucc 6486816835764, Int.negSucc 868450085706, Int.ofNat 8955331712523, Int.negSucc 5209119486400, Int.negSucc 6381747802474, Int.ofNat 6076581148656, Int.ofNat 3084204995256,
    Int.negSucc 4184573727595, Int.negSucc 1041955525577, Int.ofNat 2144120882620, Int.ofNat 190948790392, Int.negSucc 875559160640, Int.ofNat 43809295333, Int.ofNat 279840858046, Int.negSucc 55373453643,
    Int.negSucc 56911564385, Int.ofNat 18399833048, Int.negSucc 1175578478, Int.ofNat 6033751712, Int.ofNat 5953960337, Int.negSucc 8240679297, Int.negSucc 3299315337, Int.ofNat 1780378245,
    Int.ofNat 976244703, Int.ofNat 634151853, Int.ofNat 142252099, Int.negSucc 79705895, Int.negSucc 34827035, Int.negSucc 22614595, Int.negSucc 4876378, Int.negSucc 1216505,
    Int.negSucc 126874, Int.negSucc 1517, Int.ofNat 2554, Int.negSucc 574, Int.negSucc 1021, Int.negSucc 469, Int.negSucc 234, Int.negSucc 45,
    Int.negSucc 17, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 837254725214, Int.ofNat 1634629784764, Int.negSucc 1366560408476, Int.ofNat 1130344187391, Int.negSucc 445783968930, Int.ofNat 145961848930, Int.ofNat 999478403191, Int.negSucc 1134345731755,
    Int.ofNat 2585241961160, Int.negSucc 2166650842682, Int.ofNat 3447220404955, Int.negSucc 2049107580679, Int.ofNat 2508765828699, Int.negSucc 219038538178, Int.negSucc 295378409175, Int.ofNat 2062013648888,
    Int.negSucc 2470463226879, Int.ofNat 1358951399738, Int.negSucc 388764312766, Int.negSucc 3413799283553, Int.ofNat 3936768592558, Int.negSucc 4758334849937, Int.ofNat 1295860380533, Int.ofNat 3890444090058,
    Int.negSucc 6424784706083, Int.ofNat 7574891189906, Int.negSucc 940988121155, Int.negSucc 5974525200836, Int.ofNat 8516473868221, Int.negSucc 6204525299805, Int.negSucc 4216692654039, Int.ofNat 9595542932912,
    Int.negSucc 4693411645577, Int.negSucc 2377766167443, Int.ofNat 8281184436577, Int.negSucc 4713171004817, Int.negSucc 6274891819878, Int.ofNat 6318000147859, Int.ofNat 2969258982559, Int.negSucc 4415264844826,
    Int.negSucc 856408261800, Int.ofNat 2131968517035, Int.ofNat 42037005432, Int.negSucc 733294974917, Int.ofNat 111050960380, Int.ofNat 139504008986, Int.negSucc 62416001069, Int.ofNat 30077259613,
    Int.ofNat 3036400155, Int.negSucc 39679638610, Int.ofNat 18639689243, Int.ofNat 18097849609, Int.negSucc 11836282728, Int.negSucc 5710704451, Int.ofNat 1145578769, Int.ofNat 924997328,
    Int.ofNat 1148363341, Int.ofNat 328647445, Int.negSucc 76212333, Int.negSucc 45004322, Int.negSucc 38342448, Int.negSucc 8866994, Int.negSucc 2458906, Int.negSucc 287719,
    Int.negSucc 9692, Int.ofNat 6473, Int.ofNat 444, Int.negSucc 1194, Int.negSucc 747, Int.negSucc 409, Int.negSucc 89, Int.negSucc 36,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2383249916456, Int.ofNat 5740378725399, Int.negSucc 4572833320109, Int.ofNat 5307291680239, Int.negSucc 3881195237597, Int.ofNat 4203419765402, Int.negSucc 2418165699119, Int.ofNat 2088799796368,
    Int.ofNat 25399764025, Int.negSucc 1111847216147, Int.ofNat 3116942083593, Int.negSucc 4585004035192, Int.ofNat 5412994707569, Int.negSucc 6190395588281, Int.ofNat 4525680882839, Int.negSucc 3461435115960,
    Int.negSucc 634346296980, Int.ofNat 2942714418559, Int.negSucc 6103821233140, Int.ofNat 6364955738710, Int.negSucc 3950827161738, Int.ofNat 441959151175, Int.ofNat 5331290438652, Int.negSucc 6787455622027,
    Int.ofNat 5820538803704, Int.negSucc 544275806700, Int.negSucc 6100046040401, Int.ofNat 7056409203003, Int.negSucc 4228121159429, Int.negSucc 3012203644307, Int.ofNat 7869764149042, Int.negSucc 3951832329751,
    Int.negSucc 2135146015227, Int.ofNat 5848447951384, Int.negSucc 3686849669731, Int.negSucc 3464455228754, Int.ofNat 4692604015337, Int.ofNat 775109325390, Int.negSucc 2776422805739, Int.ofNat 445806095545,
    Int.ofNat 843474853863, Int.negSucc 555641338072, Int.ofNat 96324463133, Int.ofNat 306663121840, Int.negSucc 305348182597, Int.negSucc 87416929343, Int.ofNat 226622266659, Int.negSucc 15968642479,
    Int.negSucc 107706094946, Int.ofNat 32407042780, Int.ofNat 34623404637, Int.negSucc 13949837620, Int.negSucc 7529049881, Int.negSucc 548917428, Int.ofNat 330255577, Int.ofNat 1840463996,
    Int.ofNat 624549510, Int.negSucc 34120054, Int.negSucc 49064382, Int.negSucc 61590537, Int.negSucc 15273662, Int.negSucc 4703889, Int.negSucc 606419, Int.negSucc 33943,
    Int.ofNat 12457, Int.ofNat 2939, Int.negSucc 1026, Int.negSucc 1100, Int.negSucc 672, Int.negSucc 167, Int.negSucc 73, Int.negSucc 7,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3958372462782, Int.ofNat 7768789101623, Int.negSucc 8314912106212, Int.ofNat 8476857586936, Int.negSucc 9340546854054, Int.ofNat 9547645883870, Int.negSucc 10419511244815, Int.ofNat 10183129865241,
    Int.negSucc 10459275789038, Int.ofNat 9102805105208, Int.negSucc 7994856999532, Int.ofNat 4997896726176, Int.negSucc 2087246785466, Int.negSucc 2098581705781, Int.ofNat 5840302787232, Int.negSucc 8948952022483,
    Int.ofNat 10633715692202, Int.negSucc 9366155809778, Int.ofNat 6253412735174, Int.negSucc 290731861326, Int.negSucc 5347213232360, Int.ofNat 9514665905575, Int.negSucc 9823072568113, Int.ofNat 5276860063641,
    Int.ofNat 1387831245618, Int.negSucc 7665665396693, Int.ofNat 9058038958913, Int.negSucc 4522748502624, Int.negSucc 2550453449700, Int.ofNat 7385493592898, Int.negSucc 6038566454741, Int.negSucc 200977885927,
    Int.ofNat 5272762682710, Int.negSucc 4469647261682, Int.negSucc 61569569, Int.ofNat 3130606905420, Int.negSucc 3097705186418, Int.negSucc 5164034665, Int.ofNat 3062658822074, Int.negSucc 1656696574957,
    Int.negSucc 1800225954597, Int.ofNat 1701688356917, Int.ofNat 720741577741, Int.negSucc 1109120438008, Int.negSucc 159629839752, Int.ofNat 545197255485, Int.negSucc 29306301307, Int.negSucc 202290613172,
    Int.ofNat 43491152944, Int.ofNat 51720746737, Int.negSucc 13088342004, Int.negSucc 7120721024, Int.negSucc 3584546654, Int.negSucc 1160713017, Int.ofNat 2662686382, Int.ofNat 1043006794,
    Int.ofNat 75919780, Int.negSucc 37581149, Int.negSucc 93793764, Int.negSucc 24963912, Int.negSucc 8539501, Int.negSucc 1195318, Int.negSucc 91987, Int.ofNat 20185,
    Int.ofNat 7895, Int.negSucc 151, Int.negSucc 1478, Int.negSucc 1026, Int.negSucc 298, Int.negSucc 139, Int.negSucc 14, Int.negSucc 5,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4183965515811, Int.negSucc 7927802836627, Int.ofNat 7699833427980, Int.negSucc 6516155342221, Int.ofNat 5560260831470, Int.negSucc 3464438988147, Int.ofNat 1676363336643, Int.ofNat 1399686321358,
    Int.negSucc 3923969889407, Int.ofNat 7577369141493, Int.negSucc 10164455139666, Int.ofNat 13098571532635, Int.negSucc 14244943080961, Int.ofNat 14306836572026, Int.negSucc 12203915751134, Int.ofNat 7750543635048,
    Int.negSucc 2217043540929, Int.negSucc 5066532698979, Int.ofNat 10290329228476, Int.negSucc 14004346772081, Int.ofNat 12821686156237, Int.negSucc 7375497404504, Int.negSucc 286015548838, Int.ofNat 9058190534107,
    Int.negSucc 12263214288674, Int.ofNat 10346238063289, Int.negSucc 2926749670502, Int.negSucc 6864221961235, Int.ofNat 10151421622104, Int.negSucc 7759512109727, Int.ofNat 122687298783, Int.ofNat 8245752217507,
    Int.negSucc 7142760032904, Int.ofNat 1050061231468, Int.ofNat 3703474074567, Int.negSucc 6895570817158, Int.ofNat 2204592082310, Int.ofNat 6501315260223, Int.negSucc 4616151763547, Int.negSucc 3674845634814,
    Int.ofNat 3865797977701, Int.ofNat 1400278675384, Int.negSucc 2221333937037, Int.negSucc 303197001404, Int.ofNat 966021708265, Int.negSucc 28174970639, Int.negSucc 310828534007, Int.ofNat 48546767215,
    Int.ofNat 63006495598, Int.negSucc 8207390345, Int.negSucc 2402028039, Int.negSucc 8017483618, Int.negSucc 3894847528, Int.ofNat 3505702315, Int.ofNat 1572357183, Int.ofNat 289237211,
    Int.ofNat 3205648, Int.negSucc 135475515, Int.negSucc 38769139, Int.negSucc 14746925, Int.negSucc 2216304, Int.negSucc 213270, Int.ofNat 28200, Int.ofNat 16582,
    Int.ofNat 1930, Int.negSucc 1771, Int.negSucc 1451, Int.negSucc 503, Int.negSucc 251, Int.negSucc 29, Int.negSucc 11, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7503260760646, Int.negSucc 14687795244562, Int.ofNat 15445348062815, Int.negSucc 15601479660192, Int.ofNat 16486821550493, Int.negSucc 16877149927239, Int.ofNat 17249271925516, Int.negSucc 17311203563597,
    Int.ofNat 16196157162356, Int.negSucc 15092587085198, Int.ofNat 11475041779821, Int.negSucc 8483274395755, Int.ofNat 2170854882732, Int.ofNat 2413227893161, Int.negSucc 9478822216558, Int.ofNat 13367718580922,
    Int.negSucc 16655349119121, Int.ofNat 16148288502130, Int.negSucc 11385733626895, Int.ofNat 5203700202650, Int.ofNat 5169396269968, Int.negSucc 11334404130256, Int.ofNat 15774655733445, Int.negSucc 13197178868788,
    Int.ofNat 4093286370940, Int.ofNat 4332737071776, Int.negSucc 13414978958990, Int.ofNat 12592854445524, Int.negSucc 4439689379109, Int.negSucc 3819795096080, Int.ofNat 12289082533210, Int.negSucc 8925276117400,
    Int.negSucc 1858579691347, Int.ofNat 6719279388191, Int.negSucc 8416532030180, Int.ofNat 2230709194732, Int.ofNat 9627705152874, Int.negSucc 6855542573099, Int.negSucc 5861156236318, Int.ofNat 6085902029510,
    Int.ofNat 2304892638489, Int.negSucc 3482979363393, Int.negSucc 522731691735, Int.ofNat 1439938806765, Int.negSucc 9092065419, Int.negSucc 414475930980, Int.ofNat 46528173878, Int.ofNat 61145989307,
    Int.ofNat 736229116, Int.ofNat 8664931584, Int.negSucc 13588513985, Int.negSucc 8114393280, Int.ofNat 4204938759, Int.ofNat 2166999730, Int.ofNat 641746912, Int.ofNat 90654762,
    Int.negSucc 185660637, Int.negSucc 57277460, Int.negSucc 24274313, Int.negSucc 3884039, Int.negSucc 442310, Int.ofNat 33376, Int.ofNat 30504, Int.ofNat 5797,
    Int.negSucc 1782, Int.negSucc 1877, Int.negSucc 806, Int.negSucc 432, Int.negSucc 56, Int.negSucc 24, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5024100841163, Int.ofNat 8279316084183, Int.negSucc 9214562564675, Int.ofNat 6524565195428, Int.negSucc 6571480055393, Int.ofNat 2816276057271, Int.negSucc 1844052449555, Int.negSucc 2923569954583,
    Int.ofNat 4887312945053, Int.negSucc 9993479449188, Int.ofNat 12379139653741, Int.negSucc 16111787377966, Int.ofNat 17509190975917, Int.negSucc 17284547926165, Int.ofNat 15829780526877, Int.negSucc 9818672672057,
    Int.ofNat 4893083654180, Int.ofNat 4857226466203, Int.negSucc 10345693475768, Int.ofNat 16265403000951, Int.negSucc 16525909688821, Int.ofNat 11056200460741, Int.negSucc 4281388787352, Int.negSucc 7936329466712,
    Int.ofNat 13097269849475, Int.negSucc 14539933184293, Int.ofNat 9139308426081, Int.ofNat 3971659443643, Int.negSucc 10116483819845, Int.ofNat 12800519895593, Int.negSucc 6725748154795, Int.negSucc 7193678648755,
    Int.ofNat 10168150955590, Int.negSucc 6446761135114, Int.negSucc 344596187443, Int.ofNat 11150882117687, Int.negSucc 7326591120548, Int.negSucc 7801915847944, Int.ofNat 7730786877943, Int.ofNat 3297481426213,
    Int.negSucc 4664336313083, Int.negSucc 797244557340, Int.ofNat 1903338303670, Int.ofNat 23877773411, Int.negSucc 495497964785, Int.ofNat 39637562932, Int.ofNat 40602349058, Int.ofNat 12515398044,
    Int.ofNat 27382142810, Int.negSucc 19726514615, Int.negSucc 13857631520, Int.ofNat 4570330905, Int.ofNat 2746345598, Int.ofNat 1161816906, Int.ofNat 243449110, Int.negSucc 241477526,
    Int.negSucc 80590362, Int.negSucc 38152193, Int.negSucc 6457441, Int.negSucc 840431, Int.ofNat 30463, Int.ofNat 51313, Int.ofNat 12036, Int.negSucc 1240,
    Int.negSucc 2172, Int.negSucc 1222, Int.negSucc 702, Int.negSucc 104, Int.negSucc 47, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7625393350269, Int.ofNat 14869835599508, Int.negSucc 15635782452188, Int.ofNat 15759183610318, Int.negSucc 16526309360495, Int.ofNat 17009761860698, Int.negSucc 17085666634090, Int.ofNat 17476998091354,
    Int.negSucc 15884337051451, Int.ofNat 15442668751626, Int.negSucc 11234629205961, Int.ofNat 9224315825713, Int.negSucc 2325867712493, Int.negSucc 1243634377139, Int.ofNat 8822486347276, Int.negSucc 12307045043766,
    Int.ofNat 16081251525564, Int.negSucc 16402989902606, Int.ofNat 12027318499759, Int.negSucc 7476238169835, Int.negSucc 3234809950304, Int.ofNat 8977997771764, Int.negSucc 15050786865582, Int.ofNat 14486202490180,
    Int.negSucc 6613705916013, Int.negSucc 450115435970, Int.ofNat 11664075172930, Int.negSucc 13328377603180, Int.ofNat 7565278645253, Int.negSucc 440673148789, Int.negSucc 11308205375404, Int.ofNat 11161049956903,
    Int.negSucc 1683527080003, Int.negSucc 4327595936517, Int.ofNat 10293344519362, Int.negSucc 5668022262998, Int.negSucc 8901836223007, Int.ofNat 8272058770518, Int.ofNat 4178400270416, Int.negSucc 5526781347530,
    Int.negSucc 1086143789480, Int.ofNat 2296610542314, Int.ofNat 61185210965, Int.negSucc 545117238704, Int.ofNat 32723315107, Int.ofNat 529307634, Int.ofNat 24828273181, Int.ofNat 53643874368,
    Int.negSucc 25666641657, Int.negSucc 20895799568, Int.ofNat 4436814274, Int.ofNat 3206116642, Int.ofNat 1860906101, Int.ofNat 477758859, Int.negSucc 298189884, Int.negSucc 108108993,
    Int.negSucc 57340665, Int.negSucc 10213885, Int.negSucc 1484089, Int.ofNat 11849, Int.ofNat 80699, Int.ofNat 21151, Int.ofNat 183, Int.negSucc 2148,
    Int.negSucc 1747, Int.negSucc 1080, Int.negSucc 185, Int.negSucc 89, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4372028586122, Int.negSucc 6730784204803, Int.ofNat 8056039602493, Int.negSucc 5280142972016, Int.ofNat 5874614275336, Int.negSucc 2229757769123, Int.ofNat 1967613835046, Int.ofNat 2466558812118,
    Int.negSucc 3626111243739, Int.ofNat 8238246150955, Int.negSucc 9955008229672, Int.ofNat 13279234494017, Int.negSucc 14563147003469, Int.ofNat 14438321156043, Int.negSucc 13836097425389, Int.ofNat 8726003368004,
    Int.negSucc 5467856665303, Int.negSucc 3027180689578, Int.ofNat 7269184650991, Int.negSucc 12963524340207, Int.ofNat 14025240375123, Int.negSucc 10229958166476, Int.ofNat 5842837077081, Int.ofNat 4765599103558,
    Int.negSucc 9475163334782, Int.ofNat 12484000585896, Int.negSucc 9842369566462, Int.negSucc 836997272805, Int.ofNat 6405079765974, Int.negSucc 11217107034740, Int.ofNat 8240490719291, Int.ofNat 3591745086252,
    Int.negSucc 7582727623645, Int.ofNat 7241779970494, Int.negSucc 2437375282817, Int.negSucc 8772863306544, Int.ofNat 7491148879680, Int.ofNat 4747704881337, Int.negSucc 5884480678537, Int.negSucc 1343219452181,
    Int.ofNat 2576037174629, Int.ofNat 93095137034, Int.negSucc 567397030040, Int.ofNat 31240297052, Int.negSucc 53536949992, Int.ofNat 34932310793, Int.ofNat 85543070730, Int.negSucc 30652997284,
    Int.negSucc 28735289597, Int.ofNat 3722772126, Int.ofNat 3442288404, Int.ofNat 2725403113, Int.ofNat 802386224, Int.negSucc 349829476, Int.negSucc 138434158, Int.negSucc 82515794,
    Int.negSucc 15403176, Int.negSucc 2457834, Int.negSucc 32326, Int.ofNat 120266, Int.ofNat 33529, Int.ofNat 2807, Int.negSucc 1589, Int.negSucc 2351,
    Int.negSucc 1563, Int.negSucc 314, Int.negSucc 161, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5557879831305, Int.negSucc 10812596391277, Int.ofNat 11389383614550, Int.negSucc 11480960374971, Int.ofNat 12024056290402, Int.negSucc 12446180117053, Int.ofNat 12432142243314, Int.negSucc 12899903975009,
    Int.ofNat 11611580885401, Int.negSucc 11615445738933, Int.ofNat 8373302682100, Int.negSucc 7348705902017, Int.ofNat 2109651309920, Int.ofNat 87010363480, Int.negSucc 5873291252748, Int.ofNat 8326741320290,
    Int.negSucc 11422070227699, Int.ofNat 12116889159439, Int.negSucc 9262800737822, Int.ofNat 6702665436526, Int.ofNat 1162118719407, Int.negSucc 5187695866428, Int.ofNat 10421446515183, Int.negSucc 10983860944363,
    Int.ofNat 6096652787815, Int.negSucc 1726886159500, Int.negSucc 7167183546408, Int.ofNat 9483755000995, Int.negSucc 6844389239043, Int.ofNat 2616112486223, Int.ofNat 6899131234633, Int.negSucc 8353957543914,
    Int.ofNat 3091104884301, Int.ofNat 1130412014524, Int.negSucc 7402889195789, Int.ofNat 5575321321580, Int.ofNat 4867787013820, Int.negSucc 5649481931933, Int.negSucc 1530129364077, Int.ofNat 2714858251818,
    Int.ofNat 114942148153, Int.negSucc 576414273183, Int.ofNat 38717238107, Int.negSucc 110249183951, Int.ofNat 40472850405, Int.ofNat 119454544193, Int.negSucc 34149461807, Int.negSucc 36691410876,
    Int.ofNat 2476347943, Int.ofNat 3382463805, Int.ofNat 3712326190, Int.ofNat 1214007586, Int.negSucc 390422047, Int.negSucc 169452311, Int.negSucc 113825301, Int.negSucc 22183815,
    Int.negSucc 3840631, Int.negSucc 113508, Int.ofNat 171356, Int.ofNat 49470, Int.ofNat 6866, Int.negSucc 314, Int.negSucc 2965, Int.negSucc 2123,
    Int.negSucc 513, Int.negSucc 280, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2968118735752, Int.ofNat 4439955782741, Int.negSucc 5499543331586, Int.ofNat 3518057656356, Int.negSucc 4111885669620, Int.ofNat 1579068573777, Int.negSucc 1614401844400, Int.negSucc 1412293726030,
    Int.ofNat 1994315941911, Int.negSucc 5114785648658, Int.ofNat 6155676099251, Int.negSucc 8424761007129, Int.ofNat 9360905400361, Int.negSucc 9385928824412, Int.ofNat 9304928754273, Int.negSucc 6062866387706,
    Int.ofNat 4331596552674, Int.ofNat 1255370148255, Int.negSucc 3897010777527, Int.ofNat 7961300478802, Int.negSucc 9095313479095, Int.ofNat 7155934986169, Int.negSucc 4948077400323, Int.negSucc 1927718519883,
    Int.ofNat 5141971554762, Int.negSucc 8004832048217, Int.ofNat 7279224754717, Int.negSucc 905892929029, Int.negSucc 2712743841960, Int.ofNat 7024418510240, Int.negSucc 6329354981703, Int.negSucc 692606532343,
    Int.ofNat 3718455195001, Int.negSucc 5167189392457, Int.ofNat 3060463462680, Int.ofNat 4503291463070, Int.negSucc 4854338445726, Int.negSucc 1623050328912, Int.ofNat 2697980719374, Int.ofNat 129038924274,
    Int.negSucc 587730292981, Int.ofNat 54996489736, Int.negSucc 155453474086, Int.ofNat 40164043549, Int.ofNat 150639733668, Int.negSucc 35969186249, Int.negSucc 44011685620, Int.ofNat 889374298,
    Int.ofNat 3014605290, Int.ofNat 4750825405, Int.ofNat 1693958444, Int.negSucc 415552737, Int.negSucc 198631815, Int.negSucc 150665180, Int.negSucc 30551590, Int.negSucc 5685825,
    Int.negSucc 243269, Int.ofNat 234787, Int.ofNat 69278, Int.ofNat 12427, Int.ofNat 1740, Int.negSucc 3476, Int.negSucc 2687, Int.negSucc 804,
    Int.negSucc 466, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3245406067839, Int.ofNat 6318833531472, Int.negSucc 6652860732476, Int.ofNat 6724680937648, Int.negSucc 7033669410850, Int.ofNat 7325814148986, Int.negSucc 7300402226307, Int.ofNat 7661248225724,
    Int.negSucc 6882940782359, Int.ofNat 7022163252402, Int.negSucc 5094669236279, Int.ofNat 4663984981191, Int.negSucc 1551956295544, Int.ofNat 399963430777, Int.ofNat 3082492300708, Int.negSucc 4535070344908,
    Int.ofNat 6533058795708, Int.negSucc 7184524026804, Int.ofNat 5747985917457, Int.negSucc 4589710508250, Int.ofNat 39986838113, Int.ofNat 2278369812789, Int.negSucc 5727823857851, Int.ofNat 6550754310321,
    Int.negSucc 4245340969933, Int.ofNat 2106010494518, Int.ofNat 3290486285701, Int.negSucc 5166035594037, Int.ofNat 4565304134916, Int.negSucc 2729801980473, Int.negSucc 2973045994077, Int.ofNat 4551530072500,
    Int.negSucc 2680448373218, Int.ofNat 637883314790, Int.ofNat 3728574080618, Int.negSucc 3650010084593, Int.negSucc 1612351691462, Int.ofNat 2519226343425, Int.ofNat 142161510726, Int.negSucc 608718946221,
    Int.ofNat 76107221610, Int.negSucc 176686284594, Int.ofNat 34062803514, Int.ofNat 174234855256, Int.negSucc 36265668533, Int.negSucc 50007426651, Int.negSucc 732646981, Int.ofNat 2401508984,
    Int.ofNat 5749926664, Int.ofNat 2207893234, Int.negSucc 423800651, Int.negSucc 223480361, Int.negSucc 191540283, Int.negSucc 40277635, Int.negSucc 7997566, Int.negSucc 430900,
    Int.ofNat 310474, Int.ofNat 93341, Int.ofNat 19344, Int.ofNat 4433, Int.negSucc 3741, Int.negSucc 3131, Int.negSucc 1209, Int.negSucc 746,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1659807067130, Int.negSucc 2466443748814, Int.ofNat 3088483080617, Int.negSucc 1979355547936, Int.ofNat 2352595195543, Int.negSucc 953107505382, Int.ofNat 1022326213631, Int.ofNat 637036117804,
    Int.negSucc 916006623079, Int.ofNat 2625433256850, Int.negSucc 3189604619491, Int.ofNat 4453265041858, Int.negSucc 5025357826791, Int.ofNat 5106022096383, Int.negSucc 5198853623992, Int.ofNat 3529867739334,
    Int.negSucc 2740146829297, Int.negSucc 260201769289, Int.ofNat 1676283160003, Int.negSucc 4034206033979, Int.ofNat 4879324365747, Int.negSucc 4143742224402, Int.ofNat 3254723070905, Int.ofNat 354022335907,
    Int.negSucc 2169645848685, Int.ofNat 4156576079160, Int.negSucc 4277187772432, Int.ofNat 1294104125135, Int.ofNat 577704137693, Int.negSucc 3410995984019, Int.ofNat 3704554565810, Int.negSucc 560878117546,
    Int.negSucc 1100050777735, Int.ofNat 2704650383053, Int.negSucc 2275198913978, Int.negSucc 1499838755191, Int.ofNat 2186372484263, Int.ofNat 160403610077, Int.negSucc 633315978875, Int.ofNat 95769721680,
    Int.negSucc 167452445404, Int.ofNat 23388754241, Int.ofNat 186349114612, Int.negSucc 35393500857, Int.negSucc 54152924717, Int.negSucc 2040958673, Int.ofNat 1672785598, Int.ofNat 6611208452,
    Int.ofNat 2709041811, Int.negSucc 417497376, Int.negSucc 242043485, Int.negSucc 234066448, Int.negSucc 50876479, Int.negSucc 10709234, Int.negSucc 680108, Int.ofNat 396935,
    Int.ofNat 122089, Int.ofNat 27268, Int.ofNat 7389, Int.negSucc 3613, Int.negSucc 3284, Int.negSucc 1746, Int.negSucc 1147, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1632918877790, Int.negSucc 3195346115655, Int.ofNat 3348457297727, Int.negSucc 3403081255760, Int.ofNat 3545348294828, Int.negSucc 3716185539952, Int.ofNat 3695126193415, Int.negSucc 3909489363918,
    Int.ofNat 3519591538392, Int.negSucc 3632928097838, Int.ofNat 2677575073157, Int.negSucc 2507574730019, Int.ofNat 959947875606, Int.negSucc 406016369210, Int.negSucc 1354867348208, Int.ofNat 2121998992838,
    Int.negSucc 3204643831484, Int.ofNat 3654787561913, Int.negSucc 3074732611155, Int.ofNat 2637943829438, Int.negSucc 433993174059, Int.negSucc 734823620296, Int.ofNat 2628432761581, Int.negSucc 3293966894411,
    Int.ofNat 2471278863838, Int.negSucc 1623046132687, Int.negSucc 1074952631966, Int.ofNat 2254451281575, Int.negSucc 2470499564421, Int.ofNat 1944252625830, Int.ofNat 786656137650, Int.negSucc 1867105598366,
    Int.ofNat 1634053075060, Int.negSucc 996698027536, Int.negSucc 1297786158015, Int.ofNat 1730564111986, Int.ofNat 184711790417, Int.negSucc 644391807115, Int.ofNat 107745872477, Int.negSucc 129553323766,
    Int.ofNat 10052495664, Int.ofNat 184962679116, Int.negSucc 33711008404, Int.negSucc 56131474129, Int.negSucc 2735100202, Int.ofNat 993821455, Int.ofNat 7243764664, Int.ofNat 3144822980,
    Int.negSucc 402405286, Int.negSucc 253289297, Int.negSucc 275147001, Int.negSucc 61621630, Int.negSucc 13671210, Int.negSucc 985417, Int.ofNat 490856, Int.ofNat 155723,
    Int.ofNat 35722, Int.ofNat 10031, Int.negSucc 2978, Int.negSucc 2955, Int.negSucc 2421, Int.negSucc 1693, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 803203719101, Int.ofNat 1206622553301, Int.negSucc 1497699913897, Int.ofNat 979006840294, Int.negSucc 1151527200065, Int.ofNat 498732039441, Int.negSucc 524782156727, Int.negSucc 248679310577,
    Int.ofNat 393083357220, Int.negSucc 1193502317716, Int.ofNat 1483816208008, Int.negSucc 2088036900702, Int.ofNat 2398705261312, Int.negSucc 2469936375405, Int.ofNat 2567816545722, Int.negSucc 1832747377190,
    Int.ofNat 1500671247002, Int.negSucc 111882578252, Int.negSucc 582959371447, Int.ofNat 1765361979264, Int.negSucc 2291333201864, Int.ofNat 2114122069621, Int.negSucc 1837622507091, Int.ofNat 228574096992,
    Int.ofNat 673118358760, Int.negSucc 1812103481196, Int.ofNat 2136271764949, Int.negSucc 1028364110210, Int.ofNat 236441932455, Int.ofNat 1277560390503, Int.negSucc 1749978543892, Int.ofNat 706036461727,
    Int.negSucc 33783424731, Int.negSucc 1029919784961, Int.ofNat 1210440132625, Int.ofNat 209710964197, Int.negSucc 622583316074, Int.ofNat 107975074724, Int.negSucc 72508134229, Int.negSucc 3860098402,
    Int.ofNat 170379392088, Int.negSucc 31424361136, Int.negSucc 55834578276, Int.negSucc 2646791277, Int.ofNat 520307752, Int.ofNat 7578330490, Int.ofNat 3465567849, Int.negSucc 386253908,
    Int.negSucc 257248720, Int.negSucc 311317550, Int.negSucc 71616227, Int.negSucc 16654944, Int.negSucc 1329415, Int.ofNat 586888, Int.ofNat 193750, Int.ofNat 44207,
    Int.ofNat 11721, Int.negSucc 1798, Int.negSucc 1970, Int.negSucc 3226, Int.negSucc 2402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 755514672516, Int.ofNat 1493446946062, Int.negSucc 1549151192643, Int.ofNat 1587621022913, Int.negSucc 1641215803168, Int.ofNat 1730814653395, Int.negSucc 1716477329128, Int.ofNat 1823582152563,
    Int.negSucc 1652181210143, Int.ofNat 1710261559570, Int.negSucc 1294767232941, Int.ofNat 1218242221775, Int.negSucc 540783979803, Int.ofNat 276693517824, Int.ofNat 510616062488, Int.negSucc 896195939968,
    Int.ofNat 1418040333051, Int.negSucc 1688067310090, Int.ofNat 1504985938314, Int.negSucc 1370348710686, Int.ofNat 438562952409, Int.ofNat 104401160048, Int.negSucc 1021661491382, Int.ofNat 1456823747032,
    Int.negSucc 1273644469694, Int.ofNat 1021640645855, Int.ofNat 131709488088, Int.negSucc 760314321053, Int.ofNat 1111414747633, Int.negSucc 1109420367611, Int.ofNat 48001840316, Int.ofNat 505316975051,
    Int.negSucc 730992813135, Int.ofNat 703108876595, Int.ofNat 226233429855, Int.negSucc 556732503326, Int.ofNat 95715823295, Int.negSucc 10319633126, Int.negSucc 16466353485, Int.ofNat 145123082423,
    Int.negSucc 28547334376, Int.negSucc 53338738121, Int.negSucc 1788358198, Int.ofNat 353398052, Int.ofNat 7577869466, Int.ofNat 3633399597, Int.negSucc 376500930, Int.negSucc 254861119,
    Int.negSucc 339210161, Int.negSucc 79911773, Int.negSucc 19377073, Int.negSucc 1682355, Int.ofNat 677945, Int.ofNat 234482, Int.ofNat 52316, Int.ofNat 11960,
    Int.negSucc 147, Int.negSucc 227, Int.negSucc 4131, Int.negSucc 3276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 360212657303, Int.negSucc 561351953380, Int.ofNat 672174514374, Int.negSucc 461543901502, Int.ofNat 518809539311, Int.negSucc 250666820034, Int.ofNat 241590850970, Int.ofNat 79083254813,
    Int.negSucc 165160967331, Int.ofNat 501369751004, Int.negSucc 653629146591, Int.ofNat 915551505356, Int.negSucc 1078306032773, Int.ofNat 1127060443330, Int.negSucc 1194366017488, Int.ofNat 909065462347,
    Int.negSucc 773818959486, Int.ofNat 195877073090, Int.ofNat 133798276070, Int.negSucc 674531378484, Int.ofNat 977869568621, Int.negSucc 994662926874, Int.ofNat 954875208520, Int.negSucc 332188708393,
    Int.negSucc 72273245883, Int.ofNat 645684881225, Int.negSucc 926895567623, Int.ofNat 629874053225, Int.negSucc 377762544275, Int.negSucc 300941589143, Int.ofNat 645422047613, Int.negSucc 441784948299,
    Int.ofNat 282897115445, Int.ofNat 225849678905, Int.negSucc 450302433557, Int.ofNat 73469916770, Int.ofNat 43089006099, Int.negSucc 26290269875, Int.ofNat 113321262018, Int.negSucc 24986799190,
    Int.negSucc 48883453935, Int.negSucc 349476129, Int.ofNat 511194564, Int.ofNat 7242907977, Int.ofNat 3629163245, Int.negSucc 378022187, Int.negSucc 247582253, Int.negSucc 356053578,
    Int.negSucc 85653567, Int.negSucc 21541619, Int.negSucc 2005250, Int.ofNat 756049, Int.ofNat 274762, Int.ofNat 59766, Int.ofNat 10600, Int.ofNat 1777,
    Int.ofNat 2252, Int.negSucc 5083, Int.negSucc 4295, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 340414004053, Int.negSucc 683727453116, Int.ofNat 698293288915, Int.negSucc 724827132298, Int.ofNat 741383100005, Int.negSucc 787943585996, Int.ofNat 780486910049, Int.negSucc 831081302081,
    Int.ofNat 763733018067, Int.negSucc 788142667851, Int.ofNat 624447280815, Int.negSucc 583941685424, Int.ofNat 312292073527, Int.negSucc 181320025586, Int.negSucc 145265677805, Int.ofNat 341483195885,
    Int.negSucc 580106621734, Int.ofNat 738503432848, Int.negSucc 707859423109, Int.ofNat 687899350746, Int.negSucc 338499241178, Int.ofNat 102204706469, Int.ofNat 305971797365, Int.negSucc 563423378132,
    Int.ofNat 588913895796, Int.negSucc 569414715740, Int.ofNat 150679610661, Int.ofNat 133902460595, Int.negSucc 385416534202, Int.ofNat 513892229166, Int.negSucc 199771911293, Int.negSucc 2166020204,
    Int.ofNat 204878870015, Int.negSucc 320612833073, Int.ofNat 45950421423, Int.ofNat 77983486248, Int.negSucc 32361012311, Int.ofNat 79753826332, Int.negSucc 20697260091, Int.negSucc 42857519585,
    Int.ofNat 1356363645, Int.ofNat 926460562, Int.ofNat 6611012881, Int.ofNat 3455757988, Int.negSucc 391523521, Int.negSucc 236899633, Int.negSucc 360110543, Int.negSucc 88222257,
    Int.negSucc 22892121, Int.negSucc 2256543, Int.ofNat 813646, Int.ofNat 310207, Int.ofNat 66373, Int.ofNat 7956, Int.ofNat 3680, Int.ofNat 5286,
    Int.negSucc 6013, Int.negSucc 5415, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 168564089149, Int.ofNat 282869913962, Int.negSucc 315981100312, Int.ofNat 239866605208, Int.negSucc 248819641723, Int.ofNat 148519800701, Int.negSucc 127349555538, Int.ofNat 4029761078,
    Int.ofNat 51918150915, Int.negSucc 185424183217, Int.ofNat 271138949889, Int.negSucc 381710935446, Int.ofNat 472263070649, Int.negSucc 506116119117, Int.ofNat 553285757550, Int.negSucc 458463520075,
    Int.ofNat 409546361406, Int.negSucc 188891250191, Int.ofNat 35678289617, Int.ofNat 199457238893, Int.negSucc 371031367935, Int.ofNat 431336557447, Int.negSucc 469976636103, Int.ofNat 268907994011,
    Int.negSucc 113301306052, Int.negSucc 142989763771, Int.ofNat 325201125347, Int.negSucc 302180835936, Int.ofNat 274526058446, Int.negSucc 29280098521, Int.negSucc 143762438502, Int.ofNat 166008226161,
    Int.negSucc 191783592504, Int.ofNat 18585169255, Int.ofNat 91025693447, Int.negSucc 34284188082, Int.ofNat 48826061843, Int.negSucc 15814766554, Int.negSucc 35781737250, Int.ofNat 2977436701,
    Int.ofNat 1470612663, Int.ofNat 5750748257, Int.ofNat 3137146370, Int.negSucc 413246300, Int.negSucc 223930660, Int.negSucc 350961278, Int.negSucc 87339999, Int.negSucc 23261055,
    Int.negSucc 2400933, Int.ofNat 845011, Int.ofNat 336013, Int.ofNat 71947, Int.ofNat 4781, Int.ofNat 5224, Int.ofNat 8538, Int.negSucc 6838,
    Int.negSucc 6568, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 151677033487, Int.ofNat 311660417969, Int.negSucc 312424782090, Int.ofNat 331443287992, Int.negSucc 335825291686, Int.ofNat 363031690284, Int.negSucc 361297163690, Int.ofNat 388749132382,
    Int.negSucc 366854362165, Int.ofNat 380281848156, Int.negSucc 322801382424, Int.ofNat 303860971922, Int.negSucc 202881833839, Int.ofNat 138199236621, Int.negSucc 8351342790, Int.negSucc 94048743817,
    Int.ofNat 203526315161, Int.negSucc 300032030974, Int.ofNat 318109907150, Int.negSucc 340731627227, Int.ofNat 231408343996, Int.negSucc 142968604858, Int.negSucc 22716880741, Int.ofNat 161237645562,
    Int.negSucc 222499363253, Int.ofNat 272373610151, Int.negSucc 157100637103, Int.ofNat 60642500056, Int.ofNat 64140059061, Int.negSucc 170061802720, Int.ofNat 117094189435, Int.negSucc 85414052917,
    Int.negSucc 3949271421, Int.ofNat 85043991012, Int.negSucc 32294406189, Int.ofNat 23734508234, Int.negSucc 10697031978, Int.negSucc 28268962218, Int.ofNat 4213529894, Int.ofNat 1994445489,
    Int.ofNat 4751180872, Int.ofNat 2713407312, Int.negSucc 436083014, Int.negSucc 209237711, Int.negSucc 329572445, Int.negSucc 83117446, Int.negSucc 22603443, Int.negSucc 2417724,
    Int.ofNat 847330, Int.ofNat 348167, Int.ofNat 76191, Int.ofNat 2056, Int.ofNat 6106, Int.ofNat 11559, Int.negSucc 7477, Int.negSucc 7662,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 93861245643, Int.negSucc 172141047505, Int.ofNat 178730965483, Int.negSucc 154216123788, Int.ofNat 149918825674, Int.negSucc 115355385482, Int.ofNat 96907891976, Int.negSucc 51840347721,
    Int.ofNat 16543082001, Int.ofNat 35709805078, Int.negSucc 86264503523, Int.ofNat 134923780384, Int.negSucc 190073888450, Int.ofNat 215486990741, Int.negSucc 253109067961, Int.ofNat 232943838209,
    Int.negSucc 225915805073, Int.ofNat 153019521010, Int.negSucc 89324419842, Int.negSucc 6145049592, Int.ofNat 98385001411, Int.negSucc 149999123638, Int.ofNat 203083407438, Int.negSucc 161204491129,
    Int.ofNat 123012103569, Int.negSucc 29596066330, Int.negSucc 61962315214, Int.ofNat 92571964004, Int.negSucc 128919123401, Int.ofNat 68058318266, Int.negSucc 13597247556, Int.negSucc 18781395349,
    Int.ofNat 66857627742, Int.negSucc 27229845699, Int.ofNat 6025405360, Int.negSucc 5849895063, Int.negSucc 20952104899, Int.ofNat 4882658111, Int.ofNat 2370734298, Int.ofNat 3708625340,
    Int.ofNat 2233138793, Int.negSucc 451713371, Int.negSucc 192900481, Int.negSucc 298136462, Int.negSucc 76031523, Int.negSucc 21005440, Int.negSucc 2305869, Int.ofNat 821109,
    Int.ofNat 344608, Int.ofNat 78659, Int.ofNat 677, Int.ofNat 6134, Int.ofNat 13879, Int.negSucc 7861, Int.negSucc 8601, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 59588469958, Int.negSucc 127290762064, Int.ofNat 124737587414, Int.negSucc 138688513310, Int.ofNat 139971481829, Int.negSucc 158334618497, Int.ofNat 160062746548, Int.negSucc 179002306742,
    Int.ofNat 175849225497, Int.negSucc 188479232830, Int.ofNat 173773139121, Int.negSucc 170786498378, Int.ofNat 139201828069, Int.negSucc 112429302830, Int.ofNat 65357494141, Int.negSucc 14990502841,
    Int.negSucc 33720140904, Int.ofNat 91361495606, Int.negSucc 116385923437, Int.ofNat 149686737706, Int.negSucc 130204660482, Int.ofNat 111776977180, Int.negSucc 58030275276, Int.negSucc 3136637033,
    Int.ofNat 43127059002, Int.negSucc 92802347401, Int.ofNat 78811890479, Int.negSucc 67267477722, Int.ofNat 27442295696, Int.ofNat 23055433114, Int.negSucc 25262114971, Int.ofNat 44314682113,
    Int.negSucc 20368143519, Int.negSucc 4383715558, Int.negSucc 1778756070, Int.negSucc 14390615103, Int.ofNat 4947624492, Int.ofNat 2524742008, Int.ofNat 2712845150, Int.ofNat 1745048546,
    Int.negSucc 453022927, Int.negSucc 174781536, Int.negSucc 259715657, Int.negSucc 66840012, Int.negSucc 18665789, Int.negSucc 2083940, Int.ofNat 769831, Int.ofNat 325888,
    Int.ofNat 78825, Int.ofNat 1149, Int.ofNat 5285, Int.ofNat 15107, Int.negSucc 7947, Int.negSucc 9289, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59362331233, Int.ofNat 115379037959, Int.negSucc 115612305367, Int.ofNat 109371563835, Int.negSucc 105233271023, Int.ofNat 95452926130, Int.negSucc 84865841335, Int.ofNat 70628408055,
    Int.negSucc 51515839331, Int.ofNat 32745532480, Int.negSucc 4688326923, Int.negSucc 16280388958, Int.ofNat 49690072639, Int.negSucc 66855943677, Int.ofNat 96196604065, Int.negSucc 100752212160,
    Int.ofNat 112206424523, Int.negSucc 97529465297, Int.ofNat 80385223505, Int.negSucc 50290397944, Int.ofNat 8990147110, Int.ofNat 18269100328, Int.negSucc 58174604670, Int.ofNat 61286638983,
    Int.negSucc 68189490519, Int.ofNat 47254479875, Int.negSucc 16565353963, Int.ofNat 33699937, Int.ofNat 32622308619, Int.negSucc 24709174063, Int.ofNat 23770222876, Int.negSucc 13130278599,
    Int.negSucc 8795085975, Int.ofNat 1163595738, Int.negSucc 8982632851, Int.ofNat 4500193604, Int.ofNat 2444729612, Int.ofNat 1835186179, Int.ofNat 1290585731, Int.negSucc 436011558,
    Int.negSucc 154851435, Int.negSucc 217767118, Int.negSucc 56452891, Int.negSucc 15855743, Int.negSucc 1785091, Int.ofNat 699040, Int.ofNat 295028, Int.ofNat 76243,
    Int.ofNat 3393, Int.ofNat 3703, Int.ofNat 15026, Int.negSucc 7724, Int.negSucc 9653, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10831187080, Int.ofNat 28176453578, Int.negSucc 25060987186, Int.ofNat 34984979410, Int.negSucc 34874685896, Int.ofNat 47664471771, Int.negSucc 49677498503, Int.ofNat 63796659431,
    Int.negSucc 66296691906, Int.ofNat 78713244076, Int.negSucc 79176748846, Int.ofNat 85280364079, Int.negSucc 80782518242, Int.ofNat 75500513831, Int.negSucc 64274051470, Int.ofNat 45014796326,
    Int.negSucc 28817026367, Int.negSucc 431446355, Int.ofNat 15011804032, Int.negSucc 41687698216, Int.ofNat 46098462924, Int.negSucc 54158512692, Int.ofNat 45693593109, Int.negSucc 28798299149,
    Int.ofNat 16537405127, Int.ofNat 11159938844, Int.negSucc 13737295880, Int.ofNat 26695467001, Int.negSucc 19642949901, Int.ofNat 8775302071, Int.negSucc 6741455088, Int.negSucc 9119105490,
    Int.ofNat 2867553208, Int.negSucc 4912630087, Int.ofNat 3714420660, Int.ofNat 2172703051, Int.ofNat 1120858370, Int.ofNat 899008728, Int.negSucc 400641893, Int.negSucc 133431830,
    Int.negSucc 175646419, Int.negSucc 45789097, Int.negSucc 12868506, Int.negSucc 1448948, Int.ofNat 615212, Int.ofNat 256635, Int.ofNat 70742, Int.ofNat 6776,
    Int.ofNat 1673, Int.ofNat 13646, Int.negSucc 7218, Int.negSucc 9653, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32570442764, Int.negSucc 64883069016, Int.ofNat 64825876516, Int.negSucc 64504921803, Int.ofNat 63323412842, Int.negSucc 62668757482, Int.ofNat 59055689024, Int.negSucc 57397178339,
    Int.ofNat 49813692637, Int.negSucc 46371382421, Int.ofNat 33691809722, Int.negSucc 28112085022, Int.ofNat 10718985282, Int.negSucc 3763428925, Int.negSucc 15238881608, Int.ofNat 21321168599,
    Int.negSucc 35805253436, Int.ofNat 38020864292, Int.negSucc 40937235379, Int.ofNat 37796179244, Int.negSucc 26157454788, Int.ofNat 20049099207, Int.ofNat 71799796, Int.negSucc 3712278438,
    Int.ofNat 18487860737, Int.negSucc 16787921971, Int.ofNat 15624553304, Int.negSucc 12830523506, Int.ofNat 79858493, Int.negSucc 1973031054, Int.negSucc 7276248331, Int.ofNat 3466595991,
    Int.negSucc 2151493234, Int.ofNat 2788448198, Int.ofNat 1782263378, Int.ofNat 586678937, Int.ofNat 585527064, Int.negSucc 350495466, Int.negSucc 111266035, Int.negSucc 136186050,
    Int.negSucc 35648594, Int.negSucc 9970947, Int.negSucc 1113179, Int.ofNat 524788, Int.ofNat 215619, Int.ofNat 62570, Int.ofNat 10313, Int.negSucc 454,
    Int.ofNat 11200, Int.negSucc 6485, Int.negSucc 9289, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7718903194, Int.ofNat 10133530507, Int.negSucc 13131157071, Int.ofNat 5358121153, Int.negSucc 6253043156, Int.negSucc 3987061274, Int.ofNat 4892512314, Int.negSucc 17129720873,
    Int.ofNat 19248664837, Int.negSucc 32127923673, Int.ofNat 34390069232, Int.negSucc 45361193773, Int.ofNat 46220833601, Int.negSucc 51753226636, Int.ofNat 49678056995, Int.negSucc 46483382408,
    Int.ofNat 41002583006, Int.negSucc 28319169819, Int.ofNat 21088105239, Int.negSucc 2904491241, Int.negSucc 2509049135, Int.ofNat 17742730222, Int.negSucc 18363614652, Int.ofNat 22489175573,
    Int.negSucc 19269772025, Int.ofNat 11442343283, Int.negSucc 9077508230, Int.negSucc 2252755959, Int.ofNat 914236857, Int.negSucc 5947098509, Int.ofNat 3899316596, Int.negSucc 1590093530,
    Int.ofNat 2276443891, Int.ofNat 1048389317, Int.ofNat 375477445, Int.ofNat 351487399, Int.negSucc 255395806, Int.negSucc 80201729, Int.negSucc 98608606, Int.negSucc 26046804,
    Int.negSucc 7490717, Int.negSucc 895002, Int.ofNat 421355, Int.ofNat 166054, Int.ofNat 48838, Int.ofNat 18435, Int.negSucc 9472, Int.ofNat 14663,
    Int.negSucc 5601, Int.negSucc 8601, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r2_e0_M : List (List Int) := c2_LL_4_r2_e0_p0 ++ c2_LL_4_r2_e0_p1 ++ c2_LL_4_r2_e0_p2 ++ c2_LL_4_r2_e0_p3 ++ c2_LL_4_r2_e0_p4 ++ c2_LL_4_r2_e0_p5 ++ c2_LL_4_r2_e0_p6
private def c2_LL_4_r2_e0 : List (List Int) × Nat := (c2_LL_4_r2_e0_M, 30263513397025134)
private def c2_LL_4_r2 : List (List (List Int) × Nat) := [c2_LL_4_r2_e0]

private def c2_LL_4_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 134592240731418913, Int.negSucc 384131829348673492, Int.ofNat 601861156474808142, Int.negSucc 676914476987015722, Int.ofNat 497786994746793242, Int.negSucc 180574782300815791, Int.negSucc 68717715869595971, Int.ofNat 143558975886098488,
    Int.negSucc 87863208103736666, Int.ofNat 6365245184615303, Int.ofNat 35897534386419129, Int.negSucc 36692531536890156, Int.ofNat 21377276530034149, Int.negSucc 8560190161661003, Int.ofNat 2456330161305631, Int.negSucc 507396355551487,
    Int.ofNat 72444208164981, Int.negSucc 5347270295824, Int.negSucc 256558097337, Int.ofNat 140081393921, Int.negSucc 227004157272, Int.negSucc 231436304532, Int.ofNat 328854754816, Int.negSucc 386177349663,
    Int.ofNat 445553170267, Int.negSucc 11381286385, Int.negSucc 153142167797, Int.ofNat 446654310336, Int.negSucc 429021269609, Int.ofNat 58850085038, Int.ofNat 144757289887, Int.negSucc 568484207089,
    Int.ofNat 333823801662, Int.ofNat 282131209125, Int.negSucc 309767849218, Int.ofNat 404430195706, Int.ofNat 8212427888, Int.negSucc 826536767375, Int.ofNat 174580243989, Int.ofNat 811725501404,
    Int.negSucc 170913879621, Int.negSucc 564375254311, Int.ofNat 96511654178, Int.ofNat 308623518544, Int.negSucc 37537585383, Int.negSucc 139078893294, Int.ofNat 10223048060, Int.ofNat 52832899470,
    Int.negSucc 1610923466, Int.negSucc 16781827535, Int.negSucc 397570554, Int.ofNat 3730320813, Int.ofNat 785347452, Int.ofNat 628346994, Int.negSucc 378122594, Int.negSucc 1744652227,
    Int.negSucc 850704966, Int.ofNat 930845869, Int.ofNat 1747020256, Int.ofNat 952892667, Int.negSucc 491168508, Int.negSucc 1077368088, Int.negSucc 784496044, Int.negSucc 261307651,
    Int.ofNat 110171907, Int.ofNat 218907986, Int.ofNat 181378111, Int.ofNat 109766858, Int.ofNat 53082611, Int.ofNat 22114119, Int.ofNat 7899897, Int.ofNat 2530589,
    Int.ofNat 712231, Int.ofNat 182384, Int.ofNat 41253, Int.ofNat 8436, Int.ofNat 1476, Int.ofNat 211, Int.ofNat 17, Int.negSucc 3
],
  [
    Int.negSucc 619626545781593680, Int.ofNat 1342035070803486343, Int.negSucc 1477307874210528188, Int.ofNat 1331494006292909414, Int.negSucc 819875423723880644, Int.ofNat 191183569904716046, Int.ofNat 221413448740749284, Int.negSucc 293303782504946249,
    Int.ofNat 150593202225801699, Int.ofNat 8085836693957031, Int.negSucc 78536229365177379, Int.ofNat 71535491771944005, Int.negSucc 39249108452679539, Int.ofNat 14913530444346481, Int.negSucc 4031885066252349, Int.ofNat 769707296863676,
    Int.negSucc 97116547635386, Int.ofNat 5341897248097, Int.negSucc 815948463252, Int.ofNat 586687730417, Int.negSucc 222209523001, Int.negSucc 268762436517, Int.ofNat 629384874430, Int.negSucc 811308356396,
    Int.ofNat 750975217380, Int.negSucc 38705677153, Int.negSucc 170556056294, Int.ofNat 887852582938, Int.negSucc 845776082425, Int.negSucc 19153179312, Int.ofNat 247661626681, Int.negSucc 957388653868,
    Int.ofNat 685828160410, Int.ofNat 540434850723, Int.negSucc 692147207988, Int.ofNat 676963307170, Int.ofNat 173084295631, Int.negSucc 1491377742952, Int.ofNat 165852507453, Int.ofNat 1515283979213,
    Int.negSucc 193881439727, Int.negSucc 1080104607636, Int.ofNat 99819340819, Int.ofNat 602865959614, Int.negSucc 25204117645, Int.negSucc 276976347255, Int.negSucc 4000807505, Int.ofNat 108001435751,
    Int.ofNat 8502513105, Int.negSucc 36556470599, Int.negSucc 6242836151, Int.ofNat 10391307983, Int.ofNat 3508711802, Int.negSucc 995967095, Int.negSucc 726823076, Int.negSucc 2442829800,
    Int.negSucc 2316103880, Int.ofNat 1830435102, Int.ofNat 3795794535, Int.ofNat 1691749190, Int.negSucc 964378472, Int.negSucc 2117010689, Int.negSucc 1604967149, Int.negSucc 493583317,
    Int.ofNat 218275819, Int.ofNat 437379233, Int.ofNat 364107262, Int.ofNat 217037699, Int.ofNat 106303304, Int.ofNat 43576283, Int.ofNat 15777249, Int.ofNat 4973712,
    Int.ofNat 1418776, Int.ofNat 357495, Int.ofNat 81966, Int.ofNat 16479, Int.ofNat 2921, Int.ofNat 411, Int.ofNat 33, Int.negSucc 5
],
  [
    Int.ofNat 1026201290314948171, Int.negSucc 1909726574015969273, Int.ofNat 1485963896077381585, Int.negSucc 846157879164256481, Int.ofNat 177248923956389835, Int.ofNat 281967868630776073, Int.negSucc 406975801938050801, Int.ofNat 272353736263395007,
    Int.negSucc 66080578732376715, Int.negSucc 65689548315466031, Int.ofNat 93096555132736746, Int.negSucc 63601903297619800, Int.ofNat 28628835942930518, Int.negSucc 8791431130221127, Int.ofNat 1741715043526645, Int.negSucc 172305448201959,
    Int.negSucc 13413394278941, Int.ofNat 9187972988875, Int.negSucc 1651178551055, Int.ofNat 339550682599, Int.negSucc 502401561391, Int.negSucc 434707324746, Int.ofNat 622454521018, Int.negSucc 771929314328,
    Int.ofNat 924256891866, Int.negSucc 48589447619, Int.negSucc 270244130719, Int.ofNat 863727811465, Int.negSucc 895128363287, Int.ofNat 153538732119, Int.ofNat 268787834279, Int.negSucc 1120897445020,
    Int.ofNat 708098108848, Int.ofNat 519754314158, Int.negSucc 618698670798, Int.ofNat 840131890071, Int.negSucc 35651482391, Int.negSucc 1662457297144, Int.ofNat 421181511840, Int.ofNat 1622720755446,
    Int.negSucc 402792150799, Int.negSucc 1127468789268, Int.ofNat 231593393805, Int.ofNat 617666840860, Int.negSucc 94717893268, Int.negSucc 279338112068, Int.ofNat 28840269609, Int.ofNat 106701428392,
    Int.negSucc 6344479405, Int.negSucc 34215030669, Int.ofNat 262284100, Int.ofNat 7796666330, Int.ofNat 1252029473, Int.ofNat 1140767014, Int.negSucc 721943836, Int.negSucc 3529911670,
    Int.negSucc 1644346833, Int.ofNat 1984996061, Int.ofNat 3488498005, Int.ofNat 1820294344, Int.negSucc 1041620320, Int.negSucc 2166121788, Int.negSucc 1542947993, Int.negSucc 493136731,
    Int.ofNat 234429655, Int.ofNat 440112134, Int.ofNat 359386513, Int.ofNat 215667793, Int.ofNat 103641438, Int.ofNat 42913939, Int.ofNat 15256393, Int.ofNat 4859185,
    Int.ofNat 1361462, Int.ofNat 346527, Int.ofNat 77992, Int.ofNat 15825, Int.ofNat 2746, Int.ofNat 386, Int.ofNat 29, Int.negSucc 5
],
  [
    Int.negSucc 519181367608497208, Int.ofNat 784181932464564356, Int.negSucc 164196415060724299, Int.negSucc 484892040637857298, Int.ofNat 844543952659590422, Int.negSucc 802468698864355991, Int.ofNat 486146752755917610, Int.negSucc 132441614193712529,
    Int.negSucc 85818866966367806, Int.ofNat 139564920000358157, Int.negSucc 99211422219721996, Int.ofNat 44170226762199976, Int.negSucc 11420773293692091, Int.ofNat 379861043690863, Int.ofNat 986015716122089, Int.negSucc 423805653598456,
    Int.ofNat 95215279446800, Int.negSucc 12464931203975, Int.negSucc 1152623157918, Int.ofNat 708685676134, Int.negSucc 289954977254, Int.negSucc 136233994776, Int.ofNat 618655046282, Int.negSucc 772368214764,
    Int.ofNat 808242149389, Int.negSucc 156218925015, Int.negSucc 101328885120, Int.ofNat 848001810751, Int.negSucc 884781945430, Int.ofNat 65413382531, Int.ofNat 140944754462, Int.negSucc 930945725487,
    Int.ofNat 799188757309, Int.ofNat 464325065756, Int.negSucc 664715625988, Int.ofNat 695667281804, Int.ofNat 16611534865, Int.negSucc 1444953467513, Int.ofNat 353187645637, Int.ofNat 1452631637142,
    Int.negSucc 339181264024, Int.negSucc 1034967872506, Int.ofNat 185901800381, Int.ofNat 579680252093, Int.negSucc 66720823752, Int.negSucc 267558810916, Int.ofNat 12781510775, Int.ofNat 104719971254,
    Int.ofNat 2817866886, Int.negSucc 35500599275, Int.negSucc 4779559540, Int.ofNat 10113503596, Int.ofNat 3443383044, Int.negSucc 991774458, Int.negSucc 1020606578, Int.negSucc 2452535474,
    Int.negSucc 2077725494, Int.ofNat 1977280508, Int.ofNat 3792817988, Int.ofNat 1546895182, Int.negSucc 1104415975, Int.negSucc 2130280537, Int.negSucc 1550060354, Int.negSucc 438424858,
    Int.ofNat 247936018, Int.ofNat 440850311, Int.ofNat 357274956, Int.ofNat 209452351, Int.ofNat 101205596, Int.ofNat 41047755, Int.ofNat 14689732, Int.ofNat 4588597,
    Int.ofNat 1293749, Int.ofNat 322992, Int.ofNat 73075, Int.ofNat 14517, Int.ofNat 2518, Int.ofNat 342, Int.ofNat 23, Int.negSucc 6
],
  [
    Int.negSucc 720134215094881724, Int.ofNat 1578353160395518418, Int.negSucc 1833511161851409216, Int.ofNat 1878977000686599277, Int.negSucc 1522715673704821784, Int.ofNat 872057432298021736, Int.negSucc 226626738234020329, Int.negSucc 166646611431191222,
    Int.ofNat 264079346984470503, Int.negSucc 185434530193900857, Int.ofNat 75822635193802714, Int.negSucc 10173467695665462, Int.negSucc 9228748441610077, Int.ofNat 7491471742730863, Int.negSucc 2890152960786229, Int.ofNat 666652156626389,
    Int.negSucc 91566701938081, Int.ofNat 5011895870890, Int.ofNat 1121387544396, Int.ofNat 459629037530, Int.negSucc 642352941687, Int.negSucc 340602615221, Int.ofNat 502195309642, Int.negSucc 764775943644,
    Int.ofNat 999820669262, Int.negSucc 124387606183, Int.negSucc 149886678733, Int.ofNat 764367603141, Int.negSucc 993284742862, Int.ofNat 250586756383, Int.ofNat 200175619524, Int.negSucc 1048234364176,
    Int.ofNat 820416728329, Int.ofNat 378215180554, Int.negSucc 609490651619, Int.ofNat 915952367775, Int.negSucc 186541837861, Int.negSucc 1660148128331, Int.ofNat 625307386056, Int.ofNat 1593233371843,
    Int.negSucc 575007016085, Int.negSucc 1105905090197, Int.ofNat 340837794446, Int.ofNat 609764134809, Int.negSucc 150609396365, Int.negSucc 278943037274, Int.ofNat 52822183266, Int.ofNat 108386311514,
    Int.negSucc 15280640294, Int.negSucc 35756268160, Int.ofNat 3288369659, Int.ofNat 8738814163, Int.ofNat 335108009, Int.ofNat 762424722, Int.negSucc 622858904, Int.negSucc 3613858334,
    Int.negSucc 1467829296, Int.ofNat 2340168528, Int.ofNat 3458953120, Int.ofNat 1556350823, Int.negSucc 1213168134, Int.negSucc 2190293009, Int.negSucc 1461719179, Int.negSucc 405924346,
    Int.ofNat 274306167, Int.ofNat 445292019, Int.ofNat 348794028, Int.ofNat 204148327, Int.ofNat 96292496, Int.ofNat 39146112, Int.ofNat 13716890, Int.ofNat 4293894,
    Int.ofNat 1186835, Int.ofNat 296563, Int.ofNat 65741, Int.ofNat 13021, Int.ofNat 2199, Int.ofNat 290, Int.ofNat 16, Int.negSucc 7
],
  [
    Int.ofNat 1494849267109088816, Int.negSucc 2921778819942611945, Int.ofNat 2637764270493346992, Int.negSucc 2019540861764190856, Int.ofNat 1127070760721830769, Int.negSucc 239828207022269323, Int.negSucc 336446652498909173, Int.ofNat 493644331593428464,
    Int.negSucc 359719608361390876, Int.ofNat 151746716383232169, Int.negSucc 13385909679301902, Int.negSucc 31955992505663829, Int.ofNat 26498808237095454, Int.negSucc 11556383719742081, Int.ofNat 3065638625784893, Int.negSucc 448674563700794,
    Int.ofNat 18023595919156, Int.ofNat 7634948396535, Int.negSucc 3725972609291, Int.ofNat 215272264935, Int.negSucc 434553477238, Int.ofNat 128707072066, Int.ofNat 584680844836, Int.negSucc 654856324391,
    Int.ofNat 917438383109, Int.negSucc 383127918812, Int.ofNat 26475875129, Int.ofNat 733143632361, Int.negSucc 934271319077, Int.ofNat 244874158671, Int.negSucc 73337158076, Int.negSucc 861102562791,
    Int.ofNat 996957303646, Int.ofNat 300490088259, Int.negSucc 581236281396, Int.ofNat 719201043829, Int.negSucc 309213220196, Int.negSucc 1319359978457, Int.ofNat 729642763794, Int.ofNat 1292726461000,
    Int.negSucc 628738681975, Int.negSucc 919229372029, Int.ofNat 357791741983, Int.ofNat 518688046462, Int.negSucc 150329638529, Int.negSucc 241816939773, Int.ofNat 47086647298, Int.ofNat 95366122055,
    Int.negSucc 9103348045, Int.negSucc 32374663888, Int.negSucc 1531572751, Int.ofNat 9204288643, Int.ofNat 3166217906, Int.negSucc 872258841, Int.negSucc 1579005164, Int.negSucc 2483844988,
    Int.negSucc 1564425776, Int.ofNat 2260265918, Int.ofNat 3739951507, Int.ofNat 1248888292, Int.negSucc 1367661003, Int.negSucc 2141093645, Int.negSucc 1432812479, Int.negSucc 330778204,
    Int.ofNat 302038134, Int.ofNat 444764537, Int.ofNat 342586919, Int.ofNat 194484557, Int.ofNat 91468945, Int.ofNat 36324136, Int.ofNat 12698100, Int.ofNat 3894139,
    Int.ofNat 1072294, Int.ofNat 262726, Int.ofNat 57831, Int.ofNat 11203, Int.ofNat 1854, Int.ofNat 232, Int.ofNat 8, Int.negSucc 7
],
  [
    Int.negSucc 1083715686811341406, Int.ofNat 1992980135468773566, Int.negSucc 1477822212433595954, Int.ofNat 703034290416487820, Int.ofNat 109136824054387011, Int.negSucc 669150594126471989, Int.ofNat 810087183771897761, Int.negSucc 602378197149677604,
    Int.ofNat 274511407435830240, Int.negSucc 29479431385604816, Int.negSucc 67646183930484359, Int.ofNat 64512220353302504, Int.negSucc 32532290719837667, Int.ofNat 10075160258056744, Int.negSucc 1671790429168011, Int.ofNat 32192306552064,
    Int.ofNat 32683499734405, Int.negSucc 6407580360400, Int.ofNat 462800479676, Int.ofNat 1713952624207, Int.negSucc 643758747477, Int.negSucc 150826982710, Int.ofNat 264628585450, Int.negSucc 730573864082,
    Int.ofNat 1038605079118, Int.negSucc 249274496061, Int.ofNat 82458366207, Int.ofNat 572015509026, Int.negSucc 1103472490015, Int.ofNat 372711706214, Int.ofNat 63380075715, Int.negSucc 850900426976,
    Int.ofNat 974176448882, Int.ofNat 125114289867, Int.negSucc 571632428708, Int.ofNat 975303885992, Int.negSucc 415152294522, Int.negSucc 1551452872098, Int.ofNat 918132876774, Int.ofNat 1451824910010,
    Int.negSucc 819678357741, Int.negSucc 1010260249812, Int.ofNat 496912428700, Int.ofNat 565568669382, Int.negSucc 231299477807, Int.negSucc 264800631666, Int.ofNat 87758055817, Int.ofNat 106219981080,
    Int.negSucc 28335934834, Int.negSucc 36818169228, Int.ofNat 7699562114, Int.ofNat 10026989095, Int.negSucc 1010581721, Int.ofNat 51489497, Int.negSucc 486652281, Int.negSucc 3627047636,
    Int.negSucc 1153865692, Int.ofNat 2874842958, Int.ofNat 3366652035, Int.ofNat 1097374005, Int.negSucc 1476253490, Int.negSucc 2198112065, Int.negSucc 1317434817, Int.negSucc 265679259,
    Int.ofNat 332811951, Int.ofNat 448558659, Int.ofNat 329768263, Int.ofNat 185321905, Int.ofNat 84794306, Int.ofNat 33429849, Int.ofNat 11435140, Int.ofNat 3476452,
    Int.ofNat 939117, Int.ofNat 227376, Int.ofNat 49096, Int.ofNat 9316, Int.ofNat 1495, Int.ofNat 171, Int.ofNat 1, Int.negSucc 7
],
  [
    Int.ofNat 23707874695222993, Int.ofNat 83121278408418351, Int.negSucc 428259220250624203, Int.ofNat 845048253949192555, Int.negSucc 1126392630245636162, Int.ofNat 1111896392430147498, Int.negSucc 806277752288101956, Int.ofNat 380501309054429208,
    Int.negSucc 39814056374285071, Int.negSucc 116404865184602349, Int.ofNat 122395982106661897, Int.negSucc 69792941996439407, Int.ofNat 24847268388403601, Int.negSucc 4733085805110628, Int.negSucc 576694145296, Int.ofNat 168509111897129,
    Int.negSucc 9036678253200, Int.ofNat 669532339773, Int.negSucc 1557828524246, Int.negSucc 753800693418, Int.negSucc 1103133572443, Int.ofNat 435867088069, Int.ofNat 495316580144, Int.negSucc 395629464440,
    Int.ofNat 1064321023189, Int.negSucc 668516109825, Int.ofNat 186981454815, Int.ofNat 475699253499, Int.negSucc 943662304583, Int.ofNat 523152815879, Int.negSucc 369514674874, Int.negSucc 714670291634,
    Int.ofNat 1201899883783, Int.ofNat 34395933998, Int.negSucc 394795357391, Int.ofNat 722233902300, Int.negSucc 798423357862, Int.negSucc 1063503339149, Int.ofNat 1265009121302, Int.ofNat 982898911945,
    Int.negSucc 1036127826592, Int.negSucc 693843548976, Int.ofNat 601299776975, Int.ofNat 397070282410, Int.negSucc 270880581002, Int.negSucc 188780059188, Int.ofNat 97930699455, Int.ofNat 75459730874,
    Int.negSucc 27552849253, Int.negSucc 25546730578, Int.ofNat 3941873160, Int.ofNat 7089057942, Int.ofNat 2393932884, Int.negSucc 450255431, Int.negSucc 2311435944, Int.negSucc 2554513438,
    Int.negSucc 726787991, Int.ofNat 2652979790, Int.ofNat 3547980297, Int.ofNat 787004285, Int.negSucc 1715047817, Int.negSucc 2119321722, Int.negSucc 1242124399, Int.negSucc 177513293,
    Int.ofNat 370123544, Int.ofNat 443665424, Int.ofNat 318525152, Int.ofNat 172724567, Int.ofNat 78027634, Int.ofNat 30031740, Int.ofNat 10131367, Int.ofNat 3021788,
    Int.ofNat 802385, Int.ofNat 190982, Int.ofNat 40253, Int.ofNat 7480, Int.ofNat 1138, Int.ofNat 118, Int.negSucc 5, Int.negSucc 7
]
]

private def c2_LL_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 671735859464312215, Int.negSucc 1369273914065383972, Int.ofNat 1411044567842757694, Int.negSucc 1378312191136955872, Int.ofNat 1181065386305064066, Int.negSucc 807741029129323332, Int.ofNat 360368503207461478, Int.ofNat 4169209050778434,
    Int.negSucc 184238590187761631, Int.ofNat 192771300295118896, Int.negSucc 119142711296464145, Int.ofNat 47365511326547818, Int.negSucc 10189621783279027, Int.negSucc 169696057116470, Int.ofNat 608562003514939, Int.negSucc 21345384269269,
    Int.negSucc 36238480532060, Int.negSucc 5399381859051, Int.negSucc 81954679952, Int.ofNat 2583276291963, Int.ofNat 34493558593, Int.ofNat 367229091064, Int.negSucc 80130187445, Int.negSucc 623630375654,
    Int.ofNat 901030925582, Int.negSucc 435864309509, Int.ofNat 431959437755, Int.ofNat 274837504321, Int.negSucc 1116113308616, Int.ofNat 454000078880, Int.negSucc 174463925022, Int.negSucc 444903719582,
    Int.ofNat 1109002724660, Int.negSucc 230082656397, Int.negSucc 471201243094, Int.ofNat 902367503725, Int.negSucc 673711093579, Int.negSucc 1180988276547, Int.ofNat 1208756175037, Int.ofNat 1066828055072,
    Int.negSucc 1055398350287, Int.negSucc 755588151871, Int.ofNat 648796185305, Int.ofNat 440244517239, Int.negSucc 311626927108, Int.negSucc 216820225321, Int.ofNat 123197077229, Int.ofNat 92417045816,
    Int.negSucc 41620651192, Int.negSucc 34827015517, Int.ofNat 12132358197, Int.ofNat 11045469966, Int.negSucc 2357373719, Int.negSucc 1031330957, Int.negSucc 406568718, Int.negSucc 3386540703,
    Int.negSucc 667049927, Int.ofNat 3478633209, Int.ofNat 3148017231, Int.ofNat 435211358, Int.negSucc 1791000649, Int.negSucc 2144843320, Int.negSucc 1101725616, Int.negSucc 83242306,
    Int.ofNat 398173718, Int.ofNat 443073071, Int.ofNat 301046536, Int.ofNat 160084135, Int.ofNat 70279692, Int.ofNat 26534333, Int.ofNat 8775494, Int.ofNat 2558493,
    Int.ofNat 668861, Int.ofNat 154638, Int.ofNat 32102, Int.ofNat 5692, Int.ofNat 835, Int.ofNat 68, Int.negSucc 9, Int.negSucc 7
],
  [
    Int.negSucc 619358166835720517, Int.ofNat 1199481150323354105, Int.negSucc 1072017320726728792, Int.ofNat 840190370899531446, Int.negSucc 514263870257707587, Int.ofNat 157370291406355230, Int.ofNat 129911202170768685, Int.negSucc 269286335013756355,
    Int.ofNat 258433663219916151, Int.negSucc 165419692320063932, Int.ofNat 70994453313825478, Int.negSucc 16711185396128696, Int.negSucc 616877990238865, Int.ofNat 1519200016666611, Int.negSucc 84877301280295, Int.negSucc 168217481352898,
    Int.ofNat 5915086035005, Int.ofNat 21442618017406, Int.ofNat 2503811366492, Int.negSucc 1424376789715, Int.negSucc 2421706784472, Int.ofNat 325386595303, Int.ofNat 207951965970, Int.ofNat 29795598240,
    Int.ofNat 1204085790183, Int.negSucc 861353528405, Int.ofNat 347542248822, Int.ofNat 5598840657, Int.negSucc 863264895077, Int.ofNat 852889623579, Int.negSucc 648906435177, Int.negSucc 443902895832,
    Int.ofNat 1267941949332, Int.negSucc 331680063883, Int.negSucc 74077153272, Int.ofNat 673902951504, Int.negSucc 1358326377448, Int.negSucc 641459818685, Int.ofNat 1829879520174, Int.ofNat 491377499823,
    Int.negSucc 1461962849747, Int.negSucc 334800611754, Int.ofNat 861510711092, Int.ofNat 199676058748, Int.negSucc 404841421080, Int.negSucc 100620827271, Int.ofNat 157460681968, Int.ofNat 41682648094,
    Int.negSucc 50752202077, Int.negSucc 13808385944, Int.ofNat 11682419087, Int.ofNat 3331454936, Int.ofNat 780588564, Int.ofNat 431150532, Int.negSucc 3017860910, Int.negSucc 2664773883,
    Int.ofNat 447673468, Int.ofNat 3101544175, Int.ofNat 3101328037, Int.ofNat 160534226, Int.negSucc 2077941461, Int.negSucc 2024377093, Int.negSucc 970651992, Int.ofNat 7868510,
    Int.ofNat 437010382, Int.ofNat 430939706, Int.ofNat 284026491, Int.ofNat 145426715, Int.ofNat 62275995, Int.ofNat 23000946, Int.ofNat 7393267, Int.ofNat 2123779,
    Int.ofNat 536257, Int.ofNat 122573, Int.ofNat 24253, Int.ofNat 4222, Int.ofNat 553, Int.ofNat 33, Int.negSucc 12, Int.negSucc 6
],
  [
    Int.ofNat 193550748277413932, Int.negSucc 345633714134264460, Int.ofNat 226714801449247332, Int.negSucc 50894230111842544, Int.negSucc 139614038902448102, Int.ofNat 286159580414777857, Int.negSucc 339686217408143078, Int.ofNat 292953275508237268,
    Int.negSucc 187626176576049420, Int.ofNat 84150466672599996, Int.negSucc 20816727857692245, Int.negSucc 1483671314521766, Int.ofNat 2737641465555360, Int.negSucc 198343925267288, Int.negSucc 438260265797540, Int.ofNat 75002574635690,
    Int.ofNat 74323693340645, Int.negSucc 13291118461411, Int.negSucc 13743113515919, Int.ofNat 704376396690, Int.ofNat 1452331942817, Int.ofNat 1691720121076, Int.negSucc 242398584074, Int.negSucc 317339523843,
    Int.ofNat 444719125111, Int.negSucc 716984324066, Int.ofNat 796184658648, Int.negSucc 104861366674, Int.negSucc 849116223439, Int.ofNat 425474660289, Int.negSucc 537080557496, Int.ofNat 192482123095,
    Int.ofNat 1125022401667, Int.negSucc 605873894889, Int.negSucc 263008233251, Int.ofNat 543268134659, Int.negSucc 884283578544, Int.negSucc 385212071157, Int.ofNat 1356072289492, Int.ofNat 307900611385,
    Int.negSucc 1155030691242, Int.negSucc 256970177934, Int.ofNat 715147046160, Int.ofNat 186790296514, Int.negSucc 350448406533, Int.negSucc 112384144775, Int.ofNat 141660478446, Int.ofNat 57346193715,
    Int.negSucc 48538356071, Int.negSucc 26144599388, Int.ofNat 14241928414, Int.ofNat 10676672411, Int.negSucc 2927503446, Int.negSucc 2371772012, Int.negSucc 578768056, Int.negSucc 2679335252,
    Int.ofNat 46335005, Int.ofNat 3964139277, Int.ofNat 2720289276, Int.negSucc 402146042, Int.negSucc 2093265272, Int.negSucc 1979167950, Int.negSucc 812655069, Int.ofNat 121469843,
    Int.ofNat 454957499, Int.ofNat 421802956, Int.ofNat 262271674, Int.ofNat 130174930, Int.ofNat 54279767, Int.ofNat 19371552, Int.ofNat 6133558, Int.ofNat 1691479,
    Int.ofNat 423335, Int.ofNat 91849, Int.ofNat 18019, Int.ofNat 2872, Int.ofNat 351, Int.ofNat 3, Int.negSucc 13, Int.negSucc 5
],
  [
    Int.ofNat 119355170027063151, Int.negSucc 254820592211453338, Int.ofNat 296216490094811466, Int.negSucc 343090803497741929, Int.ofNat 367673374911658257, Int.negSucc 346008994964712872, Int.ofNat 273545528564233380, Int.negSucc 172236096107470906,
    Int.ofNat 78584030152895116, Int.negSucc 19533274624966861, Int.negSucc 2562276371632173, Int.ofNat 3611398347050790, Int.negSucc 212334190393110, Int.negSucc 812068540814365, Int.ofNat 212478647659092, Int.ofNat 159752069678303,
    Int.negSucc 70518952156806, Int.negSucc 29255355543193, Int.ofNat 14554663812579, Int.ofNat 7177983886525, Int.negSucc 2596600766275, Int.negSucc 885045662912, Int.negSucc 741797095155, Int.ofNat 398607589679,
    Int.ofNat 1180177348337, Int.negSucc 699682612327, Int.ofNat 509046700383, Int.negSucc 643767727390, Int.negSucc 679832603112, Int.ofNat 1058906766465, Int.negSucc 717531738183, Int.ofNat 3160281712,
    Int.ofNat 1005543099130, Int.negSucc 743903667966, Int.ofNat 326118850064, Int.ofNat 544201675094, Int.negSucc 1723759015415, Int.negSucc 81842463820, Int.ofNat 2121693354563, Int.negSucc 133204588476,
    Int.negSucc 1682905598170, Int.ofNat 121697111824, Int.ofNat 1013187911737, Int.negSucc 55064302782, Int.negSucc 495412985799, Int.ofNat 15201193498, Int.ofNat 204333400889, Int.negSucc 3201611549,
    Int.negSucc 72216309625, Int.ofNat 1796138716, Int.ofNat 20415903207, Int.negSucc 1713049363, Int.negSucc 1855730243, Int.ofNat 1685714106, Int.negSucc 3366968813, Int.negSucc 2742880994,
    Int.ofNat 1863016469, Int.ofNat 3504507115, Int.ofNat 2295310851, Int.negSucc 601824575, Int.negSucc 2356119031, Int.negSucc 1813904463, Int.negSucc 624803498, Int.ofNat 203236316,
    Int.ofNat 484730254, Int.ofNat 400772664, Int.ofNat 239589047, Int.ofNat 114710325, Int.ofNat 45948812, Int.ofNat 16125029, Int.ofNat 4870945, Int.ofNat 1333490,
    Int.ofNat 315039, Int.ofNat 68177, Int.ofNat 12315, Int.ofNat 1923, Int.ofNat 179, Int.negSucc 12, Int.negSucc 13, Int.negSucc 5
],
  [
    Int.negSucc 178879870788511490, Int.ofNat 355261572938540120, Int.negSucc 344812598989125850, Int.ofNat 319227962497731689, Int.negSucc 271934784787830870, Int.ofNat 203502114241775298, Int.negSucc 125584203446934727, Int.ofNat 57189091823778070,
    Int.negSucc 13625471225364246, Int.negSucc 3121577670176285, Int.ofNat 3442885205777001, Int.ofNat 29074949943947, Int.negSucc 1126373680214692, Int.ofNat 326358361017559, Int.ofNat 273095629908704, Int.negSucc 171814680765318,
    Int.negSucc 40663039750785, Int.ofNat 50835215682925, Int.ofNat 5492674420190, Int.negSucc 11532519322583, Int.negSucc 2766287129067, Int.ofNat 3235727108407, Int.ofNat 585636941907, Int.ofNat 585489906656,
    Int.negSucc 230384334129, Int.negSucc 1074270359088, Int.ofNat 872375793080, Int.negSucc 532319227543, Int.negSucc 132365723656, Int.ofNat 300696530252, Int.negSucc 960651609550, Int.ofNat 894961677172,
    Int.ofNat 882734640681, Int.negSucc 819267463627, Int.ofNat 95605833490, Int.negSucc 189602374456, Int.negSucc 959652371670, Int.ofNat 847295742953, Int.ofNat 1212197103710, Int.negSucc 817648435171,
    Int.negSucc 984713360325, Int.ofNat 486159458377, Int.ofNat 608058114438, Int.negSucc 202505849969, Int.negSucc 301908296728, Int.ofNat 56814647902, Int.ofNat 123195137479, Int.negSucc 4799036786,
    Int.negSucc 41479334664, Int.negSucc 7532611511, Int.ofNat 11294068079, Int.ofNat 7450892629, Int.negSucc 1765239217, Int.negSucc 3569660949, Int.negSucc 1265052938, Int.negSucc 1357850852,
    Int.ofNat 1037419291, Int.ofNat 4074388986, Int.ofNat 1999193562, Int.negSucc 1320111808, Int.negSucc 2294056966, Int.negSucc 1660111429, Int.negSucc 463157926, Int.ofNat 318529308,
    Int.ofNat 486510036, Int.ofNat 380033584, Int.ofNat 214930327, Int.ofNat 98270277, Int.ofNat 38544392, Int.ofNat 12823551, Int.ofNat 3847036, Int.ofNat 987926,
    Int.ofNat 233713, Int.ofNat 46513, Int.ofNat 8392, Int.ofNat 1109, Int.ofNat 79, Int.negSucc 23, Int.negSucc 12, Int.negSucc 4
],
  [
    Int.ofNat 109527375801380683, Int.negSucc 212341525234743592, Int.ofNat 192174366236486892, Int.negSucc 159219518512215282, Int.ofNat 116589635297755399, Int.negSucc 71095710000230095, Int.ofNat 32053464126100977, Int.negSucc 7064978884864050,
    Int.negSucc 2542986272335828, Int.ofNat 2230499535538678, Int.ofNat 418631943072534, Int.negSucc 1165070072460504, Int.ofNat 287515577485725, Int.ofNat 389477589218184, Int.negSucc 267308922207918, Int.negSucc 54019921836177,
    Int.ofNat 107241181035387, Int.negSucc 8042840045380, Int.negSucc 29483744166554, Int.ofNat 4737029820067, Int.ofNat 7189863711033, Int.ofNat 529187808513, Int.negSucc 2552403125539, Int.negSucc 129810195322,
    Int.ofNat 498623079463, Int.negSucc 37413570337, Int.ofNat 725336856700, Int.negSucc 1140399968467, Int.negSucc 401727753256, Int.ofNat 799384625214, Int.negSucc 388361284049, Int.ofNat 629544263963,
    Int.ofNat 317967787392, Int.negSucc 1046477280565, Int.ofNat 587113594788, Int.ofNat 299439746442, Int.negSucc 1447855940701, Int.ofNat 488043421521, Int.ofNat 1682466025551, Int.negSucc 715497222939,
    Int.negSucc 1365759938609, Int.ofNat 541176360172, Int.ofNat 865032482635, Int.negSucc 291711698636, Int.negSucc 451366244805, Int.ofNat 124309256634, Int.ofNat 201385568999, Int.negSucc 45445003240,
    Int.negSucc 78974476215, Int.ofNat 16089790921, Int.ofNat 26557637002, Int.negSucc 6183099570, Int.negSucc 5119524508, Int.ofNat 2721150892, Int.negSucc 2968321334, Int.negSucc 2569238270,
    Int.ofNat 3248592879, Int.ofNat 3689450553, Int.ofNat 1099306096, Int.negSucc 1418207211, Int.negSucc 2431007237, Int.negSucc 1458947167, Int.negSucc 234079070, Int.ofNat 378256550,
    Int.ofNat 496535827, Int.ofNat 350512062, Int.ofNat 188088783, Int.ofNat 83489314, Int.ofNat 30850947, Int.ofNat 10182533, Int.ofNat 2846345, Int.ofNat 733773,
    Int.ofNat 158946, Int.ofNat 31919, Int.ofNat 5013, Int.ofNat 627, Int.ofNat 4, Int.negSucc 26, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.negSucc 41515302747728697, Int.ofNat 78875679300856167, Int.negSucc 67101285497549481, Int.ofNat 49846585202872999, Int.negSucc 30663798085859930, Int.ofNat 13858828946631656, Int.negSucc 2927640839276471, Int.negSucc 1239775561805928,
    Int.ofNat 841461881384234, Int.ofNat 582934364681597, Int.negSucc 826102677994306, Int.ofNat 69409109080338, Int.ofNat 459925284015753, Int.negSucc 288524737042194, Int.negSucc 82035986965193, Int.ofNat 161447716025955,
    Int.negSucc 25121422567864, Int.negSucc 53108834929384, Int.ofNat 21357365346860, Int.ofNat 13149589125159, Int.negSucc 7375705477420, Int.negSucc 2917581169270, Int.ofNat 651762005337, Int.ofNat 2580783032251,
    Int.negSucc 255655489147, Int.negSucc 1124365229852, Int.ofNat 291456901115, Int.negSucc 1029429994744, Int.ofNat 886677913890, Int.ofNat 252494044746, Int.negSucc 1151183678398, Int.ofNat 1241669815977,
    Int.ofNat 247784259538, Int.negSucc 664887050286, Int.ofNat 592527393443, Int.negSucc 1090480838764, Int.negSucc 845379592424, Int.ofNat 2107540986171, Int.ofNat 726057196358, Int.negSucc 1949232175134,
    Int.negSucc 503476095072, Int.ofNat 1255743139782, Int.ofNat 298219466989, Int.negSucc 627235493814, Int.negSucc 148754609304, Int.ofNat 254699099645, Int.ofNat 59744922200, Int.negSucc 84607981830,
    Int.negSucc 17399963984, Int.ofNat 20172859043, Int.ofNat 2212295856, Int.ofNat 408538102, Int.ofNat 1564582297, Int.negSucc 3933043140, Int.negSucc 2584728883, Int.ofNat 511488124,
    Int.ofNat 2283562198, Int.ofNat 3547156110, Int.ofNat 939220430, Int.negSucc 2141867181, Int.negSucc 2291008014, Int.negSucc 1180693581, Int.negSucc 87980738, Int.ofNat 471682982,
    Int.ofNat 479206403, Int.ofNat 317899794, Int.ofNat 162828851, Int.ofNat 67676735, Int.ofNat 24727420, Int.ofNat 7552491, Int.ofNat 2122000, Int.ofNat 497923,
    Int.ofNat 109509, Int.ofNat 19297, Int.ofNat 3024, Int.ofNat 251, Int.negSucc 28, Int.negSucc 25, Int.negSucc 9, Int.negSucc 2
],
  [
    Int.ofNat 10547218841051138, Int.negSucc 19580456023734639, Int.ofNat 15476887345206618, Int.negSucc 9989627913834812, Int.ofNat 4735988170834984, Int.negSucc 1130763777306687, Int.negSucc 288147521919149, Int.ofNat 132336504815508,
    Int.ofNat 350879363683894, Int.negSucc 304462477738957, Int.negSucc 157351586157067, Int.ofNat 405234226867578, Int.negSucc 191653032719196, Int.negSucc 133124932801902, Int.ofNat 189795313478116, Int.negSucc 30727671635476,
    Int.negSucc 74964391325066, Int.ofNat 40400193878552, Int.ofNat 18386831529192, Int.negSucc 19466803250473, Int.negSucc 2775800868367, Int.ofNat 6849391810119, Int.ofNat 770903037247, Int.negSucc 1125057579928,
    Int.negSucc 1745625116840, Int.ofNat 449771347658, Int.ofNat 851955431321, Int.negSucc 813528465260, Int.ofNat 97309884787, Int.negSucc 200948277342, Int.ofNat 228822525912, Int.ofNat 1233173800202,
    Int.negSucc 569288441724, Int.negSucc 946285066715, Int.ofNat 377459608275, Int.negSucc 113631481073, Int.negSucc 166751734532, Int.ofNat 880106703350, Int.ofNat 187182639400, Int.negSucc 994726584037,
    Int.negSucc 268129385835, Int.ofNat 717810788178, Int.ofNat 264410744141, Int.negSucc 390270330925, Int.negSucc 190400151203, Int.ofNat 169991799074, Int.ofNat 109908450787, Int.negSucc 61838054692,
    Int.negSucc 54926135580, Int.ofNat 20232672534, Int.ofNat 24364619224, Int.negSucc 6784698798, Int.negSucc 7646898198, Int.ofNat 2397264599, Int.negSucc 1589695405, Int.negSucc 1754443851,
    Int.ofNat 4156722931, Int.ofNat 3410427851, Int.negSucc 368776677, Int.negSucc 2135726190, Int.negSucc 2201910780, Int.negSucc 964454406, Int.ofNat 146100082, Int.ofNat 499312176,
    Int.ofNat 462594434, Int.ofNat 282691577, Int.ofNat 134771792, Int.ofNat 55002625, Int.ofNat 18468726, Int.ofNat 5669004, Int.ofNat 1439901, Int.ofNat 344393,
    Int.ofNat 66461, Int.ofNat 11950, Int.ofNat 1445, Int.ofNat 73, Int.negSucc 45, Int.negSucc 22, Int.negSucc 6, Int.negSucc 2
]
]

private def c2_LL_4_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1841409940918442, Int.ofNat 3314964672319535, Int.negSucc 2366293363961185, Int.ofNat 1227677791831867, Int.negSucc 334902245611380, Int.negSucc 69342651987988, Int.ofNat 68595126121411, Int.ofNat 23304125405640,
    Int.ofNat 35901910797810, Int.negSucc 194329674193702, Int.ofNat 217812746324113, Int.negSucc 30936975598953, Int.negSucc 166479985304709, Int.ofNat 161591401624407, Int.negSucc 4283217754888, Int.negSucc 94928930153787,
    Int.ofNat 53884817655405, Int.ofNat 21850708120776, Int.negSucc 31875012646404, Int.negSucc 127211439912, Int.ofNat 13199254459076, Int.negSucc 1566149943938, Int.negSucc 5222110322039, Int.ofNat 1312513986694,
    Int.ofNat 1031523350241, Int.ofNat 335399845912, Int.negSucc 565109325439, Int.negSucc 1516910963820, Int.ofNat 1332865115849, Int.ofNat 411861483795, Int.negSucc 574859546136, Int.ofNat 812776012351,
    Int.negSucc 729227671723, Int.negSucc 170242005326, Int.ofNat 1031291324663, Int.negSucc 1460271676995, Int.negSucc 529981168733, Int.ofNat 2420656845885, Int.ofNat 44093643162, Int.negSucc 2266641921533,
    Int.ofNat 125525278388, Int.ofNat 1541125404127, Int.negSucc 106111655049, Int.negSucc 833040520069, Int.ofNat 54582565159, Int.ofNat 376026147014, Int.negSucc 25305562184, Int.negSucc 145666779363,
    Int.ofNat 14286748860, Int.ofNat 47124088753, Int.negSucc 9378968636, Int.negSucc 9197795121, Int.ofNat 5831780184, Int.negSucc 2798322899, Int.negSucc 4123510900, Int.ofNat 2519066022,
    Int.ofNat 3555818415, Int.ofNat 2249258869, Int.negSucc 397796234, Int.negSucc 2633214566, Int.negSucc 1999511049, Int.negSucc 589817024, Int.ofNat 256052378, Int.ofNat 548045491,
    Int.ofNat 427755437, Int.ofNat 241749964, Int.ofNat 111662160, Int.ofNat 41593758, Int.ofNat 14007390, Int.ofNat 3858314, Int.ofNat 1001256, Int.ofNat 209311,
    Int.ofNat 41699, Int.ofNat 6052, Int.ofNat 678, Int.negSucc 41, Int.negSucc 46, Int.negSucc 17, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.ofNat 172994208663185, Int.negSucc 284495307850376, Int.ofNat 135753496771937, Int.ofNat 16299687454254, Int.negSucc 99220077799516, Int.ofNat 101718945492874, Int.negSucc 74650293083295, Int.ofNat 67912780166998,
    Int.negSucc 70430709348599, Int.ofNat 25829439600086, Int.ofNat 70075963584737, Int.negSucc 131983023867657, Int.ofNat 79415084719965, Int.ofNat 39652920462982, Int.negSucc 97049168867858, Int.ofNat 44463690192962,
    Int.ofNat 32344616443163, Int.negSucc 43441701828734, Int.ofNat 4299065503676, Int.ofNat 18546086116036, Int.negSucc 6152521990871, Int.negSucc 7050103539038, Int.ofNat 3794547880993, Int.ofNat 3233662694825,
    Int.negSucc 2806276264859, Int.negSucc 641058840597, Int.negSucc 182843001596, Int.ofNat 477675757535, Int.ofNat 1128453191411, Int.negSucc 1415148208737, Int.ofNat 548940262687, Int.ofNat 1216976904412,
    Int.negSucc 1068018086629, Int.negSucc 132345395354, Int.negSucc 363461799986, Int.negSucc 719857533901, Int.ofNat 1736964271525, Int.ofNat 964676060860, Int.negSucc 1918531309233, Int.negSucc 805266339034,
    Int.ofNat 1320558434386, Int.ofNat 518226912887, Int.negSucc 661590428552, Int.negSucc 269012997490, Int.ofNat 251667291613, Int.ofNat 111914135327, Int.negSucc 68397536592, Int.negSucc 35558298040,
    Int.ofNat 5604546140, Int.ofNat 7725389147, Int.ofNat 9241579226, Int.negSucc 895591338, Int.negSucc 7349893867, Int.negSucc 330646384, Int.ofNat 546710561, Int.ofNat 74313797,
    Int.ofNat 4093778896, Int.ofNat 2417650644, Int.negSucc 1801556650, Int.negSucc 2540870826, Int.negSucc 1641148359, Int.negSucc 387843580, Int.ofNat 444589464, Int.ofNat 539614318,
    Int.ofNat 385299895, Int.ofNat 205562904, Int.ofNat 86085439, Int.ofNat 32005392, Int.ofNat 9597975, Int.ofNat 2703648, Int.ofNat 609536, Int.ofNat 132433,
    Int.ofNat 21638, Int.ofNat 3173, Int.ofNat 144, Int.negSucc 76, Int.negSucc 39, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 5803270156254, Int.negSucc 17326845409087, Int.ofNat 27343838557674, Int.negSucc 31135665136899, Int.ofNat 20865999872446, Int.negSucc 2882034610778, Int.negSucc 14703655208000, Int.ofNat 28521318249938,
    Int.negSucc 45538906694014, Int.ofNat 59576480211097, Int.negSucc 48588189767505, Int.negSucc 2473069772646, Int.ofNat 60566285281289, Int.negSucc 68371455589209, Int.ofNat 13903327338707, Int.ofNat 43320285801292,
    Int.negSucc 42836845254829, Int.ofNat 326876096421, Int.ofNat 25885608356641, Int.negSucc 12456657033772, Int.negSucc 7539798986007, Int.ofNat 7701287594593, Int.ofNat 2130960796444, Int.negSucc 4133611920281,
    Int.negSucc 1424562991297, Int.ofNat 2357122378309, Int.ofNat 175556823648, Int.negSucc 879487479450, Int.ofNat 118177356416, Int.ofNat 279609599781, Int.ofNat 884755049256, Int.negSucc 184600387713,
    Int.negSucc 1450281516222, Int.ofNat 200357659839, Int.ofNat 892046157370, Int.negSucc 442943284561, Int.ofNat 25623173790, Int.ofNat 790471318774, Int.negSucc 538835690029, Int.negSucc 929817809779,
    Int.ofNat 560322168655, Int.ofNat 785752363943, Int.negSucc 365415416873, Int.negSucc 515947800802, Int.ofNat 180530767728, Int.ofNat 279448503697, Int.negSucc 74823437767, Int.negSucc 130969468891,
    Int.ofNat 30234596119, Int.ofNat 53722817714, Int.negSucc 14256046776, Int.negSucc 16468966961, Int.ofNat 7576335325, Int.negSucc 206081472, Int.negSucc 4647877662, Int.ofNat 3945529642,
    Int.ofNat 4299708091, Int.ofNat 339926259, Int.negSucc 1766576399, Int.negSucc 2586347437, Int.negSucc 1403515910, Int.ofNat 3682514, Int.ofNat 502114284, Int.ofNat 531685154,
    Int.ofNat 339310001, Int.ofNat 163074647, Int.ofNat 67524598, Int.ofNat 22179111, Int.ofNat 6797802, Int.ofNat 1651440, Int.ofNat 388522, Int.ofNat 69503,
    Int.ofNat 11862, Int.ofNat 1100, Int.negSucc 46, Int.negSucc 81, Int.negSucc 32, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 8375226433900, Int.negSucc 16953852334569, Int.ofNat 17292469275916, Int.negSucc 19105564964512, Int.ofNat 20893453870203, Int.negSucc 21283050098124, Int.ofNat 17942664769386, Int.negSucc 11355332460034,
    Int.ofNat 599436667155, Int.ofNat 15275550588291, Int.negSucc 33917186841149, Int.ofNat 41676794314286, Int.negSucc 23122370968070, Int.negSucc 15770703732188, Int.ofNat 41843957617061, Int.negSucc 27636373382175,
    Int.negSucc 9893786692832, Int.ofNat 28493765700688, Int.negSucc 11855028963666, Int.negSucc 11351212470266, Int.ofNat 13259627127099, Int.ofNat 10913866069, Int.negSucc 6300470102982, Int.ofNat 1150739110465,
    Int.ofNat 2205160372781, Int.ofNat 232306974851, Int.negSucc 2600271986350, Int.ofNat 576938540227, Int.ofNat 2048057416739, Int.negSucc 1100387038365, Int.ofNat 199126068892, Int.negSucc 51357286914,
    Int.negSucc 793056551278, Int.ofNat 1187270890526, Int.negSucc 860184637409, Int.negSucc 1247335056158, Int.ofNat 2581010345100, Int.ofNat 724249487843, Int.negSucc 2940985445537, Int.negSucc 277745958150,
    Int.ofNat 2230054677406, Int.ofNat 71078101069, Int.negSucc 1291051945210, Int.negSucc 5056855591, Int.ofNat 607704632466, Int.negSucc 13125269261, Int.negSucc 239694887380, Int.ofNat 17406858883,
    Int.ofNat 77191958057, Int.negSucc 14937210949, Int.negSucc 15312934565, Int.ofNat 9304045018, Int.negSucc 2978411631, Int.negSucc 4921272262, Int.ofNat 2651817584, Int.ofNat 2770708772,
    Int.ofNat 2796084314, Int.ofNat 650057392, Int.negSucc 2759251378, Int.negSucc 2427319617, Int.negSucc 842826747, Int.ofNat 159292599, Int.ofNat 599678792, Int.ofNat 491817282,
    Int.ofNat 280801233, Int.ofNat 131140468, Int.ofNat 47587615, Int.ofNat 15933344, Int.ofNat 4177360, Int.ofNat 1061372, Int.ofNat 205180, Int.ofNat 38960,
    Int.ofNat 4700, Int.ofNat 314, Int.negSucc 137, Int.negSucc 72, Int.negSucc 22, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 2974269684826, Int.negSucc 6493902594808, Int.ofNat 6912772067860, Int.negSucc 8431601305842, Int.ofNat 9942972270672, Int.negSucc 12620022696568, Int.ofNat 14771945504988, Int.negSucc 16648260166865,
    Int.ofNat 16000374078508, Int.negSucc 12332995489935, Int.ofNat 2723213138005, Int.ofNat 12187329617326, Int.negSucc 25998135681597, Int.ofNat 25979575273557, Int.negSucc 6315069814869, Int.negSucc 17868838642770,
    Int.ofNat 23883733923321, Int.negSucc 5193481669570, Int.negSucc 14305831988926, Int.ofNat 13970178236229, Int.ofNat 1544431166469, Int.negSucc 10159683539083, Int.ofNat 4117033922922, Int.ofNat 2717516234671,
    Int.negSucc 2603756280447, Int.negSucc 1272507850282, Int.ofNat 741842105540, Int.ofNat 2428328890406, Int.negSucc 1295779055516, Int.negSucc 860903507784, Int.ofNat 1670870084437, Int.negSucc 836887938857,
    Int.negSucc 746591477909, Int.ofNat 46711335427, Int.negSucc 365002622516, Int.ofNat 1630097349963, Int.ofNat 859347631792, Int.negSucc 2213310662200, Int.negSucc 813350609128, Int.ofNat 1673597349247,
    Int.ofNat 554355279076, Int.negSucc 868554224392, Int.negSucc 299087279594, Int.ofNat 319077840828, Int.ofNat 128138174673, Int.negSucc 68601244834, Int.negSucc 41927455917, Int.negSucc 11089445285,
    Int.ofNat 10582339946, Int.ofNat 23192789612, Int.negSucc 3870237386, Int.negSucc 14554074801, Int.ofNat 3050289775, Int.ofNat 2588185226, Int.negSucc 2597114135, Int.ofNat 4067212711,
    Int.ofNat 3745469011, Int.negSucc 1650963826, Int.negSucc 2727747068, Int.negSucc 1945652529, Int.negSucc 605791630, Int.ofNat 460576236, Int.ofNat 599065901, Int.ofNat 434319903,
    Int.ofNat 233184993, Int.ofNat 94656712, Int.ofNat 34819898, Int.ofNat 9884583, Int.ofNat 2712389, Int.ofNat 563261, Int.ofNat 116575, Int.ofNat 16316,
    Int.ofNat 1914, Int.negSucc 138, Int.negSucc 141, Int.negSucc 51, Int.negSucc 16, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 1289704435528, Int.ofNat 2218386859536, Int.negSucc 1987714369621, Int.ofNat 1007680189841, Int.ofNat 28586069412, Int.negSucc 1886215191154, Int.ofNat 4151385824627, Int.negSucc 7097340585547,
    Int.ofNat 10307212530308, Int.negSucc 12828262921791, Int.ofNat 13786331685379, Int.negSucc 10151026848071, Int.ofNat 1407232823507, Int.ofNat 11627365230711, Int.negSucc 18966127082408, Int.ofNat 13745783123482,
    Int.ofNat 3168446624563, Int.negSucc 15237832123449, Int.ofNat 10849036434378, Int.ofNat 3533496254315, Int.negSucc 10935044186753, Int.ofNat 3678690130415, Int.ofNat 4937913572721, Int.negSucc 5180182336097,
    Int.negSucc 795741514112, Int.ofNat 3212328549099, Int.ofNat 61171182958, Int.negSucc 1216808019502, Int.negSucc 83191199066, Int.ofNat 1040776678779, Int.ofNat 59239782832, Int.negSucc 1612811025203,
    Int.negSucc 220156216031, Int.ofNat 1547131166845, Int.ofNat 85928826739, Int.negSucc 816008118522, Int.ofNat 491090152003, Int.ofNat 92285866364, Int.negSucc 993071836635, Int.ofNat 241929802445,
    Int.ofNat 1058362817472, Int.negSucc 257596113988, Int.negSucc 796193317019, Int.ofNat 163390826912, Int.ofNat 471767856318, Int.negSucc 83399289610, Int.negSucc 234388127989, Int.ofNat 42349578490,
    Int.ofNat 99713665812, Int.negSucc 24582533688, Int.negSucc 32825574861, Int.ofNat 14592142725, Int.ofNat 3546321408, Int.negSucc 8041036248, Int.ofNat 3740225091, Int.ofNat 5117953834,
    Int.ofNat 524369249, Int.negSucc 1498238137, Int.negSucc 2859826380, Int.negSucc 1728070329, Int.negSucc 22387294, Int.ofNat 542843268, Int.ofNat 590373326, Int.ofNat 376114356,
    Int.ofNat 174033902, Int.ofNat 70888987, Int.ofNat 21899241, Int.ofNat 6501868, Int.ofNat 1447433, Int.ofNat 323299, Int.ofNat 50137, Int.ofNat 7408,
    Int.ofNat 187, Int.negSucc 229, Int.negSucc 111, Int.negSucc 39, Int.negSucc 9, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2815731326576, Int.ofNat 5671558508588, Int.negSucc 5532955408077, Int.ofNat 5432624710530, Int.negSucc 5003586129958, Int.ofNat 4473559609806, Int.negSucc 3300320652305, Int.ofNat 1774938018914,
    Int.ofNat 781315398394, Int.negSucc 3754230475183, Int.ofNat 7498231677458, Int.negSucc 10352649450647, Int.ofNat 11237034960292, Int.negSucc 7128929571059, Int.negSucc 1684604456061, Int.ofNat 11464864356839,
    Int.negSucc 13978983952930, Int.ofNat 5795246947698, Int.ofNat 6161144975305, Int.negSucc 10287939631109, Int.ofNat 2975447057485, Int.ofNat 5128946057572, Int.negSucc 4859004232869, Int.negSucc 1987885178521,
    Int.ofNat 4931511517289, Int.negSucc 955791477755, Int.negSucc 2962874388235, Int.ofNat 2670565284779, Int.ofNat 377306981596, Int.negSucc 950349457313, Int.negSucc 119998085435, Int.negSucc 955385221845,
    Int.ofNat 1377605512983, Int.ofNat 110610428606, Int.negSucc 1955372851426, Int.ofNat 2118090526260, Int.ofNat 1475871031454, Int.negSucc 3322774887412, Int.negSucc 731174249311, Int.ofNat 2977459390350,
    Int.ofNat 243785887492, Int.negSucc 1930505462347, Int.negSucc 36166813999, Int.ofNat 988128517499, Int.negSucc 26726985339, Int.negSucc 415364527506, Int.ofNat 36661421423, Int.ofNat 141583273086,
    Int.negSucc 29046534576, Int.negSucc 32273362426, Int.ofNat 16535452053, Int.negSucc 1574099291, Int.negSucc 6786500897, Int.ofNat 3763896509, Int.ofNat 2195946950, Int.ofNat 2624699490,
    Int.ofNat 1477870190, Int.negSucc 2966587758, Int.negSucc 2810885749, Int.negSucc 903532101, Int.ofNat 168409677, Int.ofNat 673304695, Int.ofNat 541163199, Int.ofNat 294289424,
    Int.ofNat 134193593, Int.ofNat 45432818, Int.ofNat 14641801, Int.ofNat 3495424, Int.ofNat 838882, Int.ofNat 141030, Int.ofNat 23881, Int.ofNat 1707,
    Int.negSucc 248, Int.negSucc 219, Int.negSucc 87, Int.negSucc 22, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2075214597906, Int.ofNat 4152482421568, Int.negSucc 4396792268306, Int.ofNat 4643954899272, Int.negSucc 5008956764095, Int.ofNat 5346422720535, Int.negSucc 5491482097810, Int.ofNat 5478627411490,
    Int.negSucc 4697394050719, Int.ofNat 3489800676776, Int.negSucc 810578350197, Int.negSucc 2301002483030, Int.ofNat 6648178748798, Int.negSucc 9469122593476, Int.ofNat 9976666001433, Int.negSucc 4926536828697,
    Int.negSucc 3348429583488, Int.ofNat 10057836997266, Int.negSucc 9311647405260, Int.ofNat 1004631777836, Int.ofNat 5508552340317, Int.negSucc 5073426346653, Int.negSucc 1579892260596, Int.ofNat 4329947795224,
    Int.negSucc 348160444284, Int.negSucc 3681692698852, Int.ofNat 3566790529283, Int.ofNat 1279360173739, Int.negSucc 3118039561267, Int.ofNat 834036528177, Int.ofNat 77188730574, Int.negSucc 563443974913,
    Int.ofNat 396795036868, Int.negSucc 654246760455, Int.ofNat 1644218365611, Int.ofNat 1182336871225, Int.negSucc 3096933937012, Int.negSucc 972446698435, Int.ofNat 2816811464341, Int.ofNat 565062023615,
    Int.negSucc 1702910539461, Int.negSucc 257353042476, Int.ofNat 739655749635, Int.ofNat 89138743867, Int.negSucc 219188401068, Int.negSucc 18084592062, Int.ofNat 20170315880, Int.negSucc 307120987,
    Int.ofNat 28147855744, Int.negSucc 1818404525, Int.negSucc 23439732693, Int.ofNat 5357912462, Int.ofNat 7039079850, Int.negSucc 5245532924, Int.ofNat 3335650491, Int.ofNat 5090778286,
    Int.negSucc 1867379182, Int.negSucc 3100601912, Int.negSucc 2037831902, Int.negSucc 646926747, Int.ofNat 564836701, Int.ofNat 671566341, Int.ofNat 453890068, Int.ofNat 235397385,
    Int.ofNat 88209531, Int.ofNat 30999274, Int.ofNat 7951544, Int.ofNat 2047694, Int.ofNat 369139, Int.ofNat 68851, Int.ofNat 6799, Int.ofNat 129,
    Int.negSucc 387, Int.negSucc 179, Int.negSucc 53, Int.negSucc 16, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 300073175604, Int.negSucc 106598646722, Int.ofNat 264987343447, Int.ofNat 604618981611, Int.negSucc 786328147672, Int.ofNat 2078515102429, Int.negSucc 2573809534170, Int.ofNat 4166465764005,
    Int.negSucc 4694625521728, Int.ofNat 5965352445452, Int.negSucc 5659465718973, Int.ofNat 5208693394806, Int.negSucc 2698641396613, Int.negSucc 760959722271, Int.ofNat 5050583234423, Int.negSucc 8395099922472,
    Int.ofNat 7573080144570, Int.negSucc 3040099833578, Int.negSucc 4512829152905, Int.ofNat 7440142614821, Int.negSucc 4574089245856, Int.negSucc 2054468299614, Int.ofNat 5123689029861, Int.negSucc 1273563381806,
    Int.negSucc 2624628058445, Int.ofNat 3065298544181, Int.ofNat 1039920148341, Int.negSucc 3169755256862, Int.ofNat 314763305318, Int.ofNat 1540600093169, Int.negSucc 1259456470824, Int.negSucc 742809468334,
    Int.ofNat 1392111816535, Int.ofNat 1098219090368, Int.negSucc 977336237032, Int.negSucc 1072583998414, Int.ofNat 453534582721, Int.ofNat 325253318912, Int.negSucc 88290993387, Int.ofNat 397938317426,
    Int.negSucc 65071342894, Int.negSucc 644344041006, Int.ofNat 85296415751, Int.ofNat 531821921124, Int.negSucc 64105137213, Int.negSucc 323439986192, Int.ofNat 45636958385, Int.ofNat 158954735984,
    Int.negSucc 34298644315, Int.negSucc 60769744716, Int.ofNat 23487932557, Int.ofNat 12399944482, Int.negSucc 13017428136, Int.ofNat 2850451679, Int.ofNat 6751416581, Int.ofNat 107287328,
    Int.negSucc 1737705609, Int.negSucc 3016061528, Int.negSucc 1870597939, Int.ofNat 134464155, Int.ofNat 660475796, Int.ofNat 629255470, Int.ofNat 380430721, Int.ofNat 160042989,
    Int.ofNat 61712599, Int.ofNat 17064387, Int.ofNat 4717936, Int.ofNat 907226, Int.ofNat 182844, Int.ofNat 21404, Int.ofNat 1860, Int.negSucc 580,
    Int.negSucc 340, Int.negSucc 113, Int.negSucc 38, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2068985820856, Int.negSucc 3868323212013, Int.ofNat 4101682589092, Int.negSucc 3778208100265, Int.ofNat 3849209025675, Int.negSucc 3319051172923, Int.ofNat 2966551740788, Int.negSucc 1991537855447,
    Int.ofNat 930794228460, Int.ofNat 591211142844, Int.negSucc 2284295531954, Int.ofNat 3784315056690, Int.negSucc 4994475757360, Int.ofNat 4698087198803, Int.negSucc 3252565844757, Int.negSucc 405884557025,
    Int.ofNat 4070207968608, Int.negSucc 6597317663564, Int.ofNat 4853190410869, Int.ofNat 356175430795, Int.negSucc 5496038936325, Int.ofNat 6228972566383, Int.negSucc 1271819429396, Int.negSucc 3628279534046,
    Int.ofNat 4383623184784, Int.negSucc 593077657262, Int.negSucc 2233434077642, Int.ofNat 1001340601762, Int.ofNat 800281384596, Int.negSucc 590032745856, Int.negSucc 1711013220890, Int.ofNat 1589159172299,
    Int.ofNat 1758165379742, Int.negSucc 2605276273939, Int.ofNat 258380653493, Int.ofNat 2414909105504, Int.negSucc 2420689310484, Int.negSucc 1470292217541, Int.ofNat 3111883914943, Int.ofNat 609880716504,
    Int.negSucc 2497808069445, Int.negSucc 141181480249, Int.ofNat 1499787004476, Int.negSucc 31987453701, Int.negSucc 721366182681, Int.ofNat 67978514686, Int.ofNat 281868092354, Int.negSucc 56463353894,
    Int.negSucc 81732539838, Int.ofNat 32999150747, Int.ofNat 9350210876, Int.negSucc 13363192908, Int.ofNat 4192831732, Int.ofNat 3455566094, Int.ofNat 1721287116, Int.ofNat 1668286674,
    Int.negSucc 3264197771, Int.negSucc 3175203020, Int.negSucc 689430131, Int.ofNat 358052464, Int.ofNat 762381097, Int.ofNat 560829454, Int.ofNat 270654335, Int.ofNat 115470410,
    Int.ofNat 34577659, Int.ofNat 10282438, Int.ofNat 2104746, Int.ofNat 453949, Int.ofNat 59293, Int.ofNat 7374, Int.negSucc 629, Int.negSucc 584,
    Int.negSucc 228, Int.negSucc 82, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 433477124067, Int.negSucc 737965559778, Int.ofNat 1117011664617, Int.negSucc 1221407667051, Int.ofNat 1814928784980, Int.negSucc 2068243263418, Int.ofNat 2724525205666, Int.negSucc 2893149402532,
    Int.ofNat 3242919652703, Int.negSucc 2889797832551, Int.ofNat 2376005822297, Int.negSucc 1091690185486, Int.negSucc 517982390275, Int.ofNat 2265816965564, Int.negSucc 3740791366256, Int.ofNat 3644884344582,
    Int.negSucc 2208823577867, Int.negSucc 1538966957636, Int.ofNat 4757688406884, Int.negSucc 6147661309977, Int.ofNat 3146335755449, Int.ofNat 2494495050284, Int.negSucc 6017462960503, Int.ofNat 5329455901275,
    Int.ofNat 89799691407, Int.negSucc 3533671700088, Int.ofNat 2918938497983, Int.negSucc 588106254192, Int.negSucc 1212040997238, Int.negSucc 535355273966, Int.ofNat 666764479223, Int.ofNat 1981513649798,
    Int.negSucc 2053998049841, Int.ofNat 216166539776, Int.ofNat 2778982322837, Int.negSucc 3355035952952, Int.negSucc 2135626046603, Int.ofNat 4374042503170, Int.ofNat 1083906325775, Int.negSucc 3372981391688,
    Int.negSucc 357676596899, Int.ofNat 1858897332641, Int.ofNat 36852347084, Int.negSucc 769987197220, Int.ofNat 50074719622, Int.ofNat 226233781496, Int.negSucc 45200165329, Int.negSucc 25147228960,
    Int.ofNat 18755960945, Int.negSucc 20133365568, Int.ofNat 247627316, Int.ofNat 12028595858, Int.negSucc 5985614640, Int.ofNat 1515829424, Int.ofNat 6336853197, Int.negSucc 2376992287,
    Int.negSucc 3872454087, Int.negSucc 1820628226, Int.negSucc 385780170, Int.ofNat 755955923, Int.ofNat 740471433, Int.ofNat 424813135, Int.ofNat 202840289, Int.ofNat 66184085,
    Int.ofNat 21228922, Int.ofNat 4624716, Int.ofNat 1062379, Int.ofNat 150390, Int.ofNat 22325, Int.negSucc 26, Int.negSucc 890, Int.negSucc 431,
    Int.negSucc 167, Int.negSucc 40, Int.negSucc 12, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1166255749957, Int.ofNat 2643656683181, Int.negSucc 2195428839290, Int.ofNat 2309284124321, Int.negSucc 1713246618401, Int.ofNat 1502772897168, Int.negSucc 733807355159, Int.ofNat 87858707397,
    Int.ofNat 752807597596, Int.negSucc 1727952764807, Int.ofNat 2198572967079, Int.negSucc 2931847467490, Int.ofNat 2206800610392, Int.negSucc 1806382138958, Int.negSucc 551227165965, Int.ofNat 2028111296406,
    Int.negSucc 4182787041258, Int.ofNat 4071396648880, Int.negSucc 2059044551617, Int.negSucc 1418548324482, Int.ofNat 5497803711428, Int.negSucc 5274338267536, Int.ofNat 2595236768532, Int.ofNat 2839427893390,
    Int.negSucc 5266621239817, Int.ofNat 2708987526179, Int.ofNat 418174697937, Int.negSucc 3014651929694, Int.ofNat 1013918405840, Int.ofNat 1156842529305, Int.ofNat 371301394975, Int.negSucc 819044651302,
    Int.ofNat 568937037357, Int.ofNat 1140280417025, Int.negSucc 2790232559229, Int.negSucc 930984800253, Int.ofNat 3375145945568, Int.ofNat 419003232375, Int.negSucc 2250984318535, Int.negSucc 69336665087,
    Int.ofNat 875678005428, Int.negSucc 44555457269, Int.negSucc 79369538025, Int.ofNat 38410677823, Int.negSucc 169701728911, Int.negSucc 3801903954, Int.ofNat 160229300236, Int.negSucc 21289043486,
    Int.negSucc 87235594619, Int.ofNat 26776261582, Int.ofNat 27704050333, Int.negSucc 18718797859, Int.negSucc 535029410, Int.ofNat 9948481950, Int.negSucc 604906763, Int.negSucc 3034759783,
    Int.negSucc 2936983633, Int.negSucc 1634941250, Int.ofNat 487233197, Int.ofNat 842531251, Int.ofNat 614482001, Int.ofNat 333837638, Int.ofNat 119670551, Int.ofNat 41561899,
    Int.ofNat 9645487, Int.ofNat 2355239, Int.ofNat 355901, Int.ofNat 58959, Int.ofNat 2473, Int.negSucc 1120, Int.negSucc 764, Int.negSucc 322,
    Int.negSucc 86, Int.negSucc 27, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1596171299205, Int.ofNat 2839804454568, Int.negSucc 3310119071948, Int.ofNat 3007443506338, Int.negSucc 3560916638305, Int.ofNat 3142774644073, Int.negSucc 3615157496963, Int.ofNat 2825322585064,
    Int.negSucc 2923960212953, Int.ofNat 1519208806812, Int.negSucc 982498726588, Int.negSucc 931830506899, Int.ofNat 1901633573236, Int.negSucc 3367790784178, Int.ofNat 3689477145354, Int.negSucc 3014743628747,
    Int.ofNat 1520153139112, Int.ofNat 1535118102198, Int.negSucc 3270955411887, Int.ofNat 4643269554740, Int.negSucc 2442917362252, Int.negSucc 781567558647, Int.ofNat 3663638740690, Int.negSucc 4070880132076,
    Int.ofNat 355439102844, Int.ofNat 2360373373331, Int.negSucc 3064315224406, Int.ofNat 220713552847, Int.ofNat 2792915530005, Int.negSucc 1283028459221, Int.negSucc 1162320735405, Int.ofNat 2374063755984,
    Int.negSucc 529537702373, Int.negSucc 2718245890204, Int.ofNat 1495963523735, Int.ofNat 1412726207043, Int.negSucc 1514055016082, Int.ofNat 402494672564, Int.ofNat 990218914506, Int.negSucc 1373072420245,
    Int.negSucc 443891623596, Int.ofNat 1350610148268, Int.ofNat 106507426158, Int.negSucc 891518864357, Int.ofNat 37582360809, Int.ofNat 450374126633, Int.negSucc 70825833392, Int.negSucc 173728218074,
    Int.ofNat 54908497534, Int.ofNat 42326293350, Int.negSucc 27502464713, Int.negSucc 1175118440, Int.ofNat 9124259460, Int.ofNat 798482060, Int.ofNat 128763533, Int.negSucc 3501779183,
    Int.negSucc 3251382147, Int.negSucc 149575624, Int.ofNat 744174324, Int.ofNat 809091655, Int.ofNat 513004015, Int.ofNat 204337751, Int.ofNat 77220090, Int.ofNat 19124565,
    Int.ofNat 4961552, Int.ofNat 793884, Int.ofNat 142223, Int.ofNat 9599, Int.negSucc 894, Int.negSucc 1256, Int.negSucc 580, Int.negSucc 172,
    Int.negSucc 59, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 309459038931, Int.negSucc 785481887506, Int.ofNat 315624882783, Int.negSucc 165030942828, Int.negSucc 598573423030, Int.ofNat 1070242178319, Int.negSucc 2059771093418, Int.ofNat 2754631006647,
    Int.negSucc 3716362267576, Int.ofNat 4295516452627, Int.negSucc 4681062720775, Int.ofNat 4531361528565, Int.negSucc 3661211144722, Int.ofNat 2299436488177, Int.negSucc 128981618508, Int.negSucc 1800990926174,
    Int.ofNat 3655199326872, Int.negSucc 3927679190266, Int.ofNat 3047256090283, Int.negSucc 604681385064, Int.negSucc 1791483911253, Int.ofNat 2840933220923, Int.negSucc 1832780589268, Int.negSucc 818762060852,
    Int.ofNat 2097526936635, Int.negSucc 1239784791585, Int.negSucc 1708754681470, Int.ofNat 3041307088579, Int.negSucc 674954636259, Int.negSucc 2626859939902, Int.ofNat 4023140194443, Int.negSucc 453877510395,
    Int.negSucc 3978477308951, Int.ofNat 3208060302941, Int.ofNat 432353744899, Int.negSucc 3612766861105, Int.ofNat 2914768646948, Int.ofNat 2399863417585, Int.negSucc 3846462250044, Int.negSucc 1051193974527,
    Int.ofNat 2952670679379, Int.ofNat 247398466446, Int.negSucc 1645801327902, Int.ofNat 58838534306, Int.ofNat 702276302913, Int.negSucc 107178490736, Int.negSucc 217484893099, Int.ofNat 67977229256,
    Int.ofNat 33180176356, Int.negSucc 23468849100, Int.ofNat 6565892615, Int.ofNat 915483649, Int.negSucc 210601788, Int.ofNat 5709486049, Int.negSucc 2957407122, Int.negSucc 4794667856,
    Int.negSucc 1172177269, Int.ofNat 288756591, Int.ofNat 947203463, Int.ofNat 731845179, Int.ofNat 329217800, Int.ofNat 136233817, Int.ofNat 36091530, Int.ofNat 9952383,
    Int.ofNat 1679061, Int.ofNat 320075, Int.ofNat 26850, Int.ofNat 652, Int.negSucc 1908, Int.negSucc 979, Int.negSucc 327, Int.negSucc 120,
    Int.negSucc 22, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2894849035167, Int.negSucc 6009817612609, Int.ofNat 5748718575068, Int.negSucc 5917402581869, Int.ofNat 5502443754640, Int.negSucc 5484781296155, Int.ofNat 4704216117396, Int.negSucc 4275079507969,
    Int.ofNat 2915396073038, Int.negSucc 1895544128854, Int.negSucc 13133957938, Int.ofNat 1465607713122, Int.negSucc 3291077896496, Int.ofNat 4390903068194, Int.negSucc 4838521918812, Int.ofNat 4477937273358,
    Int.negSucc 2627482053219, Int.ofNat 851945236953, Int.ofNat 1823300800362, Int.negSucc 2634027527096, Int.ofNat 2691262066336, Int.negSucc 1104547883342, Int.negSucc 935721080409, Int.ofNat 830259194132,
    Int.negSucc 299827293442, Int.negSucc 1951726924061, Int.ofNat 1780381126226, Int.ofNat 1170652005887, Int.negSucc 3041284470047, Int.ofNat 3678310760159, Int.ofNat 650205888318, Int.negSucc 5183470585243,
    Int.ofNat 3154307079967, Int.ofNat 881048912378, Int.negSucc 4464521847915, Int.ofNat 3900278167507, Int.ofNat 3199173863920, Int.negSucc 5233001479777, Int.negSucc 1400409292648, Int.ofNat 3846041385449,
    Int.ofNat 291545766929, Int.negSucc 1943621479718, Int.ofNat 96884899247, Int.ofNat 682968445673, Int.negSucc 124154761799, Int.negSucc 124468333780, Int.ofNat 54799409785, Int.negSucc 30765149993,
    Int.negSucc 1130409739, Int.ofNat 30866822544, Int.negSucc 15224469712, Int.negSucc 5404954448, Int.ofNat 12590356560, Int.negSucc 1099928642, Int.negSucc 5504507788, Int.negSucc 2427453615,
    Int.negSucc 676684411, Int.ofNat 934822090, Int.ofNat 959663959, Int.ofNat 499757926, Int.ofNat 228323277, Int.ofNat 64893144, Int.ofNat 19037836, Int.ofNat 3379246,
    Int.ofNat 679576, Int.ofNat 64614, Int.ofNat 5238, Int.negSucc 2646, Int.negSucc 1542, Int.negSucc 587, Int.negSucc 230, Int.negSucc 47,
    Int.negSucc 15, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 520023156565, Int.negSucc 1698433635759, Int.ofNat 1375533437744, Int.negSucc 2317542186642, Int.ofNat 2337792996337, Int.negSucc 3433920186533, Int.ofNat 3731462396715, Int.negSucc 4693248936252,
    Int.ofNat 5058080101430, Int.negSucc 5378179906136, Int.ofNat 5429509433331, Int.negSucc 4507932870165, Int.ofNat 3880688231372, Int.negSucc 1541437207102, Int.ofNat 390881214104, Int.ofNat 2339614991989,
    Int.negSucc 2944229513490, Int.ofNat 3870308841833, Int.negSucc 2881512185293, Int.ofNat 957988286359, Int.ofNat 268890556358, Int.negSucc 2245266670263, Int.ofNat 835104300562, Int.negSucc 78104947005,
    Int.negSucc 1331798588935, Int.ofNat 1388738533917, Int.ofNat 1779792024550, Int.negSucc 2372528854038, Int.ofNat 2267414813255, Int.ofNat 893968301718, Int.negSucc 4918443551990, Int.ofNat 2380490600061,
    Int.ofNat 1416876758699, Int.negSucc 3805792901354, Int.ofNat 3528514008187, Int.ofNat 2673457873410, Int.negSucc 4986738601456, Int.negSucc 934952402219, Int.ofNat 3407869163502, Int.negSucc 43991655328,
    Int.negSucc 1360740722970, Int.ofNat 254027579748, Int.ofNat 176788093941, Int.negSucc 146022167110, Int.ofNat 189490314971, Int.ofNat 18647654805, Int.negSucc 173345813294, Int.ofNat 37456662017,
    Int.ofNat 75679520185, Int.negSucc 36134190619, Int.negSucc 14545377781, Int.ofNat 18331942620, Int.ofNat 1471144710, Int.negSucc 4427034268, Int.negSucc 3532831790, Int.negSucc 2239012323,
    Int.ofNat 656096985, Int.ofNat 1135402034, Int.ofNat 713084371, Int.ofNat 363633829, Int.ofNat 111266431, Int.ofNat 34770485, Int.ofNat 6486510, Int.ofNat 1369842,
    Int.ofNat 141377, Int.ofNat 16015, Int.negSucc 3268, Int.negSucc 2259, Int.negSucc 993, Int.negSucc 417, Int.negSucc 95, Int.negSucc 31,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2034511077615, Int.ofNat 4450316760592, Int.negSucc 3876908848277, Int.ofNat 4118554022799, Int.negSucc 3228442342431, Int.ofNat 3309144935100, Int.negSucc 1956545395008, Int.ofNat 1826512615573,
    Int.ofNat 27045573792, Int.negSucc 337584689817, Int.ofNat 2408424744791, Int.negSucc 2642611768224, Int.ofNat 4147141603665, Int.negSucc 3810507944197, Int.ofNat 3692876842913, Int.negSucc 2502894456860,
    Int.ofNat 461223920847, Int.ofNat 764525278744, Int.negSucc 3041679142537, Int.ofNat 2434027246011, Int.negSucc 2276574848430, Int.negSucc 164237108399, Int.ofNat 2099056774808, Int.negSucc 2123440208490,
    Int.ofNat 1723722980540, Int.ofNat 1815627502512, Int.negSucc 2854764327721, Int.ofNat 1983585242823, Int.ofNat 346703682512, Int.negSucc 4080250146815, Int.ofNat 2611024785762, Int.ofNat 864393062361,
    Int.negSucc 2931359694378, Int.ofNat 3247215846220, Int.ofNat 1112661217950, Int.negSucc 3821401077447, Int.ofNat 535841151451, Int.ofNat 1756936959978, Int.negSucc 975714732719, Int.ofNat 184253947293,
    Int.ofNat 645866980095, Int.negSucc 887915056963, Int.negSucc 216906524100, Int.ofNat 748208702963, Int.negSucc 23783144375, Int.negSucc 392985259957, Int.ofNat 82818603035, Int.ofNat 134794691822,
    Int.negSucc 55454338583, Int.negSucc 23731600715, Int.ofNat 19707495302, Int.ofNat 3044443084, Int.negSucc 696034402, Int.negSucc 3885640667, Int.negSucc 4345407600, Int.negSucc 334625,
    Int.ofNat 1164456600, Int.ofNat 952697683, Int.ofNat 550447822, Int.ofNat 182087008, Int.ofNat 60696218, Int.ofNat 11893603, Int.ofNat 2631185, Int.ofNat 288235,
    Int.ofNat 38404, Int.negSucc 3394, Int.negSucc 3056, Int.negSucc 1583, Int.negSucc 713, Int.negSucc 181, Int.negSucc 63, Int.negSucc 6,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1828733244107, Int.ofNat 4245784858910, Int.negSucc 3759552575735, Int.ofNat 4402228358929, Int.negSucc 3981780879287, Int.ofNat 4528689837465, Int.negSucc 4058897596874, Int.ofNat 4241877956192,
    Int.negSucc 3548961921122, Int.ofNat 3033682054823, Int.negSucc 1987897520232, Int.ofNat 592379364277, Int.ofNat 646993404939, Int.negSucc 2546560627238, Int.ofNat 3258254670586, Int.negSucc 4459411161525,
    Int.ofNat 3576168685585, Int.negSucc 2731346567358, Int.ofNat 190353771806, Int.ofNat 2193118984573, Int.negSucc 3855291148587, Int.ofNat 4499291883031, Int.negSucc 2183257673075, Int.negSucc 489323018110,
    Int.ofNat 3894423590865, Int.negSucc 4688310403379, Int.ofNat 2288190701250, Int.ofNat 1269246353427, Int.negSucc 4767418095925, Int.ofNat 3795523879377, Int.ofNat 46367379002, Int.negSucc 3436375580573,
    Int.ofNat 4160188746323, Int.negSucc 208268696060, Int.negSucc 3192399505857, Int.ofNat 2552490247401, Int.negSucc 216937917706, Int.negSucc 2466596550865, Int.ofNat 2320813629577, Int.ofNat 1321741934845,
    Int.negSucc 2376086938338, Int.negSucc 371085212058, Int.ofNat 1490355509474, Int.negSucc 54189443894, Int.negSucc 654501896063, Int.ofNat 123448443574, Int.ofNat 189526485305, Int.negSucc 66236096163,
    Int.negSucc 24977659987, Int.ofNat 13843693441, Int.ofNat 874526055, Int.ofNat 6101744980, Int.negSucc 2770581065, Int.negSucc 6746013010, Int.negSucc 1102010538, Int.ofNat 924657448,
    Int.ofNat 1184286275, Int.ofNat 792041035, Int.ofNat 284659156, Int.ofNat 101366763, Int.ofNat 20855445, Int.ofNat 4826686, Int.ofNat 554509, Int.ofNat 81239,
    Int.negSucc 2428, Int.negSucc 3784, Int.negSucc 2373, Int.negSucc 1148, Int.negSucc 330, Int.negSucc 122, Int.negSucc 14, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 461829049703, Int.ofNat 990683805801, Int.negSucc 1224605770278, Int.ofNat 1581016597388, Int.negSucc 2106866328913, Int.ofNat 2707902305530, Int.negSucc 3451719712851, Int.ofNat 4152690438615,
    Int.negSucc 4886622042863, Int.ofNat 5350436008251, Int.negSucc 5620181392562, Int.ofNat 5301304550141, Int.negSucc 4529892000463, Int.ofNat 2940821279683, Int.negSucc 924560903448, Int.negSucc 1662012574950,
    Int.ofNat 3943588722110, Int.negSucc 5793095902266, Int.ofNat 6063476553192, Int.negSucc 4792350514100, Int.ofNat 1740791034557, Int.ofNat 2257571885344, Int.negSucc 5352954103444, Int.ofNat 6766291573558,
    Int.negSucc 4363102201678, Int.ofNat 30875447689, Int.ofNat 4627745444850, Int.negSucc 6867271104892, Int.ofNat 3735627263246, Int.ofNat 1082423942708, Int.negSucc 5440474217027, Int.ofNat 5650807875400,
    Int.ofNat 63551454657, Int.negSucc 4126773580042, Int.ofNat 4149418245053, Int.negSucc 1320882824704, Int.negSucc 4170639309544, Int.ofNat 4354130303172, Int.ofNat 2217928567545, Int.negSucc 3987263904722,
    Int.negSucc 608620857702, Int.ofNat 2291174920102, Int.negSucc 66324114031, Int.negSucc 900329299713, Int.ofNat 153451687645, Int.ofNat 213361043192, Int.negSucc 64577518299, Int.negSucc 7887063405,
    Int.negSucc 455538039, Int.negSucc 8219868940, Int.ofNat 15624213667, Int.ofNat 442423802, Int.negSucc 8986161856, Int.negSucc 2630797231, Int.ofNat 283906016, Int.ofNat 1354902546,
    Int.ofNat 1083321658, Int.ofNat 425504397, Int.ofNat 162116896, Int.ofNat 35004484, Int.ofNat 8467902, Int.ofNat 1013666, Int.ofNat 158160, Int.ofNat 456,
    Int.negSucc 4216, Int.negSucc 3339, Int.negSucc 1741, Int.negSucc 572, Int.negSucc 223, Int.negSucc 29, Int.negSucc 8, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3300905218758, Int.negSucc 6094505467433, Int.ofNat 6422064199333, Int.negSucc 5723709304281, Int.ofNat 5768584881716, Int.negSucc 4777588213081, Int.ofNat 4334544130512, Int.negSucc 2927676999189,
    Int.ofNat 1772058957213, Int.ofNat 43381755540, Int.negSucc 1943420096005, Int.ofNat 3782702893995, Int.negSucc 5931222507147, Int.ofNat 6836490833206, Int.negSucc 8003622012291, Int.ofNat 6736939314866,
    Int.negSucc 5486811705846, Int.ofNat 1817450898765, Int.ofNat 1785697312052, Int.negSucc 5357062760833, Int.ofNat 8154583804986, Int.negSucc 7197565139936, Int.ofNat 5185549216584, Int.ofNat 583145939316,
    Int.negSucc 5439882924167, Int.ofNat 7627650257878, Int.negSucc 7147908037572, Int.ofNat 601450187595, Int.ofNat 4667951448212, Int.negSucc 7129992162279, Int.ofNat 5713621545984, Int.ofNat 2237957421328,
    Int.negSucc 6300845235089, Int.ofNat 4369433263356, Int.negSucc 742378220384, Int.negSucc 5547663536487, Int.ofNat 5545505930266, Int.ofNat 3174262138676, Int.negSucc 5365512979467, Int.negSucc 897254265880,
    Int.ofNat 3017773153659, Int.negSucc 69527765744, Int.negSucc 1078369355650, Int.ofNat 177062886258, Int.ofNat 183344508296, Int.negSucc 52278170780, Int.ofNat 36627193543, Int.negSucc 21849305621,
    Int.negSucc 26832604833, Int.ofNat 26700558873, Int.ofNat 6066565595, Int.negSucc 10472835174, Int.negSucc 4455280380, Int.negSucc 871674702, Int.ofNat 1397582269, Int.ofNat 1408348378,
    Int.ofNat 608766567, Int.ofNat 248528452, Int.ofNat 56281914, Int.ofNat 14221600, Int.ofNat 1767744, Int.ofNat 289067, Int.ofNat 6298, Int.negSucc 4080,
    Int.negSucc 4396, Int.negSucc 2480, Int.negSucc 942, Int.negSucc 390, Int.negSucc 57, Int.negSucc 18, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2332740932647, Int.negSucc 5071163581186, Int.ofNat 5008599452559, Int.negSucc 5839663695788, Int.ofNat 5954664823040, Int.negSucc 7186945386572, Int.ofNat 7200640575083, Int.negSucc 8620789338746,
    Int.ofNat 8102821949834, Int.negSucc 9210897520903, Int.ofNat 7634763469893, Int.negSucc 7669140512470, Int.ofNat 4718358735489, Int.negSucc 3029188333353, Int.negSucc 768210782220, Int.ofNat 3891910860353,
    Int.negSucc 6582639185273, Int.ofNat 9173790341616, Int.negSucc 8046194427949, Int.ofNat 7317372896075, Int.negSucc 1949616242316, Int.negSucc 2282658460094, Int.ofNat 6773391214355, Int.negSucc 9517066266858,
    Int.ofNat 6276763618126, Int.negSucc 2876722483453, Int.negSucc 4420080384224, Int.ofNat 8464637708914, Int.negSucc 6270884710345, Int.ofNat 2864242559220, Int.ofNat 5159033442282, Int.negSucc 8116685028215,
    Int.ofNat 2839364882425, Int.ofNat 1445173448797, Int.negSucc 6077693918897, Int.ofNat 5402183248376, Int.ofNat 3990937884867, Int.negSucc 6204943002760, Int.negSucc 1196813229320, Int.ofNat 3578454597526,
    Int.negSucc 77815069096, Int.negSucc 1170512716307, Int.ofNat 206153708668, Int.ofNat 93402104025, Int.negSucc 36769642566, Int.ofNat 111825721386, Int.negSucc 46585799840, Int.negSucc 55859543158,
    Int.ofNat 37583001370, Int.ofNat 13923305255, Int.negSucc 10615556375, Int.negSucc 6334542070, Int.negSucc 2604818641, Int.ofNat 1242322858, Int.ofNat 1740034015, Int.ofNat 834545271,
    Int.ofNat 365561792, Int.ofNat 86750233, Int.ofNat 22881312, Int.ofNat 2947495, Int.ofNat 501133, Int.ofNat 16310, Int.negSucc 3132, Int.negSucc 5388,
    Int.negSucc 3306, Int.negSucc 1475, Int.negSucc 649, Int.negSucc 106, Int.negSucc 36, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4010800706495, Int.ofNat 6551320550117, Int.negSucc 7724858370063, Int.ofNat 5959011625170, Int.negSucc 6713272634798, Int.ofNat 4586002935959, Int.negSucc 4677023650435, Int.ofNat 2168119202966,
    Int.negSucc 1319635670356, Int.negSucc 1355779333889, Int.ofNat 3219827843491, Int.negSucc 5382511784459, Int.ofNat 7779445136934, Int.negSucc 8229242271462, Int.ofNat 9889736333884, Int.negSucc 7454470820028,
    Int.ofNat 6799849617742, Int.negSucc 1789802249257, Int.negSucc 1472460035214, Int.ofNat 5802452440996, Int.negSucc 9043920971528, Int.ofNat 7904765200322, Int.negSucc 7083019381019, Int.ofNat 360420569035,
    Int.ofNat 4137162373406, Int.negSucc 7618995088689, Int.ofNat 8851437973349, Int.negSucc 2387515572498, Int.negSucc 2114238736569, Int.ofNat 6897146289191, Int.negSucc 7812020609737, Int.ofNat 59656542000,
    Int.ofNat 4243933283342, Int.negSucc 5473522769997, Int.ofNat 3873794866793, Int.ofNat 4481482900758, Int.negSucc 6308243440157, Int.negSucc 1480757370416, Int.ofNat 3932232855704, Int.negSucc 92853269294,
    Int.negSucc 1202259875126, Int.ofNat 251623272148, Int.negSucc 37777404054, Int.negSucc 28061369144, Int.ofNat 211840336303, Int.negSucc 69666993879, Int.negSucc 93750902583, Int.ofNat 46476631579,
    Int.ofNat 23309288759, Int.negSucc 9009448834, Int.negSucc 7962379334, Int.negSucc 4898721595, Int.ofNat 832289067, Int.ofNat 2043070835, Int.ofNat 1097621195, Int.ofNat 516429178,
    Int.ofNat 128271186, Int.ofNat 35288654, Int.ofNat 4704838, Int.ofNat 828616, Int.ofNat 31846, Int.negSucc 1232, Int.negSucc 6116, Int.negSucc 4108,
    Int.negSucc 2193, Int.negSucc 1025, Int.negSucc 191, Int.negSucc 68, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2617006182362, Int.ofNat 5568361586732, Int.negSucc 5547099557570, Int.ofNat 6328464010393, Int.negSucc 6395775002311, Int.ofNat 7646786009853, Int.negSucc 7465145007263, Int.ofNat 9020141796133,
    Int.negSucc 8125724769602, Int.ofNat 9534659871671, Int.negSucc 7433918252253, Int.ofNat 7968009752048, Int.negSucc 4473761595013, Int.ofNat 3433554953181, Int.ofNat 744129938336, Int.negSucc 3311391626101,
    Int.ofNat 6138398711981, Int.negSucc 8723203587185, Int.ofNat 7630355565748, Int.negSucc 7754525415375, Int.ofNat 2443227903619, Int.ofNat 701655076925, Int.negSucc 5498466061932, Int.ofNat 8487613051255,
    Int.negSucc 6250521786714, Int.ofNat 4560040171737, Int.ofNat 2493797772090, Int.negSucc 6378761952885, Int.ofNat 6111424063896, Int.negSucc 4834226093576, Int.negSucc 2787226933775, Int.ofNat 6220901281501,
    Int.negSucc 3817781359771, Int.ofNat 1404422879873, Int.ofNat 4505708243159, Int.negSucc 5613115832651, Int.negSucc 1733494663996, Int.ofNat 4059990296770, Int.negSucc 95630857844, Int.negSucc 1224556351977,
    Int.ofNat 314124274456, Int.negSucc 169974946333, Int.negSucc 34223901438, Int.ofNat 321390471994, Int.negSucc 86542450853, Int.negSucc 136475068454, Int.ofNat 52150416033, Int.ofNat 33137824181,
    Int.negSucc 5602045580, Int.negSucc 9045725989, Int.negSucc 7642951871, Int.ofNat 141799643, Int.ofNat 2280273159, Int.ofNat 1387057770, Int.ofNat 701391411, Int.ofNat 182067594,
    Int.ofNat 52197060, Int.ofNat 7194628, Int.ofNat 1310505, Int.ofNat 54378, Int.ofNat 1603, Int.negSucc 6372, Int.negSucc 4729, Int.negSucc 3090,
    Int.negSucc 1539, Int.negSucc 328, Int.negSucc 123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3621486480305, Int.negSucc 5615855593435, Int.ofNat 6991277252411, Int.negSucc 5102868039453, Int.ofNat 6133728482393, Int.negSucc 3927821811675, Int.ofNat 4408272144776, Int.negSucc 1886618138824,
    Int.ofNat 1559643251473, Int.ofNat 1054345570773, Int.negSucc 2317662722944, Int.ofNat 4397822696137, Int.negSucc 6305604089890, Int.ofNat 6805572356685, Int.negSucc 8419828982416, Int.ofNat 6358202359163,
    Int.negSucc 6366975650419, Int.ofNat 2012084020158, Int.ofNat 134302057186, Int.negSucc 4118837275463, Int.ofNat 6836949809307, Int.negSucc 6466862974708, Int.ofNat 6645926725837, Int.negSucc 1357460058083,
    Int.negSucc 1686981637559, Int.ofNat 5373937631773, Int.negSucc 7227056347479, Int.ofNat 3060442008685, Int.negSucc 407807313173, Int.negSucc 4444644931919, Int.ofNat 6300917657294, Int.negSucc 1573971137488,
    Int.negSucc 1193830252442, Int.ofNat 4000291784337, Int.negSucc 4218542755301, Int.negSucc 1928426373337, Int.ofNat 3933147144405, Int.negSucc 55587018838, Int.negSucc 1277706664738, Int.ofNat 380381060973,
    Int.negSucc 255953460878, Int.negSucc 57797666148, Int.ofNat 419138401964, Int.negSucc 94519150470, Int.negSucc 178263186499, Int.ofNat 54361289486, Int.ofNat 42210127832, Int.negSucc 779865858,
    Int.negSucc 9394359113, Int.negSucc 10639915481, Int.negSucc 808990231, Int.ofNat 2421286468, Int.ofNat 1686997160, Int.ofNat 916742876, Int.ofNat 248232011, Int.ofNat 74085400,
    Int.ofNat 10544764, Int.ofNat 1985238, Int.ofNat 85454, Int.ofNat 5208, Int.negSucc 6020, Int.negSucc 5002, Int.negSucc 4124, Int.negSucc 2189,
    Int.negSucc 543, Int.negSucc 214, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1911019610446, Int.negSucc 3916516733042, Int.ofNat 4058410737314, Int.negSucc 4510637077007, Int.ofNat 4702164653288, Int.negSucc 5556377980093, Int.ofNat 5526611031918, Int.negSucc 6694636139028,
    Int.ofNat 6079460955922, Int.negSucc 7263842570190, Int.ofNat 5680875373033, Int.negSucc 6357039124911, Int.ofNat 3655884203795, Int.negSucc 3255644980125, Int.negSucc 50434983530, Int.ofNat 1656073721688,
    Int.negSucc 4074887027376, Int.ofNat 6019234372434, Int.negSucc 5609504274867, Int.ofNat 6176353068774, Int.negSucc 2489760364950, Int.ofNat 716921344135, Int.ofNat 3156977000082, Int.negSucc 5496349641310,
    Int.ofNat 4737610184755, Int.negSucc 4355419137567, Int.negSucc 553688812254, Int.ofNat 3233359509230, Int.negSucc 4275566317705, Int.ofNat 4407527607010, Int.ofNat 562056954364, Int.negSucc 3046130076148,
    Int.ofNat 3018757676412, Int.negSucc 2403312426154, Int.negSucc 2013649977992, Int.ofNat 3517281682115, Int.ofNat 47850889455, Int.negSucc 1360671718000, Int.ofNat 427742799147, Int.negSucc 261096629692,
    Int.negSucc 94873066694, Int.ofNat 483709211612, Int.negSucc 93243014473, Int.negSucc 212892441259, Int.ofNat 53883631078, Int.ofNat 49509284803, Int.ofNat 4668316350, Int.negSucc 8989094498,
    Int.negSucc 13631592316, Int.negSucc 1947887454, Int.ofNat 2451389554, Int.ofNat 1978631223, Int.ofNat 1154272893, Int.ofNat 325287039, Int.ofNat 100948456, Int.ofNat 14817175,
    Int.ofNat 2882300, Int.ofNat 126554, Int.ofNat 9365, Int.negSucc 5068, Int.negSucc 4801, Int.negSucc 5200, Int.negSucc 2947, Int.negSucc 862,
    Int.negSucc 357, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2599485361034, Int.ofNat 3995817988002, Int.negSucc 5046936568119, Int.ofNat 3671918812703, Int.negSucc 4520116265945, Int.ofNat 2922334317151, Int.negSucc 3433958052409, Int.ofNat 1602295359000,
    Int.negSucc 1593147813162, Int.negSucc 333778201399, Int.ofNat 990650853799, Int.negSucc 2601347507150, Int.ofNat 3785720697718, Int.negSucc 4374430217418, Int.ofNat 5544765001490, Int.negSucc 4408870134081,
    Int.ofNat 4704878201336, Int.negSucc 1899221836996, Int.ofNat 788987304265, Int.ofNat 2087658708134, Int.negSucc 3883145786198, Int.ofNat 4196792414960, Int.negSucc 4763461771246, Int.ofNat 1676739276331,
    Int.negSucc 67977656195, Int.negSucc 2809246973096, Int.ofNat 4406087576920, Int.negSucc 2605957765277, Int.ofNat 1513025506499, Int.ofNat 1943742851377, Int.negSucc 3598844924882, Int.ofNat 1755134705128,
    Int.negSucc 587321954905, Int.negSucc 1927360453248, Int.ofNat 2814141008422, Int.ofNat 206483304874, Int.negSucc 1426759351652, Int.ofNat 434348605387, Int.negSucc 178728594006, Int.negSucc 136940937024,
    Int.ofNat 500200076843, Int.negSucc 84156874605, Int.negSucc 235082584332, Int.ofNat 52111021063, Int.ofNat 54399992635, Int.ofNat 9713781579, Int.negSucc 7999021496, Int.negSucc 16339473972,
    Int.negSucc 3156320644, Int.ofNat 2377476070, Int.ofNat 2242927140, Int.ofNat 1401430140, Int.ofNat 409924963, Int.ofNat 132110256, Int.ofNat 19966661, Int.ofNat 4011677,
    Int.ofNat 178781, Int.ofNat 13942, Int.negSucc 3708, Int.negSucc 4104, Int.negSucc 6173, Int.negSucc 3748, Int.negSucc 1313, Int.negSucc 571,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1069230859596, Int.ofNat 2075733291783, Int.negSucc 2290604830757, Int.ofNat 2458861208934, Int.negSucc 2710601606762, Int.ofNat 3147876638096, Int.negSucc 3270109511029, Int.ofNat 3941475660933,
    Int.negSucc 3707015523453, Int.ofNat 4454804121953, Int.negSucc 3614695851273, Int.ofNat 4134701791494, Int.negSucc 2561699099199, Int.ofNat 2488466244189, Int.negSucc 435703762371, Int.negSucc 392112139500,
    Int.ofNat 2076289986908, Int.negSucc 3264606260356, Int.ofNat 3378955592096, Int.negSucc 3954331194441, Int.ofNat 2013624151843, Int.negSucc 1220568051998, Int.negSucc 1259079968961, Int.ofNat 2724017417075,
    Int.negSucc 2877857664526, Int.ofNat 3089768623599, Int.negSucc 475274507671, Int.negSucc 976604778667, Int.ofNat 2263600209510, Int.negSucc 2878489504125, Int.ofNat 508013143687, Int.ofNat 795579981200,
    Int.negSucc 1637591505566, Int.ofNat 1906083627733, Int.ofNat 380860613097, Int.negSucc 1409607461601, Int.ofNat 389150719319, Int.negSucc 33497171982, Int.negSucc 174149280460, Int.ofNat 464763455686,
    Int.negSucc 69417643604, Int.negSucc 241597427071, Int.ofNat 50401475540, Int.ofNat 56668257188, Int.ofNat 13333707810, Int.negSucc 6735559909, Int.negSucc 18506741407, Int.negSucc 4286997072,
    Int.ofNat 2228681224, Int.ofNat 2463388340, Int.ofNat 1642278169, Int.ofNat 497043606, Int.ofNat 166117046, Int.ofNat 25808305, Int.ofNat 5353343, Int.ofNat 242334,
    Int.ofNat 19013, Int.negSucc 2308, Int.negSucc 3043, Int.negSucc 6872, Int.negSucc 4483, Int.negSucc 1923, Int.negSucc 877, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1566720391045, Int.negSucc 2457219676208, Int.ofNat 3061345712728, Int.negSucc 2293262566990, Int.ofNat 2803720902068, Int.negSucc 1904422569445, Int.ofNat 2249962433201, Int.negSucc 1198752007300,
    Int.ofNat 1272101342192, Int.negSucc 127792384407, Int.negSucc 160495165867, Int.ofNat 1187061948800, Int.negSucc 1805982411360, Int.ofNat 2326040991692, Int.negSucc 3015856731465, Int.ofNat 2600666341295,
    Int.negSucc 2892006020038, Int.ofNat 1465735568752, Int.negSucc 987414249388, Int.negSucc 707687320725, Int.ofNat 1709327866911, Int.negSucc 2243761836361, Int.ofNat 2780551998934, Int.negSucc 1403978925847,
    Int.ofNat 726150689061, Int.ofNat 1036512668510, Int.negSucc 2084730111691, Int.ofNat 1679900227139, Int.negSucc 1447320253876, Int.negSucc 424207661131, Int.ofNat 1469887619763, Int.negSucc 1176900549600,
    Int.ofNat 958147554129, Int.ofNat 516333178792, Int.negSucc 1263339186092, Int.ofNat 296814167578, Int.ofNat 128811776099, Int.negSucc 198249445624, Int.ofNat 385627309108, Int.negSucc 50990580895,
    Int.negSucc 231809232793, Int.ofNat 49464780570, Int.ofNat 56419122081, Int.ofNat 14768672995, Int.negSucc 5555850336, Int.negSucc 19932482188, Int.negSucc 5190094609, Int.ofNat 2050581946,
    Int.ofNat 2628084447, Int.ofNat 1859150888, Int.ofNat 580145310, Int.ofNat 200762553, Int.ofNat 32005554, Int.ofNat 6849908, Int.ofNat 315849, Int.ofNat 24857,
    Int.negSucc 1306, Int.negSucc 1897, Int.negSucc 7130, Int.negSucc 5020, Int.negSucc 2705, Int.negSucc 1295, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 487874562339, Int.negSucc 881279670196, Int.ofNat 1062291592783, Int.negSucc 1094410573116, Int.ofNat 1305209347120, Int.negSucc 1486405816320, Int.ofNat 1643814115150, Int.negSucc 1963053331879,
    Int.ofNat 1948821609824, Int.negSucc 2334419450068, Int.ofNat 2009389679628, Int.negSucc 2310850570516, Int.ofNat 1581622380519, Int.negSucc 1601901986048, Int.ofNat 552046659964, Int.negSucc 172236946658,
    Int.negSucc 808651600905, Int.ofNat 1441690905734, Int.negSucc 1728494489500, Int.ofNat 2139860311619, Int.negSucc 1353998993656, Int.ofNat 1074890621036, Int.ofNat 227745001523, Int.negSucc 1011070604770,
    Int.ofNat 1427073557683, Int.negSucc 1762904850091, Int.ofNat 691994838121, Int.negSucc 64688802629, Int.negSucc 867411916815, Int.ofNat 1433532620157, Int.negSucc 643440674101, Int.ofNat 163539316340,
    Int.ofNat 567968159059, Int.negSucc 991818480204, Int.ofNat 175924008902, Int.ofNat 259905581167, Int.negSucc 204261439167, Int.ofNat 280305837446, Int.negSucc 30397926142, Int.negSucc 207679483329,
    Int.ofNat 49072658817, Int.ofNat 53918271396, Int.ofNat 13715586302, Int.negSucc 4749331099, Int.negSucc 20492433969, Int.negSucc 5741855384, Int.ofNat 1894025146, Int.ofNat 2730440763,
    Int.ofNat 2034751869, Int.ofNat 652083985, Int.ofNat 233275583, Int.ofNat 38088541, Int.ofNat 8405615, Int.ofNat 395844, Int.ofNat 31801, Int.negSucc 1072,
    Int.negSucc 1033, Int.negSucc 6828, Int.negSucc 5219, Int.negSucc 3659, Int.negSucc 1838, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 835841880547, Int.ofNat 1366211437181, Int.negSucc 1643896732930, Int.ofNat 1297028180881, Int.negSucc 1539216563644, Int.ofNat 1125731658758, Int.negSucc 1299123624650, Int.ofNat 799372905220,
    Int.negSucc 850132185714, Int.ofNat 278821165687, Int.negSucc 156132539313, Int.negSucc 400112304696, Int.ofNat 695679950793, Int.negSucc 1056331460334, Int.ofNat 1415620807338, Int.negSucc 1354521642155,
    Int.ofNat 1552914374706, Int.negSucc 969977810251, Int.ofNat 794139271471, Int.ofNat 46303604663, Int.negSucc 544987274235, Int.ofNat 992679172894, Int.negSucc 1369789922445, Int.ofNat 926106053066,
    Int.negSucc 717609453001, Int.negSucc 156235298277, Int.ofNat 726538988600, Int.negSucc 839500561638, Int.ofNat 935385898092, Int.negSucc 163766453860, Int.negSucc 337418562029, Int.ofNat 520311558344,
    Int.negSucc 649764743370, Int.ofNat 52282867142, Int.ofNat 327120485476, Int.negSucc 190927582365, Int.ofNat 170150039532, Int.negSucc 9076496334, Int.negSucc 173241600902, Int.ofNat 48217526409,
    Int.ofNat 49476068389, Int.ofNat 10400853847, Int.negSucc 4449241787, Int.negSucc 20146523688, Int.negSucc 5868620159, Int.ofNat 1801644415, Int.ofNat 2768747973, Int.ofNat 2154340344,
    Int.ofNat 706052147, Int.ofNat 260661842, Int.ofNat 43505794, Int.ofNat 9893730, Int.ofNat 476555, Int.ofNat 39931, Int.negSucc 1745, Int.negSucc 793,
    Int.negSucc 5952, Int.negSucc 4971, Int.negSucc 4757, Int.negSucc 2506, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 180309269052, Int.ofNat 294818640401, Int.negSucc 405995269211, Int.ofNat 402215753565, Int.negSucc 535712056031, Int.ofNat 604295999269, Int.negSucc 725157465629, Int.ofNat 862954393038,
    Int.negSucc 918210249850, Int.ofNat 1095457081616, Int.negSucc 1016720728620, Int.ofNat 1166267381458, Int.negSucc 895147650570, Int.ofNat 922433805757, Int.negSucc 468084569552, Int.ofNat 303316295562,
    Int.ofNat 189422624383, Int.negSucc 502413301047, Int.ofNat 754964741814, Int.negSucc 1008684023309, Int.ofNat 787295119665, Int.negSucc 729451817975, Int.ofNat 161782549187, Int.ofNat 205428308026,
    Int.negSucc 550690246529, Int.ofNat 822740851595, Int.negSucc 519540111161, Int.ofNat 327025592603, Int.ofNat 160856578985, Int.negSucc 513744508800, Int.ofNat 392461390935, Int.negSucc 316812937274,
    Int.negSucc 49422826150, Int.ofNat 323105227513, Int.negSucc 160522310854, Int.ofNat 74258337383, Int.ofNat 11132546771, Int.negSucc 133728852380, Int.ofNat 45632990523, Int.ofNat 43426459126,
    Int.ofNat 5515770517, Int.negSucc 4601177155, Int.negSucc 18937151590, Int.negSucc 5560559458, Int.ofNat 1796181045, Int.ofNat 2744833037, Int.ofNat 2207633586, Int.ofNat 736623665,
    Int.ofNat 280147658, Int.ofNat 47703387, Int.ofNat 11172353, Int.ofNat 550429, Int.ofNat 48831, Int.negSucc 3156, Int.negSucc 1358, Int.negSucc 4610,
    Int.negSucc 4240, Int.negSucc 5946, Int.negSucc 3286, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 417120959906, Int.negSucc 719963996278, Int.ofNat 826190649847, Int.negSucc 696518656425, Int.ofNat 791885983175, Int.negSucc 632939143923, Int.ofNat 702707848035, Int.negSucc 500614469004,
    Int.ofNat 519818401924, Int.negSucc 272611817173, Int.ofNat 215479008503, Int.ofNat 49468309972, Int.negSucc 188701760284, Int.ofNat 400052939840, Int.negSucc 579883033093, Int.ofNat 632842120902,
    Int.negSucc 754495002888, Int.ofNat 573795512822, Int.negSucc 527005609288, Int.ofNat 173687926324, Int.ofNat 51940545082, Int.negSucc 331093023031, Int.ofNat 560270195785, Int.negSucc 498665935520,
    Int.ofNat 484765604905, Int.negSucc 141617488252, Int.negSucc 114321783674, Int.ofNat 293522393296, Int.negSucc 442307384273, Int.ofNat 227718603243, Int.negSucc 61480080442, Int.negSucc 112619742299,
    Int.ofNat 263966595968, Int.negSucc 118359801539, Int.ofNat 4829640102, Int.ofNat 27893338185, Int.negSucc 94520339005, Int.ofNat 40425455038, Int.ofNat 36181078263, Int.ofNat 36407249,
    Int.negSucc 4997855760, Int.negSucc 16982160693, Int.negSucc 4872112936, Int.ofNat 1874332241, Int.ofNat 2662602183, Int.ofNat 2190121932, Int.ofNat 740634759, Int.ofNat 289637123,
    Int.ofNat 50216626, Int.ofNat 12106136, Int.ofNat 609305, Int.ofNat 57487, Int.negSucc 4847, Int.negSucc 2656, Int.negSucc 3035, Int.negSucc 3083,
    Int.negSucc 7150, Int.negSucc 4143, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 40124504669, Int.negSucc 47419784338, Int.ofNat 103040550699, Int.negSucc 98863878147, Int.ofNat 169542311349, Int.negSucc 198151981785, Int.ofNat 271546414298, Int.negSucc 332210904629,
    Int.ofNat 387682696748, Int.negSucc 468805760953, Int.ofNat 476298683152, Int.negSucc 549666723168, Int.ofNat 477196671099, Int.negSucc 500016936657, Int.ofNat 335533037464, Int.negSucc 270284189027,
    Int.ofNat 53577687271, Int.ofNat 93159621595, Int.negSucc 256520747073, Int.ofNat 403104413614, Int.negSucc 392834516106, Int.ofNat 415832642819, Int.negSucc 221636393103, Int.ofNat 78656984894,
    Int.ofNat 118492609291, Int.negSucc 286054500839, Int.ofNat 266687109563, Int.negSucc 255088390926, Int.ofNat 74505701146, Int.ofNat 84492058978, Int.negSucc 132621086232, Int.ofNat 178590966559,
    Int.negSucc 71879335116, Int.negSucc 34677882387, Int.ofNat 38887377194, Int.negSucc 60114880425, Int.ofNat 32528427242, Int.ofNat 28287790779, Int.negSucc 5018248538, Int.negSucc 5363286672,
    Int.negSucc 14463677682, Int.negSucc 3909524549, Int.ofNat 2008087589, Int.ofNat 2527103088, Int.ofNat 2103607962, Int.ofNat 717709473, Int.ofNat 288079570, Int.ofNat 50753755,
    Int.ofNat 12589432, Int.ofNat 646028, Int.ofNat 64477, Int.negSucc 6226, Int.negSucc 4347, Int.negSucc 1542, Int.negSucc 1661, Int.negSucc 8270,
    Int.negSucc 5025, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202136842854, Int.ofNat 368701536617, Int.negSucc 403982651768, Int.ofNat 364751510276, Int.negSucc 398483259988, Int.ofNat 348710202744, Int.negSucc 374321394073, Int.ofNat 305659874225,
    Int.negSucc 311702791628, Int.ofNat 218603385001, Int.negSucc 192190533254, Int.ofNat 79192055072, Int.negSucc 14401705874, Int.negSucc 95639132930, Int.ofNat 185442714365, Int.negSucc 250088245841,
    Int.ofNat 324637606028, Int.negSucc 300031008484, Int.ofNat 305721314602, Int.negSucc 187987435947, Int.ofNat 102258158886, Int.ofNat 36568799960, Int.negSucc 157672735232, Int.ofNat 201718863128,
    Int.negSucc 244693677024, Int.ofNat 155318289729, Int.negSucc 72326929901, Int.negSucc 31927572801, Int.ofNat 130203054383, Int.negSucc 116419916443, Int.ofNat 95445149275, Int.negSucc 29091616468,
    Int.negSucc 48396155172, Int.ofNat 42673882101, Int.negSucc 33367356079, Int.ofNat 22789767805, Int.ofNat 20422898977, Int.negSucc 8821510253, Int.negSucc 5451866714, Int.negSucc 11611205749,
    Int.negSucc 2808902093, Int.ofNat 2153032265, Int.ofNat 2344396198, Int.ofNat 1955911412, Int.ofNat 670312510, Int.ofNat 275658990, Int.ofNat 49251135, Int.ofNat 12565524,
    Int.ofNat 656019, Int.ofNat 68402, Int.negSucc 6785, Int.negSucc 5924, Int.negSucc 458, Int.negSucc 214, Int.negSucc 9201, Int.negSucc 5862,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18242264263, Int.negSucc 50331176358, Int.ofNat 25526989272, Int.negSucc 26616598325, Int.negSucc 7240007381, Int.ofNat 20655898410, Int.negSucc 60305310187, Int.ofNat 88562666061,
    Int.negSucc 127393948250, Int.ofNat 166708401283, Int.negSucc 193134947150, Int.ofNat 232577422868, Int.negSucc 231105002819, Int.ofNat 252139000047, Int.negSucc 210151031920, Int.ofNat 193169052652,
    Int.negSucc 114009861200, Int.ofNat 54019026108, Int.ofNat 31284765244, Int.negSucc 107846799398, Int.ofNat 148149798489, Int.negSucc 187554557541, Int.ofNat 151317775909, Int.negSucc 115857551887,
    Int.ofNat 37057370414, Int.ofNat 40348875937, Int.negSucc 79418742697, Int.ofNat 110879094380, Int.negSucc 78873881673, Int.ofNat 33014914450, Int.ofNat 3422472551, Int.negSucc 44846930882,
    Int.ofNat 39378385650, Int.negSucc 15182007444, Int.ofNat 12680119770, Int.ofNat 13292750100, Int.negSucc 10904765081, Int.negSucc 5125569502, Int.negSucc 8677025010, Int.negSucc 1710210564,
    Int.ofNat 2260836665, Int.ofNat 2122060110, Int.ofNat 1759803604, Int.ofNat 603320966, Int.ofNat 253758523, Int.ofNat 45885679, Int.ofNat 12037280, Int.ofNat 638283,
    Int.ofNat 68387, Int.negSucc 6301, Int.negSucc 6877, Int.negSucc 38, Int.ofNat 987, Int.negSucc 9850, Int.negSucc 6580, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90550181373, Int.negSucc 173251944223, Int.ofNat 183452017318, Int.negSucc 176544444178, Int.ofNat 188527701736, Int.negSucc 179409853297, Int.ofNat 190335227301, Int.negSucc 174517642720,
    Int.ofNat 179213980068, Int.negSucc 152044393006, Int.ofNat 144000723468, Int.negSucc 103289284140, Int.ofNat 77711919047, Int.negSucc 27703939833, Int.negSucc 13232126026, Int.ofNat 58762146246,
    Int.negSucc 101143843038, Int.ofNat 121582761135, Int.negSucc 141921176551, Int.ofNat 122641946593, Int.negSucc 103045972796, Int.ofNat 53521901784, Int.negSucc 4092798773, Int.negSucc 38735551665,
    Int.ofNat 75879074185, Int.negSucc 77752203320, Int.ofNat 66441989246, Int.negSucc 36812570779, Int.negSucc 3085422483, Int.ofNat 22254973612, Int.negSucc 33238266615, Int.ofNat 30777537570,
    Int.negSucc 4727156354, Int.ofNat 3777122207, Int.ofNat 7480346889, Int.negSucc 11214916570, Int.negSucc 4384898881, Int.negSucc 5904744824, Int.negSucc 733144926, Int.ofNat 2291955252,
    Int.ofNat 1869814288, Int.ofNat 1531341066, Int.ofNat 523215963, Int.ofNat 224709437, Int.ofNat 41041132, Int.ofNat 11066577, Int.ofNat 595523, Int.ofNat 64419,
    Int.negSucc 4929, Int.negSucc 6883, Int.negSucc 395, Int.ofNat 1708, Int.negSucc 10146, Int.negSucc 7107, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35529777955, Int.ofNat 76988918623, Int.negSucc 66505516843, Int.ofNat 67463607355, Int.negSucc 52413202640, Int.ofNat 47534252829, Int.negSucc 27990837404, Int.ofNat 16504737128,
    Int.ofNat 6408031426, Int.negSucc 24021408411, Int.ofNat 46958567995, Int.negSucc 67445834073, Int.ofNat 84194304405, Int.negSucc 100592021493, Int.ofNat 103288740887, Int.negSucc 106380800724,
    Int.ofNat 89791629965, Int.negSucc 73535016856, Int.ofNat 41352378289, Int.negSucc 10692117506, Int.negSucc 21542193784, Int.ofNat 47911195050, Int.negSucc 60636447021, Int.ofNat 61978494414,
    Int.negSucc 49130002569, Int.ofNat 25497050613, Int.negSucc 3386062007, Int.negSucc 17151730597, Int.ofNat 27849148470, Int.negSucc 20674683803, Int.ofNat 19703985258, Int.negSucc 57456684,
    Int.negSucc 2741874117, Int.ofNat 3307938529, Int.negSucc 10059433104, Int.negSucc 3349769463, Int.negSucc 3496098605, Int.ofNat 40110180, Int.ofNat 2224805620, Int.ofNat 1599682312,
    Int.ofNat 1287853421, Int.ofNat 437074896, Int.ofNat 191387108, Int.ofNat 35236892, Int.ofNat 9762677, Int.ofNat 533368, Int.ofNat 57358, Int.negSucc 3149,
    Int.negSucc 5922, Int.negSucc 1468, Int.ofNat 1805, Int.negSucc 10055, Int.negSucc 7385, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28355420444, Int.ofNat 58374759736, Int.negSucc 59248724049, Int.ofNat 62934308028, Int.negSucc 66180664459, Int.ofNat 70664119438, Int.negSucc 75304879359, Int.ofNat 78551384271,
    Int.negSucc 82615903107, Int.ofNat 81853817590, Int.negSucc 82466703353, Int.ofNat 74829773589, Int.negSucc 69044114670, Int.ofNat 53088841695, Int.negSucc 39779112778, Int.ofNat 17583150993,
    Int.ofNat 170746386, Int.negSucc 21813020280, Int.ofNat 35990818098, Int.negSucc 47652321199, Int.ofNat 49144685727, Int.negSucc 45007504163, Int.ofNat 32074796602, Int.negSucc 16204849968,
    Int.ofNat 218567827, Int.ofNat 15202606117, Int.negSucc 17798529025, Int.ofNat 23777349339, Int.negSucc 10999141928, Int.ofNat 9070921631, Int.ofNat 1108261852, Int.negSucc 6401453850,
    Int.ofNat 778890231, Int.negSucc 7969049950, Int.negSucc 2205407956, Int.negSucc 1583984440, Int.ofNat 572329320, Int.ofNat 2059186890, Int.ofNat 1325348832, Int.ofNat 1045895557,
    Int.ofNat 351574977, Int.ofNat 156749918, Int.ofNat 29037324, Int.ofNat 8262434, Int.ofNat 459028, Int.ofNat 48614, Int.negSucc 1583, Int.negSucc 4286,
    Int.negSucc 3038, Int.ofNat 1269, Int.negSucc 9588, Int.negSucc 7385, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28777466638, Int.negSucc 59427483699, Int.ofNat 56407591072, Int.negSucc 57220730774, Int.ofNat 52548347385, Int.negSucc 51973115417, Int.ofNat 44883769290, Int.negSucc 42343285866,
    Int.ofNat 32175161682, Int.negSucc 27238046596, Int.ofNat 14031586339, Int.negSucc 7033769460, Int.negSucc 7755151933, Int.ofNat 15086455649, Int.negSucc 28202489411, Int.ofNat 32727510389,
    Int.negSucc 39789101430, Int.ofNat 38324413794, Int.negSucc 36022637623, Int.ofNat 28164554297, Int.negSucc 17153399292, Int.ofNat 7603413955, Int.ofNat 6503939151, Int.negSucc 9830802355,
    Int.ofNat 19674211904, Int.negSucc 13057049281, Int.ofNat 15006313660, Int.negSucc 5143034507, Int.ofNat 983663994, Int.ofNat 729936464, Int.negSucc 7443532974, Int.negSucc 379268350,
    Int.negSucc 5529640498, Int.negSucc 1138241146, Int.negSucc 219253847, Int.ofNat 868666188, Int.ofNat 1813759683, Int.ofNat 1060750604, Int.ofNat 819481512, Int.ofNat 272194560,
    Int.ofNat 123421666, Int.ofNat 22963235, Int.ofNat 6707119, Int.ofNat 379851, Int.ofNat 39643, Int.negSucc 763, Int.negSucc 2470, Int.negSucc 4781,
    Int.ofNat 221, Int.negSucc 8797, Int.negSucc 7107, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3471012682, Int.negSucc 10809452414, Int.ofNat 9064396787, Int.negSucc 15101108337, Int.ofNat 15212142359, Int.negSucc 23173751954, Int.ofNat 24588666407, Int.negSucc 33744328414,
    Int.ofNat 35479527600, Int.negSucc 44394376911, Int.ofNat 44961817546, Int.negSucc 51466696743, Int.ofNat 49118845138, Int.negSucc 50751748176, Int.ofNat 44277853339, Int.negSucc 39365711136,
    Int.ofNat 29354985825, Int.negSucc 18429639369, Int.ofNat 8199631070, Int.ofNat 5273558851, Int.negSucc 10553513644, Int.ofNat 21370779725, Int.negSucc 18211913046, Int.ofNat 22498392298,
    Int.negSucc 13267664488, Int.ofNat 11002927915, Int.negSucc 3680330877, Int.negSucc 2059397538, Int.ofNat 1124699623, Int.negSucc 7064796541, Int.ofNat 458150624, Int.negSucc 4210919726,
    Int.negSucc 47167609, Int.negSucc 40821905, Int.ofNat 876115780, Int.ofNat 1282301455, Int.ofNat 773560334, Int.ofNat 579702432, Int.ofNat 197514352, Int.ofNat 90795463,
    Int.ofNat 17297531, Int.ofNat 5192280, Int.ofNat 307922, Int.ofNat 29884, Int.negSucc 2127, Int.ofNat 4026, Int.negSucc 9259, Int.ofNat 3911,
    Int.negSucc 7766, Int.negSucc 6580, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_4_r3_e0_M : List (List Int) := c2_LL_4_r3_e0_p0 ++ c2_LL_4_r3_e0_p1 ++ c2_LL_4_r3_e0_p2 ++ c2_LL_4_r3_e0_p3 ++ c2_LL_4_r3_e0_p4 ++ c2_LL_4_r3_e0_p5 ++ c2_LL_4_r3_e0_p6
private def c2_LL_4_r3_e0 : List (List Int) × Nat := (c2_LL_4_r3_e0_M, 36294167579037565)
private def c2_LL_4_r3 : List (List (List Int) × Nat) := [c2_LL_4_r3_e0]

private def c2_LL_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x12bf635c050d73a28c 0x5acedb1fd5aadac3353c true 0x5ff9e4d2a304851d5fdd927721ae792946a7b15f1d7c70c30b0fadf0b472e1fb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c43bcab9a9a25903fee7b20a084437f1e476583d4276fbb167216934cf93343c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001606938d0fd8521195cb12d3d5d7fbf78d1943e82730faf8cc5301c269af73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061e7f0f017d035f34cb99393e6f48e8507f14f1a658db8ab6683eda872ecf1da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c467b3f2483d194b0c1e573f415c83d862873cdaff37e92d0e17491240ed880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081de8a88f3bfc8457cb05d885a5faebed05071383975c0618db419c79bb207344800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3f9ae86c9e1bd97d6b1253d578028acf9aa77e0877a5c591f052d4087fd88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000867cb420d4f88382db7f62073b088bdb016eb82ef658c41ae064a7b5813cc363d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1e2f7ec70b4e61b30a7d952e1d59a84a1eb532e1627cd7337bb31b4656f3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052d1e772aac25d900c814c73e910c8822bc493ee71b82ff45be38dfcfaefa5b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6707babc7c536e31518ab4b68f40508eb02135d8d7c0cfbbaf8d26dd93bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002122ee70739e66d261e393e94793dd96f0fc671667932794ee5dc29b2129d81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011013924f341b0445f90399444ada99ea85318e1b52a0b82dc54405fec8cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009220296c9a64616b331101cea67d8f8d08bcf84811e95b24de6d7d6991a22e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006970752c16a478a291c29095d701f8f65666ee7790502007605a30c95b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce7123e6d3f70e23c546584b9395d26ec75f3c99b109c4a2d71687d1fa0c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0789814d0e05131928f581b2e8b83cd6deb751483e7e14eb0c0460d8080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000439dd8cf15e9b3ec8ed6ff7859e727fb1869fc0ad265b6cb0650a0079042800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055269660b9c6e22f5d395a904197b349c8c7ce67ee55d74a2fa4f5a00c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077852c336c6890b9e706811c3aa8a4b906ff07f7cd704351354f7087e2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be323e25803a6a8a446159e09a77131ec8f8c9fe5bb842cb64dd8f5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2384da77c909d731104b68c2a8e3491264013f85ee68d7be7abfc29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f055db3dd5ec52c4aca059fdf32064a193942d17e5d36a1d585e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab0ca46ca255107445b77edf42487b8d2b9f6a9debaabd068288741f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019800cfcc1ab6dae2973d80f541cfd1c8eb0adf3fd8863c4d29988400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d4144c6139437706f3c191fec68afa18972c5f6fa879e63d22ecd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019220d6c46d762df4cf622068b8737e4ed3bc10d1517969ababf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bd08b3fc677ef917bc4adba1a6f917eae0bf73de15e967ffcb41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013388da5ee7cdab3de11da69e557cef12f7b7d78f0c237d72dc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f12fde90f397220f453ed63716507cd909dcee6210f91022ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b721600f2f924f96ab2d7bfd3a2f21f46c6e52feb8af0edac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130708703cf42335b7325add6ca5d27cf47657d632214e9a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054f03d47fe3bee3a5f6101b859e03f16b2fa12a44462f0cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060b2317ab0d06e3a6354a374383064ef7d731bcc12777fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e99792734cf8a8a166eb7f06f4849f052bd15c5db3870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017fc7055cfed9fe564f505d0dabb7f67a98a669489a1da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000882df0c8679b4b99725691925f8e2c0823ba69b3c5d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049a99a98248b81ec54e73be70ee722a3d580f0f90f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf9d0a7c03523b6947f18e49a49994866ed7fe958000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acd89e0992a62b33b3bf440ff578ffc83a1274bcb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a8c8f112c3f384527384035b986f294a20bf2f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001310d66a37bea5c23d08078ffae2f60f03fb35d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f149c3c14086b549e430bc2724aedd4e2ed2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e8cb09636d48cf294862b495fe4b03c1de8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb8ef343681ef943e7e081e5dabb44c7b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017feda48a94d72d267f29cd8f756daf47e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da55230389a68efcd5611d575a34ad6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b91e38ca3cc1692e5a89b82b507f8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b836aa723c7c7b12cb5bf521de2d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adc6195e105ff3f15516057722c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075224f7d212a7b5be4d55d2116c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f628593c0eb78c997bebe256c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000277c5aa7fb708a7b4b6f125e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6f9262685230db916a7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b566b7ee344f86d3629 0x30be8bd44ed0000af18e05c02aa0addbbc532bd2b59c22f40e373889eba4d9cf34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209b1d86183fb436601769128bbb559990a951a6be4d8b035e479a418980bf24f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1846394ed6c621b13e53a17660c7121b4acead6a8df06f476adcd1a7582ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064afbcccdb768c94316bf864a1c373bde7801c9565ea74ded888d6420a99a33aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749cc3e5fb23ab6fdab5485f07fa2885a42605e38dba21f533c30e2f70d4168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e0f64743fd6effe5fb751b23fa0d92b638f0c75b24c303567b01d691afd0e66800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160c2b39a069872b5e7000aca4523435d667dfd0866c51f52ee85358a45b04f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fe5e08ab16e26bc080768bf53e1611e6a6cd1459da15df659fc6ff85b22c74a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6399d99c9c4760055d5b41bc1a6a2edeb7bc859baad31039f51b2e84c535c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370ece64dba043d1fc402fdee9a795fb045d3405e6aaff389606f81aa881fe4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174fb820d05fb79431fedb2e29e70145642d1237db1a53b47c59edcf155ed20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122c6df940183c40b198d4ceb0498b3578cdd50ae9ce603e9d36ae50bb65ce9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b21938eb8c079a3b40f7ec9bdbfaaf62f6f14408a3ba49895423e49ffd1c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000439989533317acfc0caaa7c6bc949dc7fff28cab35d07799a70e8fea3f84400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038d30c12b4f560ee3ee4c799a43ae7a68a58a97b54e4c92313a5504257190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b75b6434f83a60c064c965cb22f739194db39bb1ce6e4fd6609425890b13c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb663cd8ef090faa944fec9b71f067e00cf94d2ef272c71c6c6bc8c2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173fe4e1f6c3e1e7f50263c9b956a322ef0fa5887437f15b20a0470b9198000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021036b06af5c55eefc41fb37cd8ad0eba96c17d35979e7233596e5d62c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f32287811698773ff6f0b4473e717647ce9dc61d04c237bc2bea461f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc208be79bac6d39029669fb0f09f6c621a043ae4918778fbd59f58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002af4459c39c11a5e9d00e1855246b4dadc0208db3cf8b4c2f3da5847800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d3bc2197b398ed5d1e6cd0ad80ec07781bcb3d55ed8df09e945a30800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280cd9c601af8ae710b6e8fd91ea51e999c4b77dcb5c05dc0bb2a0a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000688ff50687ab2018e2e1da670e2c107e4885f5258a8017c1ae312400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5469e452df9b427fcba464ff3ece2c40c3bc06bfd93061aa1de800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ab8e3fa47060cf692aac976c1a3c2d4c2840d717d533fe8622200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ee0dfbf0a137cffa581799dd35647d8e9d1c6fd6261a6481efc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d354daa176eefa19517935d835943cad54f5b356f0464a9be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b579596d7b5ad393a06bea0113dcb655b2fd140fdbbf441e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202c1881a01f3c145f58d5971b189fb919b9468949201517200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3849e41680d9021a9e4879c9a09d588aef22b3060d06764000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d287d85b859c9e7b0f7064cb0523436fb71055b475fee38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c8c69d54dbf6043f289c7aaab5bacf89d676b08ee47c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042b50ad7af413adc72f4960a8de98476ceab46dc2db82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b6f36d1fbed5be78dd186f561758c550b1171bc913f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010401862ef60b742a69d0659203def687b3e5a6daf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074ce2fa38e09c6394eb930c8b72b160571c829e4ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302c6d2196590dd330998e42168272ad4d48c2c410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee32e9c33ed279e217ddb77833d048dadff6af78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b3506037d1282dac8123556e44378a4b6d3ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a52b0dbf83a16f4763b9f3c7cb53c8953bfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b11f6d396c0bdf5147e392ce6fc7981e6c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195f9793ca9282b7e5ec03e7223587e4d4c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9da2464980cecfa3c5f4397abe392688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001535b359af3ae663b8251717a37d2a3b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce4574b1c4b0303e746e0990eb19dbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2bece6983c03ca2321d4847efe6980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a0f3d5178921f0e9c4856a966f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cb4b9b1846d72bcfecf25102900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ca3f09b29584743cdefceb04c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002945f5de31d91f37b7b8f18a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db4bb4bb6daac8544b1e0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000866b8aaba7bcc6f843a6 0x6c7e87591e3053b93b19a2406637b1df49a9fe17f247c5047159a12394b07046cae103aa6629e1cced1a0a4ad42fbde5a5ef27669 0x32ce9249599388cbeee8b90b94cae8ce50fd348a8992c6b0b2fd18783cda22ac536551859b3106c89636282761a837986a2550f08,
  BSMonomPM.mk 56 0x182bd1d8642ea928e2 0x4a9287824ebd2c94f58b true 0x42e569893b6417785cea7c3fc27807e10e621afc513d181aa3bb26a1b98eea7b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c63d4ea6007dbdb43d565c9fc27d05d488dbf0f08d99f23030d9986a8a4d42ecc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d1eb19d2dd70f270c4a36164834a24c01db973a1c611439c826069ec6072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f439cf6a71dd7cf3eedcc2f4387fbd09b49a56fba4e3213feabe709ced42b8793000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a72de067983a232b580c86eccb67dd1695a716b0956c9e765eb30ce3d69c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061ce31d9be3f8645e051e758e0f3639013267dac11c40176df934802b2200cf18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ddac512643418a7c73c4ccba282378518cf51bb4f309f0646d92657ab386de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067e17b690e2864c958cc0af09780d31c43af52160be13cf2cb34fc4c09d23e91d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bba17984e8ba93c099500ac2116a7eca62981648adb0fb347083f79d9c65bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004199b42e4290a5f467b2506bd0145f2d72a598241141b0a20a821575e118d0310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c66ba07fc671280f251e95eb2b0a7fdf8d18f00182b5ac745f6c36392cbad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae92aaf2e297c5793e093b0a4bac1fd77e57ac8a21748c67f8445f9663219c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113de926d7080dc014f92b8ba11bd3606d8bc74834beb03b8c95b8d729c1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079a8708aee653042b54ee69fb8443b96da2bbf72504decacab48f6bdc5f4ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c651fdeea7383e94e5c1b73a57bd3e59e522cfd473b7c893866f4062ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018aa86298f874b06af85ad4254d13c9e44eea33623db603085080ca2b7beaf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d367a672e80947bdca503df9e94fbd779e9153e60526fd610bde5e4174000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b259fdf1ef8d294ab06d97368528a9d45570afbf547e4131f24703c8671000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059f5bb8e538f86a6e5dcd614543393f4403d6f9fc8e2e11fca42cb32540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b27b1b3554f7a8f1d65a402f4847729804b590cf9ed973a074873cc9b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cba8b5ced3eddbb8554aebbc031f9d4c5f18771fd1dc76718b6127a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000950e932cfa23b2d0b08d915d32adf00cb8457882b7312ca551384a39300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a2b52eae0bc042c153fb3fd247580d6ba6261f4b015e459d6a1c6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a114095fac65cf5d46991cd13d00e07058fefdf15abd2ee37a842f2680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c08cee8f391823a74cd3f95c70549cb5022a49de4e5a8aad3f948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008853a3b51c6dcb08f3ea487e6a347f68a914abb2b741d9eb5faf174000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bfcd1b22d1ce727432ec4beac05d8c7279268a40853fb7c851390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005acff72f64c0f3943ee3541da15995040e112ecc130f5b64c922f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015aca41648ba6e7bdf4936a95229d92c8ec87bc4e45e4686046000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fb731d8cf45ae8f07720d6bfde71a06149059fa81c08ff027e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d10dd754f727b7e501942cb04b028b0430f2687212f7fda2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c3a8a07412ed9079c1ffdc7ccf795e11946ca7f52bb76aa1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006222726c201445837d4cbd636794889950a6840bed4508d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066eb5ffb5e4d79e805adf3c69784bec4b6e17da7cc2e8df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c76c48b57a49e2bfbabc50f4eecd5c8c979a483969c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a286f767568b56aa43e2fd09a31b34dd24cb918545094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1383ae9ba1c471244d24871bbb36c4357839f8b53880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005250876e45b399496aee691132fcedad4d552ffd7ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c9e8aba0f56a49b4ed395bff1366d9672c80af8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60b3f4886ca9f844e3a9d2cc36d8e10a7c050f6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b236665480c429528741b82f21ad7ef107231300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167408ed3fdfec8bc8373ae87b8a245f38083160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3a01b7341f94ab08b78768cebcd3b20ac7da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5aa47143ca0572c4ff72288dd5a6685db480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a0c7efdfaf7fccec017522f0424affb2d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea9ef28649f524b031335a98526ee86c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bf1edaa0f48bd06b723126db609a15400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f3162625a1ee206e40f8036648a37c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102eb5cf3e7847c80897e448ee0d868000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed8464221aa93a2f11725ddcbea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009bd6a34ef7e3a3bc9aa907ea8f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062afbe873d4b9efdc54ec7509800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f728ebea41389b1d68f79480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e86926ef503946c18eb734000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e9141d62506779e0269 0x226c204326e4edf6669266db76796d45bd452823fac4b87defdbee9cad46fdf1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a16db3323a45dc2e4232dbf4f90301813be0318aa1ae3bc8861ae51850a812ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8fe6ca773ef20b128762ed56ba7726976501630aa27f7a8ad6c87acb81cda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ade1d6520348cc8add4ebe1042a98e38c4c0266a3a6ec7b4f0ca968dcb9c75798000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007097dbf11b7a7b262ddf17dae278e14987238fe1d57caa700e122d44b644570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c5a39511d9935cbd315bc8f74e942fcab3db100d4f49eb7b66bafb1454184da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001596d2b5236eb023cb0fcfffb87df44fbe0d3811825f22b5574407b22a3684380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057870a4d3e92b36e6376fb1bdf5ac814e619864b3fe89e6b74f30eae24e5f0aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e2d3afaac8ac93e107ac1346094e057054bccc37c60f3c5001c5c6e6b5c2c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c28cd9dd1935b0201eb1be0e2621318ed24bce9de9c2feacf751f5d2ce07a8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017791b41aea44c5a37176530c3cc4c9aab231c889bdf9dae5fe11a8f164c3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef1a270b2da9a6e5da0cb2a288ce9b82ed09f60b7628aa92564d7ed8dc453c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5d57ca33aa238f9b93d533a8a8ac293c6f6a74b688b0735f4b7aeeb46e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038fb6d24e3e92bfe8ccb2a164344ed8f6146378f709caa9cdc2e2278829920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad1dd874e961960cdbbfcedd23494d62418b26830f99e4f2eeaf0bcda3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e6cac7a08a47efdcff7814c2d2a5ed880b7ba0d0cebb47e5aefc886d5658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d56f6c4a81a53720c78c8fc6211e9865d2a6ba19343bbf12380b265aca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001496e08cf0adf367bcd8d63507641b986384b08024922202d870a823db480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231d287ff5bbb094b877ea21b4461231cbde0eb5e05f7b452bc23fe32600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a115d6358f621cbd8684fb171a57d29e7a20c57e9f8aa3870973831c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ba36a8df76cc1a17b7554a987bcdd65bd6528909eb4c8fa01275b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027f4e0dd85c87520ecc0a13bf0bfe1adb288c667d08bbec130069bdd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d57a3e0585e1f98d69f9daeb600de3b8c276b3bb44e617e60f6a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262e6f143db2fc6e35a482d73621ae246c492b34ed8038f4862fff080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073b28b6a622a2ec87a6686e15166c4e206a76223dc76c37393660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca7ea8094dbc07686b3c50ffd37b9ed2f32ac9b44826bd8b0fbdb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065aa85b2e8e24bd544beb761ff475fb5dfcf9bfe0d8e1d87606700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f39ec0ac3bfeb784d373848fbf9207919491ecff43ae4116964000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004572b96939796d7e5ab8340d9b259171cfdcb293a2b9e08f2e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8fe975029b3c22baae069ae7528a8f5219f07405d061a788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024f2e0523f405eb275dde58e556e3774b209f81a32ebe847d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7f01c19d9b503e28d88770a0475ea0779aa85337b58c204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4b1de0c74e1aed1276743fd3db2351f18f4e61f9e52fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d62a8e93685af9b4cdc882337b289878e298c7406c205a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e79cd52187a601e401978a9f8bcf5c4150112dae1b58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff259fb72614084031a3f7e5740abb3f1341cc7593a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135e28c1377c791e86ab569b9644783111694c4d8c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842611fb60577188ed93d78072f5e3b52997ad44080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a52119a10460726c1b20df799700a7c4734bfab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001148f56fab3009b2df7c8c9e9026c1f99e930f7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a09f9a4391bf39ee182fbcea339347ab650a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b182437ddcf99a71f85404e684340560b1b1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2734d1b8a03457d7bf52c5db4fcb0400e36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f99819f80df97469412b17f0f3243eef9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123f079873aac84bfc52e8e28e83890017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be4e3b37945f1005d36ad74750ef4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120b1a61388ef162a521255db5f4905e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013779be3672593c44db3a745ca66cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4f6e689386838edb9f3bdeb4d6700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4f43018d24945ef43aed0c955c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060bd237a861ee80d3ca5cb480800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6d0bdff3a559ea0916ae2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103177063007ea77821c33c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006500b0096bbaa9af23cd 0x4bdb4e239e0edd17a12ca6036054ca8de14f6723728bc918caac702ee3515e4c6dc2d12fe4126a2542075c0dca79d3326b96f479d 0x23eaec7b6cc34671bd2e02beda97e1cc26946d4a99e7a24d326a6cc17c16a34dfaeae19c3e3bab478e7135b5e77ae77e51f859639,
  BSMonomPM.mk 56 0x1df631fc7135000027 0x3cafc2ed833277e80c00 true 0x3e3448939460a15e429d1f617893f4e6d38e78853305b338d832b786bd2377ada0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852471daeeaba33742b1f4e7c996436ab9ae31c82df4a09cf5b6b0cbe86cb44080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001767330488e85e4db92d8100168c25429dafc089278ac80c2873b2ff2f61bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dab7a254f97517d925805cf6487afd467fc8d4087f7618e359e1c3410559405dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003023e52804e351adbc8d6a697f45d832fd6cd116b218415c2b3f4ed2341a35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000603353db86cf3bda9aa5f8abb8ef7e30cb28555d56781597ab8b1d2dd1d7133bf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd928f130627f89ddb8838c7b5d42d2501274c0683438be576c95bdf2c8ede00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067ebabadf5c49983f2eb160790a0d1f2d6e9e2fe638cf188c3400f3517569ab37800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbf26022e6035db6ba8423e4f9cbb8ed4aa63c7ecb55c889c36c52500dfdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042b1eb53466654ee26d2cddfd8774ee1a562f53f5136641698b01fad8ab93d9e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002107d75b41f221e9fa8f21fdfe007511a5b877e8e5474cd377fa1fe56b0e3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc94bbdef8007d9c65886daf59f9fc8c04599b55ab8ccf73eed7b553f1b9d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014364ba16918fb477b878b74eaa2d7428d011bb68523d8739ed5d6fc4dfd70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7e16e09b3687812252db6baac84efdb2ce136a386cbe5100a65a92d9a17180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800d8fbcd4c376fe317dae5dc4e21490a2ce67bd734a2e4c4001a44742d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a38484ca862ad92fdd7e347e34faf74917327ea21f485bcbc9b00dbaf3de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c53eef0061ad86752dfbbb8c52a5bb05731a85a23e02fb09bd8cb9d4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fbd7d5e875f8bf069de39edfe6bb5707246a9b02478ffe23f362a448ac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bdb6bfefe2c27cc0f85488d4114702c5f47beebf41f614520b85c236e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000750301d97015d3290886b9ea3a5260a4540fde62e6334a44f4c3ddf64a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5e85e69c17fd04d6c3311cd2b0cc746ef83e8b497f1353b0634e70900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4db5c33ca6b3ad78b22e683b373910b5d3b30501e250dd0c37d7ef0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a4db5c004ee5373e04baaca280f88196da9c7c873c894fce2e0ac08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b45d16d6079e19ac449f1fd6e91f9dd537e42b5f9561c55199a8d0770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224f87a440a024ae20f48a8f5979081f6c8312a15d9b41beff4622800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a7c269773c9f9dcd0a43bc4e4eab41170da5b6ff3acb93c099d388000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002279e5b767f75a7cb0f5630d3617ec01e4ba6b52d6e971a518a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000681c7ecc99c28287d5e90f14b1020232f9556bbb36164dd9187c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ade8ea32ff3f16c11980ff5035cef9c86bbe6e17d50434ab1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003753b5ee2f34c10854bc14c1c20d1149dd0e8f2fa308c5c4c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104cb0df1b4fab101d3541d6017513be5d3a7eb73eaf5245e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172c569257ee320bc47735481127cb07dc5e5ab0e950e42600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b32a57eb72dd6a197cf00fee05a4220aad02b52dc3b8b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a0123b8921a7be3b69bf4577e01cc162e7b83c862742ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d3600ca2a5a87b0dfb17b79e6880bb191b57e2f01c1aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5a26299960e933d66150cc882846457fe84b767346aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd25f954716d47584837a93449e96750ffdafd744a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063c7df77e80bd4f688c909f16bfe45c4cdb0c94c670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9ca70b7f38557f6cb15b57d90e84c97579809f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2f4e484dfe68401d3c3878734a4a8f9d6e518d5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075dfef4d161c8f5636ad27a13775d765f35791f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be7e88a54450ef1c986beecaf7bf13a163769b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea285e3864e4eebf158b4a81a869bb78c965400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002639a0a4bf28eda3bad93d7997e9ac362bb920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015afecd7a6080d89cc5227cc934fd8bd662000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d706cf8e54c5456d2b09bfb18a7e47530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d4594b558e67c642359361353a804c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7f27564bc4a174e58a9b4293c39bba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f72d917901b9eb77e8171d8165500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001083e6c75271b773ea9bf326bdd27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009de0c8e53f71cc8dd885af644cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d9926b2474e1b2429f29f354c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002753cb31b60cfbbc98ae89e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0ce07428d92433af577bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051fbbf5fed5afe29fa75 0x2054581d2e2f1fa2ec626b91a85698d4c65455eedf53f084fc5b80a8e3542378e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169fb33c15684eaf656ac0f8e68c336bd961b1b1e8d131d2437602a70645b9ec90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000becf89534bdfa7cca1501f23a9eef1912c7c6598a4893c52dbc5669c1887fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048feed90ac431e5a8b4d3350a5e3783d85ad3c0d6e72c6f870f1260e7437d8f10c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803ecad4a52bfdf4ac4a4643911fe0565f489c4b68b4da3f534bfb2c4a97060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b7db707a13d0ab174a877e0e776f15014ac694b3d8d5b3893ea70560af28d8380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018cce95f36b4bd1df1d2f07f7e0492e39127f169254957513fb686cf198d477800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000584797d9194e156658b155d5e9f118fd8d0320fdd4b540c512ff39c6a6ae0756e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f41458aed81598f1c5f5fdb771abc8bc0d761cc8346524ffa2bcf361762fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d3fa12e83cf7747a1c84982132a9fd652cfd919c0916e48cac99260bbf5abc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6893a7e1b0469b7fd3992f10086cdb70570fd8c76b78af49ffc0a5d90fac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8bcbe729c4d99fc4defdb063d67eb251ee7c0fe309808312de07518b8cb9b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5fd1d8f15bc1b3434984ec55b613a6de0ef9b530c9c33e03c0a252107888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c255a78f31702e5fa143404afdd7dfdf2c00d291cc227439efcb342c68c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045c001018102bcb62b6670b4a72825bff06888bca3877c73bd695eaa28830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9929559a77bfe225bcf1d6cc1c6bf555dc879ae4fe981a7e3f5341977ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fef975f08c8ac97521570233800770807c236dbd4915d5fb1f568bb8ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016562d1b80c70cb3a24fbbf7b60454e6cd2bb29ad0e9cba535618261aa1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3ff3ed0021124cf9fe74f9e6bfd342b63b82db0bc39470225599f2e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023dc4a5f7701a9058fd8dd244addb43a3de63ddd0087ceca9297d621aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053459824dc79ae73eae10112f0ae2dfb0fe9f4ec986b57e28c314072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c77b0743fd9fa8419893b7a8fd3b3c9211e8c87266be28b42e88165000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c388895e783ff58b4a6e3cd339e4fcee94e392aaea68827cfc456e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b02d1b614322cf91a95a16ac71eb57539796d3d9e1140fd4e813bba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e0fe24a73e4b7e7f52a3a9df30951c97fdf30f1620ef18ed0e504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a9cfc925410764788387bd094c2339154d3c26aa5a300692ae9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007da2d3ddf8ba0e234974534e886985ef9ba4a957eefcd257ea40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138b934868d7b8c175eac44f7e5afc51375c476c59944852b5e8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000565d5bb8b5d32610c741cf91167481207f4eabb9e8ab2453a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000939276953926590d1678f66fff659040b69a3efef9bd6782ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e3d091810f4bafb8b70dbde80314cb680f05579c3227a8b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036d108f38e6b8e67ea7b2188db9cd194ac4dbb21530046ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001342e4dec8a11132573e2a702f34f87b1587bb308184a9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff47653c22c00d573498055ec9ad3fe0e47b82a641a696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006380b72c406dd7ca4b5fab675043abc59244bc465634c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039ca2f517665bc6d87fa5f1e754ba8d82b3343cb0b3a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bcebac957c938221e2b6010e195a829c902e1ae4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a121e120150ee90bf96da46425dd6ff05c0ed94ebc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b1a649ec3e2a6af325565c4f5ff77a2580e4b68a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015572430ffad31aec0b8d2bb65a0a18e8e4ac75a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac43dc30ff05f987cfbc9d95de08ea698a3d6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e7053cf8c5ac192704289beefd612d0466020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127c8f8bc8fbb8056e0a9dd71592ac54a15b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fcdabb307dbe090cd79876dc88f12246e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179cf2b2fa5abac7ab15f761d709c33f76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002314c0036afdb83086a36e025fd8225500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001635d86d2c1df4600401f619ea5cf42400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001707bfe8aad6990316bf42021162f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9ac40e88709136da6eef8f0ef1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9c50693cca322eedf29b4aa028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000597227eac93a2603951dfcbc640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296769e46e5559b9ed5a01c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b85adc723a43be7b42b58c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a120da13ad21a793d07 0x46b49d6e8199b4ce8a82512206642fa5e518372367a0e12f9c2735a53c082de8bedfb3d39d28c42df77e95172ae3f89c0821ca151 0x21c2eac417b54cf0be34d0ab09c99cfa9dd15e351fd4a129ea9c48e5c782b0754d4333528e46caf5614631ee583b861ffe6d39d03,
  BSMonomPM.mk 56 0x2b1dab46f5b1358808 0x359be692d4cf00b9bb5c true 0x50b4ee976740b09954beeb4eca079227b9ae3d899237575adddcf194ea6d25004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3dca02d07eeb8309025c9f9bcf2247b07da521880909fcbeb966abb44a4c04e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000345012dbc4e367ec3eef601fedbc3e672f197c45eb4c4f72240344a21080b50a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081cdf7b5a46a703998dc009c7187a7df4b026efbaede49ee9dc21ba422d28d7720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c8f29f24d6b084b485dead88b36b1cb5e099798d1f0fd41d0da725fdb82236a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018ccee2d6b8cbd882795b1b2469b009d2fd102caca49d89d0735e40a6403fc2810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d64d6eac03136cdd2a65a72eeb829163b17baa335fa84998fe200a8b00fb11e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229bbd3d7fed71af7ebe9a3b9bb4979d4d774f3f3854d2285abd705c4596dfc3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a429c5e4b6ac5085dd788b4024964323ee8025174bee63f9debcdd3678ce48880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aef21fe58bba8140c56582b5d528671620ebb16b9882f98e048b3881c61c0c6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ee7b4d58873c309a7c9b5c106c06c4b0abdcc166c86f7a01cb313d35bf93c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d14283346486721906bfa44095d1fb338f4ed62320e435e608b66d8290506390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a0ce58549ace800552d3513dff904a1fe8a6c5775eda4ba0fef9956cd36c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004413bebab7176be82650655fb0096b0532fa0581c27801354553077731a98f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ed61fa16c6786d680e30c651041e847ff3c1333866fef16b09510bb8aa5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9342936208665c6425c3e11a7986440fb7dee7ad03b760606660f688606f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103e42297b0c5ea57e799ae02fd722f72af12b68179b99044ab511d0a85b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298157c965bfc48b516b1d7f5df613dc4c6f2b868460ee76ea32b6c7143980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021fb571d8306c8f810523d9a66958b2697aadabd40280a663e5d30bf9b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052922bceaa16d57f648a7a086579996e2f39d939381ff77e4139de5738800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003791ed192213df737084def37ef1e940bfaf5bb83f23c99328caf7968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ced3c28bac236fb3426a9e71b6fb0187ab44863824052ae46997c86c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484ba815041fcb46fe1b2f3ee77f02341051ec227c5cef62116c2b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091b2396e45684a5608d13fa50be314e0d2a97d08defed9a191fe06b080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bb796a2144ae51fe16a8a248fc9491f13c4e97ac2a730261a3eada0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000843aa9ff1c633edb1b9d4f9bd67176d4750c65eb56c4d5d3a4dcecc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000403cbe2543d1e8699c6dd370bcdbd07ffc3bf27208318762342be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df65a3a47a241473f75b4c0fc85a5c8e1994c55e0e9f96edb4d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3291238b34baeb93b21c6b603c6bf0cbcbf3b02e556d61f04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003471da33a3275b7aa17757da867ef453b0cd85e33f6da1963610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001896f206b2d4bdf68a6b3816c15e9e21e99b76341aea713d14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170062f49a67b2d01a05268d7b227aa7338aedd4e28c2097d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aff04a3a8231f3582016f732f9b2469541cef4109d1f1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8de8825fb99f56fc564afb45743beb2c19b07b027b2fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb840754f7b002ebde04a7dad59748848f6e7ad9a1e62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f51df843d2d41bfa2d8749246948e50d74f9eee143880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a57d30f540a1f8225889747c596ad491997b908d78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070ebfd211266d45fc9102fbf0b6e5d7aa484f2933dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003df98c39760357501883854eb144bed59b295de7b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200ebb0db4f78551856ed5531265e701041acacb70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a797338e8ab8b0963b34dbd99da1def00d00e8a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d5075c35bda29b99d98d7bddbbf1bca890649800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157c08d05ed5e589c4c896a311da794751c63800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003282351206c84066f8ed0b4b35472ef00d06c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d1697fe9f7435b4c387146f2fd11bc31f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363daf606afc64be41f90f425f9a66c008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002450f58f6cc8a819131c9c9a70f08588c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4ea11dfebe7f6cc03b0222b8db150a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b93333d1ad6a297e625692753c8660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001696217857072e7ed88f8e26bb57600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbf3ba938e3aa1eaa2a49e897f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006eab090a3a296e7d460340f1d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c44d6e64a73c0935e3c6f610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b86b37b232f035a3810db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa3fb2265f15b93628d 0xa169dd2ece816132a97dd69d940f244f735c7b13246eaeb5bbb9e329d4da4a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183558ba7beb2aaf11665e20b2398758940de03d4d635999a042f213f7b35e2620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fd6821f1ded66859236f9d96c7cd16e05c5789c72db50b3f3f9d057a105de7c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310eb04715ddcbf5a287d9ac5e828368e04512398be52be9c591564d791d6349600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065aedf68801a6c42f1755b42d0db712f9724382038703ee9e6567d9349f7cc06c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0b55e911473c01ff253eef98238e4cf17f25c202db758960b5ccb49479e0394000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6dc6dc2335c5344c1e19e87f3af95da4d5e2538446ecb2726ab14dcebe2adb88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fd12224789f37a3501f6679b7b95c0e61f91a0ca522fc58acd58fb371c1f041e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7fd263d9ebd5bfb82986a739aaff8e77ba7cb2335c9e8b85d0acb237f1fe0f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020923efe3594b4ce4abd69dd0aab049aedd911b7014e58f0487b7bf7bdecade5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007800f90cbc4921fc4e77439cbfcf499e0cde33e5be42a16e06992ee6af744e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ce8e5a8ddd2190eec8fba917f42b6d3a2b6f85305daaa5d45cebfad2d39688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0df67296980d5c8aa03ce1c214ea7762a36ef6802f76c37cbb70614d723fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d0db3bbf4a3f1c9c246f5ff991c85129a407054532557f904c662ce8dcde3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd3258072cc6ed2ab6d8368376b6a22f73bae7729e52487ca43f31e8ad92d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f1f583db5cd841525e6d132a4a3fcf446cb464350b6f11fb64d276d4e082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028aa67f66b45dc9f1ab47ed2ae7d0a4d2fdc4efe9d4a2d46e8e04e7e6c85c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a232a748db9ba967ed510d436d668013566dc0a9d674ec7ab8c721038c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000610b53ab49da396b300aac1052e54d428b9c7671529737524ed0fd7efcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2913da8d54898cab234ac6c77c5b5e45667b8f34e9e0f69b1837c1901a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b308f5d54daaee5c50b754771a90336fe95ca5812a0518dc0b738aa8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a400ade704bf7be5c1430e292c915f0fce705c55d137623a2702040b680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104a8907d10363224d9c83baf8b68f68ce79867aa673cb280319c02690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d1e07893aa199364b6d63e096a2bbf1be36076f0529abd10771828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012fec195fb7b4f0105100192a137090f024ab26df0c4dc6896b05b2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c9dd218e6e1e3f6a186daab6125ef36ff7584c5f2a8504b40abf66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e5b6db9c64e3525f70c4761c0ccb048258a2ba3c1ff4f0500171000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb962f6e013d7277dcbe63e2694efbc57e4d13b05fc055a90ac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dacf8c31ac2379d94b5ccdf8ac9f7560191801b5cba9ae3b6c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215fa3b4ac23902b3f3f7123821ac834b18130430ff39ece5a7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087752c78e4c258be9c3b498d2b9e74867bc8b91ca89d6239af8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f305a1966fa37b4b6194e0efa6b0da5071772bd54fc1acdb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a077213365fb6efb954b0369a1ce1a4355c404141e2731c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a1e33e0a6cfb904df475023727e17fb769140fed99328a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b08472fd1be8bc05722ac5f837ca957b55f0584a3d877700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e967d63740cdc5464cf59b4cab8dab8f474f5ad69f304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008929cbab59db9c31384f0b04bfbf56794d1eff1c8b19c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff7e37963b052656f5a43c55219b9f4f1b4398b675f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002223a2229c6d8ee2c63d3d95254aa30e5fc14ee8f9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba8f45b6d2acbad42a345653c7fbcac105c58eda7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069645fc82664c8576a91bbef113b2890b134e4b4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f1294fc3779568a69e9e76ee5e298be813084c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8b6f08def1010bebab2b73af769919350c9c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b83f14c8e1dc81806e439613dbf222fd250f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9689f53a6be5992c939842a96ea619a9858000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003663a14378c6861d3e994a0c73fe2f8eecf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002407bc7583c2b78d23d7121e5d126b36bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f6bb03936a4927ecb038fbe2b48843c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002158e11b0d8759262c75a9a6ddba901e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a3c01c413b7585d89c65dfe08a67000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142eae3b054834ab4738fda1d2e0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da880a213a8be03d17deb72aad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b219dadf8d34f71b1caf167e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b9cb263ff162de3e93094e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf3b60279059d3c98dd4fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000482706888a8812f17b1e 0x60c4ed1bb5bc7f486a4f2fbe3715d78122a26f3148e23c5f36b70f9899230622b4f728c5a77141348ae473fb014158ead909db8d 0xd124103b200ccae780482f1b5d023d0103d65615df71a413b46eefded182013e995cbe68a0f3aee6b3d495b629ed6e68f66f052c
]

private theorem c2_LL_4_hne :
    (bsSlice 16 4 raw_sep_bpL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LL_4_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice 16 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_4_r0) = true := by decide +kernel

private theorem c2_LL_4_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (16 + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_4_r1) = true := by decide +kernel

private theorem c2_LL_4_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (16 + 2) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_4_r2) = true := by decide +kernel

private theorem c2_LL_4_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice ((16 + 2) + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_4_r3) = true := by decide +kernel

private theorem c2_LL_4_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 16 4 raw_sep_bpL_cL_2a_uvs) c2_LL_4_pms = true := by decide +kernel

private theorem c2_LL_4_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 1236867603925446 = true := by decide +kernel

private theorem c2_LL_4_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 71350738886618 = true := by decide +kernel

private theorem c2_LL_4_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 44629240649 = true := by decide +kernel

private theorem c2_LL_4_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 9648340940 = true := by decide +kernel

private theorem c2_LL_4_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 6121761320 = true := by decide +kernel

private theorem c2_LL_4_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 1061921003 = true := by decide +kernel

private theorem c2_LL_4_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 29714043 = true := by decide +kernel

private theorem c2_LL_4_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 3057599 = true := by decide +kernel

private theorem c2_LL_4_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 165552 = true := by decide +kernel

private theorem c2_LL_4_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4.1 423 = true := by decide +kernel

private theorem c2_LL_4_hj :
    bsCheckConv80JoinFast c2_LL_4_pms ((c2_LL_4_r0 ++ c2_LL_4_r1) ++ (c2_LL_4_r2 ++ c2_LL_4_r3)) st_LL_ccc4 (1236867603925446 + 71350738886618) (44629240649 + 9648340940) (6121761320 + 1061921003) (29714043 + 3057599) (165552 + 423) = true := by decide +kernel

theorem cert_LL_ccc4 :
    bTube2DEq (fStageC2Chunk true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc4 = true :=
  cert_fStageC2Chunk_v10 true 16 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a
    c2_LL_4_r0 c2_LL_4_r1 c2_LL_4_r2 c2_LL_4_r3 c2_LL_4_pms st_LL_ccc4 1236867603925446 71350738886618 44629240649 9648340940 6121761320 1061921003 29714043 3057599 165552 423
    eq_pURev_bpL_cL_2a c2_LL_4_hne c2_LL_4_hp0 c2_LL_4_hp1 c2_LL_4_hp2 c2_LL_4_hp3 c2_LL_4_hpm c2_LL_4_hs0 c2_LL_4_hs1 c2_LL_4_hs2 c2_LL_4_hs3 c2_LL_4_hs4 c2_LL_4_hs5 c2_LL_4_hs6 c2_LL_4_hs7 c2_LL_4_hs8 c2_LL_4_hs9 c2_LL_4_hj

end TruthMines.UnconditionalPrimeGaps
