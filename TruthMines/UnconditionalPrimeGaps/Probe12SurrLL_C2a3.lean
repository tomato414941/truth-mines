import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc3_p0 : List (List Int) := [
  [
    Int.negSucc 2333591331331213, Int.ofNat 3939535773991511, Int.negSucc 2194800244528698, Int.ofNat 403099005678003, Int.ofNat 646844549574830, Int.negSucc 805279440664973, Int.ofNat 454722840335343, Int.negSucc 71602964359123,
    Int.negSucc 105988575592969, Int.ofNat 101850233135681, Int.negSucc 37797660276960, Int.negSucc 5360661956185, Int.ofNat 15177577992276, Int.negSucc 9733140983020, Int.ofNat 3733489866231, Int.negSucc 988895127032,
    Int.ofNat 239522181833, Int.negSucc 86588183387, Int.ofNat 32687539109, Int.negSucc 4926025103, Int.negSucc 1980358180, Int.ofNat 463323455, Int.negSucc 232554254, Int.ofNat 1672390641,
    Int.negSucc 1852720806, Int.ofNat 525086855, Int.ofNat 681391112, Int.negSucc 943587610, Int.ofNat 495271855, Int.ofNat 154108139, Int.negSucc 455597909, Int.ofNat 245243893,
    Int.ofNat 89909187, Int.negSucc 194274693, Int.ofNat 70222840, Int.ofNat 69059839, Int.negSucc 65558709, Int.negSucc 9648043, Int.ofNat 27856811, Int.negSucc 2889207,
    Int.negSucc 6574295, Int.ofNat 1861299, Int.ofNat 359007, Int.negSucc 134614, Int.ofNat 240173, Int.negSucc 487646, Int.ofNat 36749, Int.ofNat 552501,
    Int.negSucc 74296, Int.negSucc 444227, Int.negSucc 71407, Int.ofNat 268318, Int.ofNat 195312, Int.negSucc 64302, Int.negSucc 171253, Int.negSucc 67223,
    Int.ofNat 41353, Int.ofNat 55171, Int.ofNat 33357, Int.ofNat 4803, Int.negSucc 14744, Int.negSucc 11995, Int.negSucc 5159, Int.negSucc 1268,
    Int.ofNat 1163, Int.ofNat 1064, Int.ofNat 672, Int.ofNat 365, Int.ofNat 122, Int.ofNat 59, Int.ofNat 12, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4275046870316502, Int.ofNat 7693889487284084, Int.negSucc 5531562442984478, Int.ofNat 3009034189448769, Int.negSucc 1019160153829747, Int.negSucc 49255434544748, Int.ofNat 342123516243603, Int.negSucc 249185264684192,
    Int.ofNat 93741362087349, Int.negSucc 9232872542857, Int.negSucc 8844088125938, Int.ofNat 2994113920826, Int.ofNat 1836404843424, Int.negSucc 1997660100272, Int.ofNat 852576147344, Int.negSucc 277944584502,
    Int.ofNat 178213284361, Int.negSucc 139589249169, Int.ofNat 66038470234, Int.negSucc 11301605056, Int.negSucc 3932981542, Int.ofNat 1136326810, Int.negSucc 146945385, Int.ofNat 2946691190,
    Int.negSucc 4004776684, Int.ofNat 1565500946, Int.ofNat 1438051944, Int.negSucc 2238370102, Int.ofNat 1010113614, Int.ofNat 477828911, Int.negSucc 925454249, Int.ofNat 417694516,
    Int.ofNat 177077955, Int.negSucc 356474027, Int.ofNat 147969668, Int.ofNat 124281207, Int.negSucc 136887823, Int.negSucc 14383628, Int.ofNat 58920782, Int.negSucc 6792395,
    Int.negSucc 14637815, Int.ofNat 3484982, Int.ofNat 1304966, Int.ofNat 150369, Int.ofNat 290029, Int.negSucc 1291665, Int.ofNat 119781, Int.ofNat 1309808,
    Int.negSucc 161086, Int.negSucc 1022573, Int.negSucc 120718, Int.ofNat 619228, Int.ofNat 356492, Int.negSucc 166494, Int.negSucc 311753, Int.negSucc 129146,
    Int.ofNat 66767, Int.ofNat 118656, Int.ofNat 68572, Int.ofNat 4082, Int.negSucc 26854, Int.negSucc 24081, Int.negSucc 11070, Int.negSucc 1764,
    Int.ofNat 2016, Int.ofNat 2186, Int.ofNat 1378, Int.ofNat 679, Int.ofNat 273, Int.ofNat 101, Int.ofNat 32, Int.ofNat 10,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2509723974974498, Int.ofNat 5249557754897270, Int.negSucc 5590334075776427, Int.ofNat 5350338275713530, Int.negSucc 4190586868504722, Int.ofNat 2451308384508647, Int.negSucc 842462498436237, Int.negSucc 120810298413371,
    Int.ofNat 401145499334049, Int.negSucc 292828374763400, Int.ofNat 108964834547335, Int.negSucc 603643400146, Int.negSucc 27216184585742, Int.ofNat 19557796955280, Int.negSucc 8267755882358, Int.ofNat 2323341387698,
    Int.negSucc 339659440662, Int.negSucc 72718433262, Int.ofNat 66415801306, Int.negSucc 14733254228, Int.negSucc 3438649551, Int.ofNat 1492274501, Int.ofNat 199903253, Int.ofNat 2340584898,
    Int.negSucc 4266211469, Int.ofNat 2287925892, Int.ofNat 1353600899, Int.negSucc 2638139972, Int.ofNat 1135345089, Int.ofNat 624863744, Int.negSucc 966052453, Int.ofNat 359256107,
    Int.ofNat 170612289, Int.negSucc 322413909, Int.ofNat 160542279, Int.ofNat 104683180, Int.negSucc 144430799, Int.negSucc 5988756, Int.ofNat 62471466, Int.negSucc 9019280,
    Int.negSucc 16225503, Int.ofNat 3463146, Int.ofNat 1986803, Int.ofNat 606461, Int.ofNat 19736, Int.negSucc 1660859, Int.ofNat 220968, Int.ofNat 1549863,
    Int.negSucc 210771, Int.negSucc 1181792, Int.negSucc 72194, Int.ofNat 721475, Int.ofNat 304773, Int.negSucc 216698, Int.negSucc 272184, Int.negSucc 121107,
    Int.ofNat 49028, Int.ofNat 129756, Int.ofNat 69379, Int.negSucc 3380, Int.negSucc 23604, Int.negSucc 24256, Int.negSucc 11755, Int.negSucc 736,
    Int.ofNat 1649, Int.ofNat 2266, Int.ofNat 1398, Int.ofNat 613, Int.ofNat 302, Int.ofNat 81, Int.ofNat 38, Int.ofNat 7,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 474690045707681, Int.negSucc 129946157642035, Int.negSucc 1742108287776569, Int.ofNat 3387934655123811, Int.negSucc 3828315554157487, Int.ofNat 3010430918539615, Int.negSucc 1627645721484989, Int.ofNat 458701358771566,
    Int.ofNat 136354731397567, Int.negSucc 249116294045650, Int.ofNat 150928207708198, Int.negSucc 44259268452294, Int.negSucc 5496455383032, Int.ofNat 13516579642749, Int.negSucc 7944208044123, Int.ofNat 2831477105270,
    Int.negSucc 584348998708, Int.negSucc 17808334562, Int.ofNat 65465048982, Int.negSucc 19116671820, Int.negSucc 2101508526, Int.ofNat 1507618964, Int.ofNat 72062173, Int.ofNat 2434301418,
    Int.negSucc 4165361738, Int.ofNat 2195241334, Int.ofNat 1140182611, Int.negSucc 2388464341, Int.ofNat 1207553314, Int.ofNat 405309639, Int.negSucc 923145404, Int.ofNat 458159254,
    Int.ofNat 121015475, Int.negSucc 344187244, Int.ofNat 181492523, Int.ofNat 102900662, Int.negSucc 147487151, Int.negSucc 2675930, Int.ofNat 60726991, Int.negSucc 10417305,
    Int.negSucc 14707069, Int.ofNat 3931675, Int.ofNat 1326350, Int.ofNat 338517, Int.ofNat 205441, Int.negSucc 1430137, Int.ofNat 205542, Int.ofNat 1368268,
    Int.negSucc 230181, Int.negSucc 1063479, Int.negSucc 68840, Int.ofNat 664940, Int.ofNat 327254, Int.negSucc 207378, Int.negSucc 305043, Int.negSucc 108666,
    Int.ofNat 69750, Int.ofNat 118556, Int.ofNat 67059, Int.negSucc 842, Int.negSucc 27427, Int.negSucc 23142, Int.negSucc 10764, Int.negSucc 1146,
    Int.ofNat 2076, Int.ofNat 2153, Int.ofNat 1357, Int.ofNat 627, Int.ofNat 268, Int.ofNat 89, Int.ofNat 32, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3211663638793617, Int.negSucc 5727113378438993, Int.ofNat 3911677847433324, Int.negSucc 1667223145256793, Int.negSucc 227866832261017, Int.ofNat 1268637731079031, Int.negSucc 1413528948725226, Int.ofNat 997756802215399,
    Int.negSucc 458420065120369, Int.ofNat 82664845601141, Int.ofNat 68599520772912, Int.negSucc 76148091343236, Int.ofNat 39300619233742, Int.negSucc 11028136281660, Int.ofNat 221659305059, Int.ofNat 1245150019963,
    Int.negSucc 497078453682, Int.ofNat 18372767072, Int.ofNat 62128515296, Int.negSucc 24501843128, Int.ofNat 209089922, Int.ofNat 1377434855, Int.negSucc 122683013, Int.ofNat 2494780601,
    Int.negSucc 3934017556, Int.ofNat 2077918803, Int.ofNat 758400075, Int.negSucc 2016374122, Int.ofNat 1349979126, Int.ofNat 88796966, Int.negSucc 885421848, Int.ofNat 593106045,
    Int.ofNat 67091465, Int.negSucc 369372974, Int.ofNat 201222227, Int.ofNat 97136572, Int.negSucc 147335503, Int.ofNat 3504176, Int.ofNat 56904058, Int.negSucc 13008810,
    Int.negSucc 12422091, Int.ofNat 4801253, Int.ofNat 540068, Int.negSucc 72358, Int.ofNat 332465, Int.negSucc 1134008, Int.ofNat 267730, Int.ofNat 1151164,
    Int.negSucc 309676, Int.negSucc 925504, Int.negSucc 27367, Int.ofNat 600606, Int.ofNat 329820, Int.negSucc 195937, Int.negSucc 331767, Int.negSucc 98910,
    Int.ofNat 92996, Int.ofNat 109817, Int.ofNat 61436, Int.ofNat 1393, Int.negSucc 30849, Int.negSucc 22405, Int.negSucc 9330, Int.negSucc 1531,
    Int.ofNat 2507, Int.ofNat 2061, Int.ofNat 1280, Int.ofNat 648, Int.ofNat 221, Int.ofNat 100, Int.ofNat 22, Int.ofNat 10,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3733472791031586, Int.negSucc 7353509979598717, Int.ofNat 6815875163656866, Int.negSucc 5532767553502280, Int.ofNat 3552297788514624, Int.negSucc 1433336183076139, Int.negSucc 128488249429033, Int.ofNat 795980004328662,
    Int.negSucc 740835571998067, Int.ofNat 392428292261111, Int.negSucc 95569276429639, Int.negSucc 35936483697505, Int.ofNat 50019475086035, Int.negSucc 26377321072448, Int.ofNat 7736679515828, Int.negSucc 815084909068,
    Int.negSucc 250104042293, Int.ofNat 46753688439, Int.ofNat 54879089242, Int.negSucc 30896067152, Int.ofNat 3658163980, Int.ofNat 1128149789, Int.negSucc 101377271, Int.ofNat 2078496206,
    Int.negSucc 3832892119, Int.ofNat 2482233750, Int.ofNat 315302099, Int.negSucc 1927865411, Int.ofNat 1549484952, Int.negSucc 96677898, Int.negSucc 862172287, Int.ofNat 657404472,
    Int.ofNat 12840545, Int.negSucc 354207008, Int.ofNat 222149750, Int.ofNat 71564575, Int.negSucc 148124671, Int.ofNat 17226538, Int.ofNat 54185216, Int.negSucc 17539734,
    Int.negSucc 11126533, Int.ofNat 5730672, Int.ofNat 388707, Int.negSucc 156295, Int.ofNat 136329, Int.negSucc 1128029, Int.ofNat 479174, Int.ofNat 1133206,
    Int.negSucc 471375, Int.negSucc 920502, Int.ofNat 84642, Int.ofNat 615913, Int.ofNat 266612, Int.negSucc 215576, Int.negSucc 313607, Int.negSucc 91827,
    Int.ofNat 99741, Int.ofNat 114033, Int.ofNat 54208, Int.negSucc 2479, Int.negSucc 30243, Int.negSucc 22421, Int.negSucc 8444, Int.negSucc 965,
    Int.ofNat 2476, Int.ofNat 2085, Int.ofNat 1215, Int.ofNat 611, Int.ofNat 208, Int.ofNat 90, Int.ofNat 21, Int.ofNat 9,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1214970322205040, Int.negSucc 2811255082371716, Int.ofNat 3617296111509966, Int.negSucc 4118025118552855, Int.ofNat 3784083456514450, Int.negSucc 2669716800888885, Int.ofNat 1300416058949509, Int.negSucc 238938162959433,
    Int.negSucc 268357389892544, Int.ofNat 327097629585383, Int.negSucc 192457233743350, Int.ofNat 60729051566004, Int.ofNat 1645544440696, Int.negSucc 12650575139329, Int.ofNat 6590133950484, Int.negSucc 1433861546143,
    Int.negSucc 87260536439, Int.ofNat 81807641026, Int.ofNat 39879180184, Int.negSucc 37484461716, Int.ofNat 8530803162, Int.ofNat 506449521, Int.ofNat 356480032, Int.ofNat 1077472608,
    Int.negSucc 3967132513, Int.ofNat 3555791522, Int.negSucc 155918004, Int.negSucc 2220511633, Int.ofNat 1786635818, Int.negSucc 97283053, Int.negSucc 837572287, Int.ofNat 625757045,
    Int.negSucc 53080485, Int.negSucc 289773665, Int.ofNat 251286505, Int.ofNat 24655156, Int.negSucc 153560658, Int.ofNat 37777175, Int.ofNat 54166814, Int.negSucc 23132785,
    Int.negSucc 11309392, Int.ofNat 6172511, Int.ofNat 902792, Int.ofNat 350465, Int.negSucc 281769, Int.negSucc 1521189, Int.ofNat 732155, Int.ofNat 1359317,
    Int.negSucc 635596, Int.negSucc 1073806, Int.ofNat 218226, Int.ofNat 733085, Int.ofNat 160880, Int.negSucc 287563, Int.negSucc 254139, Int.negSucc 73224,
    Int.ofNat 84289, Int.ofNat 127395, Int.ofNat 49660, Int.negSucc 13761, Int.negSucc 26098, Int.negSucc 22310, Int.negSucc 8519, Int.ofNat 585,
    Int.ofNat 2033, Int.ofNat 2172, Int.ofNat 1186, Int.ofNat 508, Int.ofNat 231, Int.ofNat 61, Int.ofNat 27, Int.ofNat 5,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1740265666006741, Int.ofNat 3096873984954965, Int.negSucc 2047259697861439, Int.ofNat 642374525490337, Int.ofNat 649887126493433, Int.negSucc 1398546809998893, Int.ofNat 1450469544721330, Int.negSucc 1004477248546328,
    Int.ofNat 437970529225615, Int.negSucc 43305792964837, Int.negSucc 105840025080426, Int.ofNat 97286637850348, Int.negSucc 45804943557853, Int.ofNat 11412669273207, Int.negSucc 231374387062, Int.negSucc 577213292928,
    Int.negSucc 72403715438, Int.ofNat 121053566979, Int.ofNat 11514328790, Int.negSucc 40237871006, Int.ofNat 15262760130, Int.negSucc 1322503339, Int.ofNat 466043880, Int.ofNat 484457925,
    Int.negSucc 3517421176, Int.ofNat 3976324274, Int.negSucc 908715303, Int.negSucc 1912616914, Int.ofNat 1987955930, Int.negSucc 411274908, Int.negSucc 717608432, Int.ofNat 703421397,
    Int.negSucc 163689142, Int.negSucc 256072704, Int.ofNat 285676474, Int.negSucc 12401734, Int.negSucc 152841882, Int.ofNat 54368869, Int.ofNat 48824893, Int.negSucc 27508342,
    Int.negSucc 8785228, Int.ofNat 6717051, Int.ofNat 331602, Int.ofNat 349279, Int.negSucc 323312, Int.negSucc 1422694, Int.ofNat 864217, Int.ofNat 1219751,
    Int.negSucc 750252, Int.negSucc 981934, Int.ofNat 301323, Int.ofNat 709699, Int.ofNat 121420, Int.negSucc 309616, Int.negSucc 255948, Int.negSucc 45699,
    Int.ofNat 99630, Int.ofNat 118426, Int.ofNat 43959, Int.negSucc 16633, Int.negSucc 28041, Int.negSucc 20544, Int.negSucc 7397, Int.ofNat 931,
    Int.ofNat 2237, Int.ofNat 2064, Int.ofNat 1121, Int.ofNat 461, Int.ofNat 210, Int.ofNat 52, Int.ofNat 25, Int.ofNat 3,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p1 : List (List Int) := [
  [
    Int.negSucc 2362369722677579, Int.ofNat 4654134780788822, Int.negSucc 4302985260275007, Int.ofNat 3443060814312062, Int.negSucc 2104817922569925, Int.ofNat 679940597290467, Int.ofNat 341550750977062, Int.negSucc 725874968537011,
    Int.ofNat 606590558230455, Int.negSucc 302577725201141, Int.ofNat 64783842145362, Int.ofNat 32871475310977, Int.negSucc 38095846094903, Int.ofNat 17597301232433, Int.negSucc 4081558250408, Int.ofNat 241970171530,
    Int.negSucc 64431635879, Int.ofNat 139614718437, Int.negSucc 28343021223, Int.negSucc 33535145289, Int.ofNat 22233302206, Int.negSucc 5118797336, Int.ofNat 1005071218, Int.ofNat 369778762,
    Int.negSucc 3000290964, Int.ofNat 3775882061, Int.negSucc 1552686248, Int.negSucc 1141912486, Int.ofNat 1952165127, Int.negSucc 893790056, Int.negSucc 443542842, Int.ofNat 804212596,
    Int.negSucc 323144890, Int.negSucc 218378858, Int.ofNat 321787410, Int.negSucc 49456933, Int.negSucc 145239070, Int.ofNat 68592657, Int.ofNat 39002684, Int.negSucc 30319045,
    Int.negSucc 4353946, Int.ofNat 6803325, Int.negSucc 947665, Int.ofNat 276634, Int.negSucc 81749, Int.negSucc 1130679, Int.ofNat 861458, Int.ofNat 912557,
    Int.negSucc 789826, Int.negSucc 777480, Int.ofNat 332266, Int.ofNat 632491, Int.ofNat 120355, Int.negSucc 324661, Int.negSucc 280573, Int.negSucc 4931,
    Int.ofNat 123534, Int.ofNat 98003, Int.ofNat 38967, Int.negSucc 16557, Int.negSucc 32666, Int.negSucc 17567, Int.negSucc 5757, Int.ofNat 647,
    Int.ofNat 2813, Int.ofNat 1813, Int.ofNat 1035, Int.ofNat 454, Int.ofNat 155, Int.ofNat 61, Int.ofNat 14, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 801810079618954, Int.ofNat 1777448404975139, Int.negSucc 2150189584880072, Int.ofNat 2386139331106066, Int.negSucc 2210927916803905, Int.ofNat 1609091091998237, Int.negSucc 823011244309473, Int.ofNat 167849065858178,
    Int.ofNat 175880604148738, Int.negSucc 232991650854077, Int.ofNat 148273656430572, Int.negSucc 54700644952071, Int.ofNat 6465093344434, Int.ofNat 4533686232261, Int.negSucc 2361463083660, Int.ofNat 233620972307,
    Int.ofNat 27996923520, Int.ofNat 114177618511, Int.negSucc 67487387309, Int.negSucc 14198022151, Int.ofNat 26046544849, Int.negSucc 10131620608, Int.ofNat 2331179703, Int.negSucc 375396475,
    Int.negSucc 2037307165, Int.ofNat 3690553911, Int.negSucc 2481903531, Int.negSucc 329481699, Int.ofNat 1967884448, Int.negSucc 1329916709, Int.negSucc 196565522, Int.ofNat 832613310,
    Int.negSucc 437445567, Int.negSucc 137671414, Int.ofNat 321163163, Int.negSucc 102833334, Int.negSucc 119508487, Int.ofNat 87658584, Int.ofNat 23507523, Int.negSucc 34575783,
    Int.ofNat 755011, Int.ofNat 7399184, Int.negSucc 1739172, Int.ofNat 44957, Int.negSucc 303762, Int.negSucc 829794, Int.ofNat 1142168, Int.ofNat 638262,
    Int.negSucc 1002689, Int.negSucc 598259, Int.ofNat 485457, Int.ofNat 558388, Int.ofNat 31691, Int.negSucc 322988, Int.negSucc 259166, Int.ofNat 13233,
    Int.ofNat 139633, Int.ofNat 91007, Int.ofNat 26446, Int.negSucc 18467, Int.negSucc 33091, Int.negSucc 16212, Int.negSucc 3909, Int.ofNat 832,
    Int.ofNat 2976, Int.ofNat 1697, Int.ofNat 914, Int.ofNat 430, Int.ofNat 113, Int.ofNat 62, Int.ofNat 7, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 970533727705876, Int.negSucc 1767642150367862, Int.ofNat 1252619193854528, Int.negSucc 473539446840160, Int.negSucc 342122552943208, Int.ofNat 890103024971618, Int.negSucc 991416359025343, Int.ofNat 721022966381173,
    Int.negSucc 328563909417672, Int.ofNat 39143471606670, Int.ofNat 75106567222069, Int.negSucc 71060612271855, Int.ofNat 33833839888443, Int.negSucc 9073117112493, Int.ofNat 1104145573205, Int.negSucc 171972279821,
    Int.ofNat 137314249493, Int.ofNat 46714231238, Int.negSucc 86492148631, Int.ofNat 15120174674, Int.ofNat 22099145166, Int.negSucc 15371066038, Int.ofNat 5210849542, Int.negSucc 1665129985,
    Int.negSucc 1215545159, Int.ofNat 3718474487, Int.negSucc 3134062126, Int.ofNat 293075909, Int.ofNat 1741927580, Int.negSucc 1510731782, Int.ofNat 122068108, Int.ofNat 693565099,
    Int.negSucc 538351518, Int.ofNat 9041857, Int.ofNat 300562458, Int.negSucc 171293883, Int.negSucc 86095779, Int.ofNat 106886077, Int.ofNat 7472624, Int.negSucc 37055219,
    Int.ofNat 4815193, Int.ofNat 6796354, Int.negSucc 1830936, Int.ofNat 484686, Int.negSucc 758643, Int.negSucc 918405, Int.ofNat 1440759, Int.ofNat 605901,
    Int.negSucc 1196147, Int.negSucc 579637, Int.ofNat 657527, Int.ofNat 585565, Int.negSucc 115206, Int.negSucc 368260, Int.negSucc 177146, Int.ofNat 35173,
    Int.ofNat 124824, Int.ofNat 98426, Int.ofNat 15236, Int.negSucc 28698, Int.negSucc 27518, Int.negSucc 15509, Int.negSucc 3213, Int.ofNat 2233,
    Int.ofNat 2455, Int.ofNat 1724, Int.ofNat 825, Int.ofNat 333, Int.ofNat 122, Int.ofNat 38, Int.ofNat 11, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1246484120242194, Int.negSucc 2476168619823805, Int.ofNat 2339644859984507, Int.negSucc 1930804026130089, Int.ofNat 1232061322928811, Int.negSucc 439245712649674, Int.negSucc 166710285093682, Int.ofNat 424177869350911,
    Int.negSucc 379965609504229, Int.ofNat 207348657689443, Int.negSucc 59813193496026, Int.negSucc 7561360240814, Int.ofNat 17091856449584, Int.negSucc 8277083231658, Int.ofNat 1913933608323, Int.negSucc 269929677855,
    Int.ofNat 153811694328, Int.negSucc 27978865417, Int.negSucc 72655828738, Int.ofNat 43360942819, Int.ofNat 7631123139, Int.negSucc 17290239593, Int.ofNat 9112679799, Int.negSucc 4016049066,
    Int.ofNat 173811882, Int.ofNat 3596063782, Int.negSucc 3871739108, Int.ofNat 991593074, Int.ofNat 1444104489, Int.negSucc 1606483710, Int.ofNat 430417485, Int.ofNat 488553947,
    Int.negSucc 589601763, Int.ofNat 167906579, Int.ofNat 245186851, Int.negSucc 231599649, Int.negSucc 38538662, Int.ofNat 119024853, Int.negSucc 12301820, Int.negSucc 36889386,
    Int.ofNat 9378126, Int.ofNat 5838530, Int.negSucc 1835862, Int.ofNat 681494, Int.negSucc 1294964, Int.negSucc 751353, Int.ofNat 1771869, Int.ofNat 392963,
    Int.negSucc 1403308, Int.negSucc 432909, Int.ofNat 836773, Int.ofNat 522483, Int.negSucc 257870, Int.negSucc 366157, Int.negSucc 110036, Int.ofNat 49783,
    Int.ofNat 122537, Int.ofNat 96890, Int.ofNat 1281, Int.negSucc 34178, Int.negSucc 23459, Int.negSucc 14437, Int.negSucc 1971, Int.ofNat 3145,
    Int.ofNat 2050, Int.ofNat 1710, Int.ofNat 716, Int.ofNat 251, Int.ofNat 128, Int.ofNat 16, Int.ofNat 15, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 241753492772033, Int.negSucc 577147692818232, Int.ofNat 807515294262941, Int.negSucc 1039689274306423, Int.ofNat 1115304904393207, Int.negSucc 949775842630551, Int.ofNat 598338998623840, Int.negSucc 220750775548917,
    Int.negSucc 34492042769165, Int.ofNat 122960814366684, Int.negSucc 100069183851803, Int.ofNat 47783755470875, Int.negSucc 13260342325576, Int.ofNat 1337100259553, Int.ofNat 182231558723, Int.negSucc 1778595266,
    Int.ofNat 77191369418, Int.negSucc 72565408964, Int.negSucc 32200483640, Int.ofNat 56959152714, Int.negSucc 13925585700, Int.negSucc 13113519917, Int.ofNat 12033843201, Int.negSucc 5975114638,
    Int.ofNat 2112578815, Int.ofNat 1798803540, Int.negSucc 3946802122, Int.ofNat 2445285995, Int.ofNat 526874771, Int.negSucc 1838345587, Int.ofNat 974072678, Int.ofNat 306517053,
    Int.negSucc 681512354, Int.ofNat 285970284, Int.ofNat 186988630, Int.negSucc 252512685, Int.ofNat 12991263, Int.ofNat 108879482, Int.negSucc 34212139, Int.negSucc 28129282,
    Int.ofNat 15569574, Int.ofNat 2740849, Int.negSucc 3148685, Int.ofNat 915327, Int.negSucc 918940, Int.negSucc 202682, Int.ofNat 1525954, Int.negSucc 164834,
    Int.negSucc 1248929, Int.negSucc 53881, Int.ofNat 777511, Int.ofNat 345272, Int.negSucc 247639, Int.negSucc 350934, Int.negSucc 118406, Int.ofNat 101671,
    Int.ofNat 136293, Int.ofNat 63683, Int.negSucc 3579, Int.negSucc 32671, Int.negSucc 26378, Int.negSucc 10047, Int.negSucc 483, Int.ofNat 2766,
    Int.ofNat 2405, Int.ofNat 1389, Int.ofNat 623, Int.ofNat 226, Int.ofNat 88, Int.ofNat 19, Int.ofNat 10, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 650622881904560, Int.ofNat 1229652591878477, Int.negSucc 987377896619756, Int.ofNat 556153249239441, Int.negSucc 29500393113757, Int.negSucc 397484676817452, Int.ofNat 565026225533424, Int.negSucc 470453047044436,
    Int.ofNat 251532099252548, Int.negSucc 62671132497111, Int.negSucc 27060857953313, Int.ofNat 38046354329209, Int.negSucc 20664183488920, Int.ofNat 6494804083262, Int.negSucc 1249080852728, Int.ofNat 229971698156,
    Int.negSucc 9944326900, Int.negSucc 75873260707, Int.ofNat 15573823863, Int.ofNat 47670787012, Int.negSucc 34616307145, Int.negSucc 624560114, Int.ofNat 12484759816, Int.negSucc 8677700393,
    Int.ofNat 3984175615, Int.negSucc 48071914, Int.negSucc 3170229891, Int.ofNat 3345579912, Int.negSucc 703208540, Int.negSucc 1556722042, Int.ofNat 1439810513, Int.negSucc 89584933,
    Int.negSucc 657972874, Int.ofNat 444173885, Int.ofNat 78084036, Int.negSucc 267784629, Int.ofNat 74165948, Int.ofNat 92542102, Int.negSucc 53995484, Int.negSucc 17535739,
    Int.ofNat 19125882, Int.negSucc 537036, Int.negSucc 3137686, Int.ofNat 1165179, Int.negSucc 1033657, Int.ofNat 238848, Int.ofNat 1440261, Int.negSucc 605789,
    Int.negSucc 1162291, Int.ofNat 261273, Int.ofNat 773206, Int.ofNat 178103, Int.negSucc 291814, Int.negSucc 317257, Int.negSucc 89342, Int.ofNat 133522,
    Int.ofNat 139760, Int.ofNat 38259, Int.negSucc 11800, Int.negSucc 30840, Int.negSucc 27068, Int.negSucc 6343, Int.ofNat 1063, Int.ofNat 2290,
    Int.ofNat 2689, Int.ofNat 1066, Int.ofNat 521, Int.ofNat 218, Int.ofNat 40, Int.ofNat 30, Int.ofNat 0, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 557909388994340, Int.ofNat 1130414642910481, Int.negSucc 1130161277241877, Int.ofNat 1024132663254756, Int.negSucc 763201844808072, Int.ofNat 398821890322708, Int.negSucc 57473571607866, Int.negSucc 148381954690728,
    Int.ofNat 193525535233087, Int.negSucc 137451966298543, Int.ofNat 62099000166938, Int.negSucc 14874628654719, Int.negSucc 1058413126872, Int.ofNat 2057452969728, Int.negSucc 621362731593, Int.ofNat 129508226264,
    Int.negSucc 38676352696, Int.negSucc 49959740879, Int.ofNat 50006851123, Int.ofNat 16943896529, Int.negSucc 42086438031, Int.ofNat 17596320359, Int.ofNat 5794355473, Int.negSucc 10495777551,
    Int.ofNat 7082811534, Int.negSucc 2317081774, Int.negSucc 2178914324, Int.ofNat 3784542641, Int.negSucc 1784873723, Int.negSucc 922800634, Int.ofNat 1588616003, Int.negSucc 545128749,
    Int.negSucc 438977650, Int.ofNat 554703683, Int.negSucc 98136989, Int.negSucc 242773227, Int.ofNat 147338265, Int.ofNat 60176633, Int.negSucc 72902381, Int.negSucc 3413253,
    Int.ofNat 21315123, Int.negSucc 3836082, Int.negSucc 2667159, Int.ofNat 1110739, Int.negSucc 1191875, Int.ofNat 776873, Int.ofNat 1299706, Int.negSucc 1032174,
    Int.negSucc 1022313, Int.ofNat 548693, Int.ofNat 747991, Int.ofNat 21891, Int.negSucc 352714, Int.negSucc 278720, Int.negSucc 27527, Int.ofNat 152586,
    Int.ofNat 124038, Int.ofNat 24199, Int.negSucc 20469, Int.negSucc 32585, Int.negSucc 22958, Int.negSucc 3878, Int.ofNat 1884, Int.ofNat 2529,
    Int.ofNat 2443, Int.ofNat 884, Int.ofNat 433, Int.ofNat 175, Int.ofNat 22, Int.ofNat 28, Int.negSucc 2, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 71065249801217, Int.negSucc 90716681163018, Int.negSucc 59615610379127, Int.ofNat 274694332981757, Int.negSucc 466731800371230, Int.ofNat 533287636203507, Int.negSucc 437870383588869, Int.ofNat 244144730139732,
    Int.negSucc 62119415251800, Int.negSucc 36891803421425, Int.ofNat 54654443650672, Int.negSucc 34468096352454, Int.ofNat 13400259077320, Int.negSucc 3317873637783, Int.ofNat 578712038210, Int.negSucc 90302843049,
    Int.negSucc 15904366968, Int.negSucc 17091241062, Int.ofNat 58061972332, Int.negSucc 21086357671, Int.negSucc 28960436199, Int.ofNat 31235003013, Int.negSucc 6996901922, Int.negSucc 8043297682,
    Int.ofNat 8994134622, Int.negSucc 4600132416, Int.negSucc 115411664, Int.ofNat 2980958157, Int.negSucc 2718511180, Int.ofNat 355805334, Int.ofNat 1357804141, Int.negSucc 1104407356,
    Int.negSucc 48503377, Int.ofNat 621531766, Int.negSucc 294793467, Int.negSucc 185078582, Int.ofNat 201147506, Int.ofNat 18199235, Int.negSucc 76336775, Int.ofNat 11837740,
    Int.ofNat 16540405, Int.negSucc 7185207, Int.ofNat 218127, Int.ofNat 1479190, Int.negSucc 2083008, Int.ofNat 739339, Int.ofNat 1385666, Int.negSucc 984868,
    Int.negSucc 989601, Int.ofNat 540616, Int.ofNat 831365, Int.negSucc 8908, Int.negSucc 532684, Int.negSucc 246208, Int.ofNat 122452, Int.ofNat 131932,
    Int.ofNat 77185, Int.ofNat 39531, Int.negSucc 34949, Int.negSucc 40265, Int.negSucc 10455, Int.negSucc 4507, Int.ofNat 1998, Int.ofNat 3956,
    Int.ofNat 1301, Int.ofNat 1003, Int.ofNat 341, Int.ofNat 74, Int.ofNat 60, Int.negSucc 1, Int.ofNat 6, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p2 : List (List Int) := [
  [
    Int.ofNat 395047574252177, Int.negSucc 767184645855047, Int.ofNat 673151605263189, Int.negSucc 471741186114208, Int.ofNat 186100756294242, Int.ofNat 87558965354724, Int.negSucc 245554190466561, Int.ofNat 255030134155392,
    Int.negSucc 168250156134436, Int.ofNat 68375153378084, Int.negSucc 7464425058136, Int.negSucc 11034227755616, Int.ofNat 8552401427819, Int.negSucc 3201610940385, Int.ofNat 726728373517, Int.negSucc 131985989335,
    Int.ofNat 3470444702, Int.ofNat 7125864643, Int.ofNat 41798592359, Int.negSucc 47905767250, Int.ofNat 1172751317, Int.ofNat 30471994023, Int.negSucc 21881525075, Int.ofNat 885473945,
    Int.ofNat 9054634693, Int.negSucc 7555622333, Int.ofNat 2170983960, Int.ofNat 1997139159, Int.negSucc 2993626072, Int.ofNat 1316883869, Int.ofNat 712521733, Int.negSucc 1237719380,
    Int.ofNat 426149446, Int.ofNat 433853695, Int.negSucc 464373266, Int.negSucc 27679737, Int.ofNat 230203292, Int.negSucc 50604724, Int.negSucc 72963334, Int.ofNat 30407622,
    Int.ofNat 12883473, Int.negSucc 8829752, Int.ofNat 994901, Int.negSucc 528, Int.negSucc 1700451, Int.ofNat 1959951, Int.ofNat 868310, Int.negSucc 1742572,
    Int.negSucc 623431, Int.ofNat 1059025, Int.ofNat 640935, Int.negSucc 357884, Int.negSucc 464894, Int.negSucc 89536, Int.ofNat 102365, Int.ofNat 126354,
    Int.ofNat 92372, Int.ofNat 5202, Int.negSucc 44070, Int.negSucc 28974, Int.negSucc 10745, Int.negSucc 2155, Int.ofNat 3669, Int.ofNat 3016,
    Int.ofNat 1299, Int.ofNat 827, Int.ofNat 218, Int.ofNat 72, Int.ofNat 41, Int.negSucc 2, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 212628954817902, Int.negSucc 446156983742911, Int.ofNat 491269176615499, Int.negSucc 514483439999786, Int.ofNat 466038472427960, Int.negSucc 331163901428601, Int.ofNat 150885026279023, Int.ofNat 2938573912096,
    Int.negSucc 80348345158138, Int.ofNat 83788897375754, Int.negSucc 51820987746960, Int.ofNat 21130844655585, Int.negSucc 5393616461525, Int.ofNat 730910856433, Int.negSucc 53096350680, Int.ofNat 3546857792,
    Int.negSucc 6441993512, Int.ofNat 23280540908, Int.ofNat 9693022205, Int.negSucc 49308073441, Int.ofNat 33835349666, Int.ofNat 9172636776, Int.negSucc 27118303908, Int.ofNat 15125096287,
    Int.ofNat 2211264361, Int.negSucc 9227742652, Int.ofNat 6178077899, Int.negSucc 48033873, Int.negSucc 3210633441, Int.ofNat 2297646924, Int.ofNat 66582859, Int.negSucc 1154205286,
    Int.ofNat 717226950, Int.ofNat 136597777, Int.negSucc 465598932, Int.ofNat 153242330, Int.ofNat 169931111, Int.negSucc 119579547, Int.negSucc 35847778, Int.ofNat 48998578,
    Int.ofNat 91761, Int.negSucc 12322570, Int.ofNat 2998187, Int.ofNat 524156, Int.negSucc 789314, Int.ofNat 1735091, Int.negSucc 274636, Int.negSucc 1585410,
    Int.ofNat 169753, Int.ofNat 1014170, Int.ofNat 234342, Int.negSucc 376497, Int.negSucc 358454, Int.negSucc 87996, Int.ofNat 140416, Int.ofNat 156006,
    Int.ofNat 50862, Int.negSucc 16314, Int.negSucc 37062, Int.negSucc 28618, Int.negSucc 7661, Int.ofNat 1362, Int.ofNat 3193, Int.ofNat 2824,
    Int.ofNat 1162, Int.ofNat 572, Int.ofNat 190, Int.ofNat 42, Int.ofNat 31, Int.negSucc 2, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 188554045597801, Int.ofNat 347077886481636, Int.negSucc 242967842058942, Int.ofNat 56627489687202, Int.ofNat 162195848900908, Int.negSucc 316548615002613, Int.ofNat 337122966547452, Int.negSucc 239976969823346,
    Int.ofNat 105891947736272, Int.negSucc 9792521256628, Int.negSucc 26198433725292, Int.ofNat 23598262434187, Int.negSucc 11345217808797, Int.ofNat 3517594802802, Int.negSucc 779107429672, Int.ofNat 154114048485,
    Int.negSucc 32922355564, Int.ofNat 30042238638, Int.negSucc 23232189437, Int.negSucc 21673728684, Int.ofNat 46497343887, Int.negSucc 21739818584, Int.negSucc 13885321368, Int.ofNat 23203630743,
    Int.negSucc 9665844365, Int.negSucc 5020305541, Int.ofNat 8626405071, Int.negSucc 3639034638, Int.negSucc 1793945740, Int.ofNat 2980469696, Int.negSucc 1060308282, Int.negSucc 736697217,
    Int.ofNat 990345102, Int.negSucc 233827195, Int.negSucc 398650315, Int.ofNat 300267642, Int.ofNat 83053974, Int.negSucc 150748303, Int.ofNat 4810128, Int.ofNat 47319531,
    Int.negSucc 11498404, Int.negSucc 7481730, Int.ofNat 4520925, Int.negSucc 2018933, Int.negSucc 247890, Int.ofNat 2675044, Int.negSucc 864518, Int.negSucc 1985608,
    Int.ofNat 581756, Int.ofNat 1354621, Int.negSucc 40694, Int.negSucc 701441, Int.negSucc 198758, Int.ofNat 102403, Int.ofNat 66444, Int.ofNat 134969,
    Int.ofNat 77690, Int.negSucc 61078, Int.negSucc 38925, Int.negSucc 9161, Int.negSucc 13586, Int.ofNat 4883, Int.ofNat 4909, Int.ofNat 536,
    Int.ofNat 1929, Int.ofNat 151, Int.ofNat 102, Int.ofNat 116, Int.negSucc 39, Int.ofNat 27, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 219577652581044, Int.ofNat 443510195830388, Int.negSucc 441340248944537, Int.ofNat 398913664028788, Int.negSucc 293733181540877, Int.ofNat 141445509361800, Int.ofNat 6189891633555, Int.negSucc 96339737024561,
    Int.ofNat 112702728058733, Int.negSucc 80634177271426, Int.ofNat 39341465730883, Int.negSucc 12524375384455, Int.ofNat 2047992872708, Int.ofNat 85113599760, Int.negSucc 124210483855, Int.ofNat 61223308439,
    Int.negSucc 35454198051, Int.ofNat 30148592301, Int.negSucc 39768650660, Int.ofNat 17137726120, Int.ofNat 27727599997, Int.negSucc 40528994101, Int.ofNat 13146774736, Int.ofNat 15682391915,
    Int.negSucc 19404813981, Int.ofNat 5359842753, Int.ofNat 6648904689, Int.negSucc 7331332158, Int.ofNat 1360662332, Int.ofNat 2760019505, Int.negSucc 2245180706, Int.ofNat 36591552,
    Int.ofNat 1000190764, Int.negSucc 597254175, Int.negSucc 175355630, Int.ofNat 378407715, Int.negSucc 58312747, Int.negSucc 145482880, Int.ofNat 58433862, Int.ofNat 36990339,
    Int.negSucc 24638291, Int.negSucc 4293687, Int.ofNat 5417567, Int.negSucc 1371809, Int.ofNat 1063949, Int.ofNat 1194156, Int.negSucc 2056018, Int.negSucc 782997,
    Int.ofNat 1389355, Int.ofNat 614717, Int.negSucc 467279, Int.negSucc 328165, Int.negSucc 131315, Int.negSucc 41134, Int.ofNat 199815, Int.ofNat 156718,
    Int.negSucc 35251, Int.negSucc 37681, Int.negSucc 20777, Int.negSucc 26669, Int.ofNat 388, Int.ofNat 5983, Int.ofNat 1372, Int.ofNat 2539,
    Int.ofNat 803, Int.ofNat 120, Int.ofNat 188, Int.negSucc 3, Int.ofNat 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 22353567905330, Int.negSucc 27292431883499, Int.negSucc 28525775100259, Int.ofNat 117954924575225, Int.negSucc 207043339145336, Int.ofNat 245911282307798, Int.negSucc 210109572542019, Int.ofNat 123733556463789,
    Int.negSucc 37664459560150, Int.negSucc 12035160742647, Int.ofNat 23533243504977, Int.negSucc 15964419349043, Int.ofNat 6740603144308, Int.negSucc 1951947458831, Int.ofNat 434631415376, Int.negSucc 81506096396,
    Int.ofNat 904712150, Int.ofNat 18056098642, Int.negSucc 36584795510, Int.ofNat 42452355001, Int.negSucc 11212231752, Int.negSucc 28297753809, Int.ofNat 34241090872, Int.negSucc 8592848427,
    Int.negSucc 15460780165, Int.ofNat 16734839026, Int.negSucc 2566662763, Int.negSucc 7779883787, Int.ofNat 5998963195, Int.ofNat 673000983, Int.negSucc 3156631285, Int.ofNat 1199858023,
    Int.ofNat 758457120, Int.negSucc 846852857, Int.ofNat 85886653, Int.ofNat 317076738, Int.negSucc 169487834, Int.negSucc 66003557, Int.ofNat 89270122, Int.negSucc 3386319,
    Int.negSucc 30973775, Int.ofNat 9603934, Int.ofNat 7290251, Int.negSucc 4388901, Int.negSucc 437602, Int.ofNat 1036852, Int.negSucc 814622, Int.negSucc 200034,
    Int.ofNat 578713, Int.ofNat 363836, Int.negSucc 17096, Int.negSucc 464531, Int.negSucc 354476, Int.ofNat 241452, Int.ofNat 273795, Int.negSucc 22069,
    Int.negSucc 18658, Int.negSucc 2856, Int.negSucc 54026, Int.negSucc 12255, Int.ofNat 10695, Int.negSucc 1059, Int.ofNat 3627, Int.ofNat 2468,
    Int.negSucc 294, Int.ofNat 549, Int.ofNat 5, Int.negSucc 18, Int.ofNat 41, Int.negSucc 18, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 123065151607940, Int.negSucc 237736407919047, Int.ofNat 203705218772709, Int.negSucc 131895630105134, Int.ofNat 32109604306465, Int.ofNat 59956198721967, Int.negSucc 107632612562432, Int.ofNat 101621038816521,
    Int.negSucc 63533606882773, Int.ofNat 24402723549788, Int.negSucc 1962105778695, Int.negSucc 4302589676584, Int.ofNat 3151948823676, Int.negSucc 1207045658569, Int.ofNat 330612424500, Int.negSucc 101622690135,
    Int.ofNat 41546316310, Int.negSucc 15758930997, Int.negSucc 10333957092, Int.ofNat 39308268950, Int.negSucc 40358673482, Int.ofNat 6846646449, Int.ofNat 25685289286, Int.negSucc 27133150619,
    Int.ofNat 4881890336, Int.ofNat 13569138651, Int.negSucc 12798700037, Int.ofNat 459804318, Int.ofNat 7024970552, Int.negSucc 4109146764, Int.negSucc 1541048214, Int.ofNat 2696503522,
    Int.negSucc 431454296, Int.negSucc 1027339777, Int.ofNat 546068722, Int.ofNat 239755733, Int.negSucc 269975106, Int.negSucc 11284468, Int.ofNat 84434007, Int.negSucc 21383398,
    Int.negSucc 13288117, Int.ofNat 13242656, Int.negSucc 3726782, Int.negSucc 4942237, Int.ofNat 4644342, Int.ofNat 1337553, Int.negSucc 3091706, Int.negSucc 495394,
    Int.ofNat 1885114, Int.ofNat 574707, Int.negSucc 973705, Int.negSucc 557645, Int.ofNat 269813, Int.ofNat 210065, Int.ofNat 25317, Int.ofNat 77697,
    Int.negSucc 6278, Int.negSucc 74163, Int.negSucc 18244, Int.ofNat 779, Int.negSucc 1489, Int.ofNat 5586, Int.ofNat 2802, Int.ofNat 584,
    Int.ofNat 620, Int.ofNat 86, Int.ofNat 24, Int.ofNat 22, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 107346726543781, Int.negSucc 220374087405786, Int.ofNat 229094815337902, Int.negSucc 220513400111083, Int.ofNat 176444872072508, Int.negSucc 98475885278215, Int.ofNat 12772327218435, Int.ofNat 47073246470424,
    Int.negSucc 64969527846439, Int.ofNat 50893185529242, Int.negSucc 27223818175085, Int.ofNat 9976987086924, Int.negSucc 2306091991211, Int.ofNat 256979991540, Int.ofNat 24477199587, Int.negSucc 46096495867,
    Int.ofNat 47109216484, Int.negSucc 41930502457, Int.ofNat 28592397555, Int.ofNat 6205572224, Int.negSucc 39869280792, Int.ofNat 36453591758, Int.negSucc 2299383227, Int.negSucc 23947158536,
    Int.ofNat 20613289888, Int.negSucc 551609263, Int.negSucc 12093942242, Int.ofNat 8415704244, Int.ofNat 1679256445, Int.negSucc 5556610533, Int.ofNat 2023087211, Int.ofNat 1848463423,
    Int.negSucc 1823473317, Int.negSucc 167397962, Int.ofNat 904326856, Int.negSucc 187158791, Int.negSucc 323746301, Int.ofNat 133517450, Int.ofNat 85286118, Int.negSucc 51935983,
    Int.negSucc 13063625, Int.ofNat 11769332, Int.negSucc 1875069, Int.ofNat 1043742, Int.ofNat 2710272, Int.negSucc 3148561, Int.negSucc 1782263, Int.ofNat 2267037,
    Int.ofNat 1130496, Int.negSucc 977425, Int.negSucc 533527, Int.ofNat 109647, Int.negSucc 31048, Int.ofNat 112695, Int.ofNat 222041, Int.negSucc 20427,
    Int.negSucc 79824, Int.negSucc 11246, Int.negSucc 22974, Int.negSucc 6649, Int.ofNat 10976, Int.ofNat 1370, Int.ofNat 1749, Int.ofNat 1564,
    Int.negSucc 275, Int.ofNat 275, Int.ofNat 1, Int.negSucc 20, Int.ofNat 27, Int.negSucc 13, Int.ofNat 6, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74464683224008, Int.ofNat 130825045721056, Int.negSucc 66505427554060, Int.negSucc 49186023222625, Int.ofNat 179772675361490, Int.negSucc 258158320697374, Int.ofNat 242445209572960, Int.negSucc 153468846464747,
    Int.ofNat 52852823992715, Int.ofNat 10160183177790, Int.negSucc 27661833937048, Int.ofNat 20206011753473, Int.negSucc 9075973303099, Int.ofNat 2786365094168, Int.negSucc 626737767816, Int.ofNat 107354195661,
    Int.ofNat 4178539018, Int.negSucc 32482568572, Int.ofNat 47250954678, Int.negSucc 39395572716, Int.negSucc 2135081326, Int.ofNat 40214919984, Int.negSucc 35808052100, Int.ofNat 468221766,
    Int.ofNat 24123655572, Int.negSucc 17751727747, Int.negSucc 2892565135, Int.ofNat 12110496091, Int.negSucc 5166954632, Int.negSucc 3680273993, Int.ofNat 4288648018, Int.negSucc 162933133,
    Int.negSucc 1887286318, Int.ofNat 815828693, Int.ofNat 522315537, Int.negSucc 516769995, Int.negSucc 57429987, Int.ofNat 216335355, Int.negSucc 33071552, Int.negSucc 69532105,
    Int.ofNat 26941078, Int.ofNat 17424515, Int.negSucc 11822909, Int.negSucc 2951737, Int.ofNat 3687206, Int.negSucc 33302, Int.negSucc 1046158, Int.ofNat 151826,
    Int.ofNat 724303, Int.ofNat 316940, Int.negSucc 770001, Int.negSucc 601623, Int.ofNat 520361, Int.ofNat 378789, Int.negSucc 199964, Int.ofNat 7388,
    Int.ofNat 56052, Int.negSucc 110559, Int.negSucc 5083, Int.ofNat 29790, Int.negSucc 14371, Int.ofNat 7707, Int.ofNat 4094, Int.negSucc 2707,
    Int.ofNat 1787, Int.negSucc 361, Int.negSucc 51, Int.ofNat 136, Int.negSucc 83, Int.ofNat 38, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p3 : List (List Int) := [
  [
    Int.negSucc 147219184054426, Int.ofNat 298862937495099, Int.negSucc 301121723497223, Int.ofNat 274955597255908, Int.negSucc 199236857423601, Int.ofNat 81992370191091, Int.ofNat 35758361528786, Int.negSucc 107478190593955,
    Int.ofNat 116265419963406, Int.negSucc 82816309289610, Int.ofNat 41767074405643, Int.negSucc 14614257256808, Int.ofNat 3210231580267, Int.negSucc 282054638069, Int.negSucc 96060400638, Int.ofNat 87866703549,
    Int.negSucc 49823629120, Int.ofNat 16064356339, Int.ofNat 15348197185, Int.negSucc 48349876912, Int.ofNat 50709643867, Int.negSucc 7935190901, Int.negSucc 37081173562, Int.ofNat 37957559144,
    Int.negSucc 2812262267, Int.negSucc 23511034536, Int.ofNat 16909592474, Int.ofNat 4284189714, Int.negSucc 11754266866, Int.ofNat 3163840326, Int.ofNat 4567781236, Int.negSucc 3201270682,
    Int.negSucc 975126204, Int.ofNat 1645451073, Int.negSucc 48265030, Int.negSucc 594379735, Int.ofNat 148634516, Int.ofNat 148583801, Int.negSucc 80889576, Int.negSucc 12274819,
    Int.ofNat 31629492, Int.negSucc 13590355, Int.negSucc 10636006, Int.ofNat 11712198, Int.ofNat 3524828, Int.negSucc 7016957, Int.negSucc 1609439, Int.ofNat 4025084,
    Int.ofNat 1244022, Int.negSucc 2247097, Int.negSucc 926994, Int.ofNat 1042742, Int.ofNat 289684, Int.negSucc 362598, Int.ofNat 193441, Int.ofNat 104952,
    Int.negSucc 198467, Int.negSucc 2565, Int.ofNat 40505, Int.negSucc 27660, Int.ofNat 11167, Int.ofNat 7917, Int.negSucc 4300, Int.ofNat 2314,
    Int.ofNat 9, Int.negSucc 335, Int.ofNat 251, Int.negSucc 83, Int.ofNat 12, Int.ofNat 6, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 61878102216074, Int.negSucc 106480309554198, Int.ofNat 43625308161448, Int.ofNat 72027509424785, Int.negSucc 204867261122860, Int.ofNat 286033846254449, Int.negSucc 270389420077899, Int.ofNat 176994609475682,
    Int.negSucc 68835898576084, Int.negSucc 1676248706298, Int.ofNat 24305050684472, Int.negSucc 19318083513525, Int.ofNat 8978328941566, Int.negSucc 2806230941416, Int.ofNat 613766239376, Int.negSucc 69571001335,
    Int.negSucc 41504845883, Int.ofNat 53731108905, Int.negSucc 42900238227, Int.ofNat 10381406389, Int.ofNat 37086794776, Int.negSucc 55816909491, Int.ofNat 22875469394, Int.ofNat 25322099923,
    Int.negSucc 37899316557, Int.ofNat 9739487758, Int.ofNat 19086115986, Int.negSucc 17183629743, Int.negSucc 2701555264, Int.ofNat 10845971678, Int.negSucc 2712605914, Int.negSucc 4568757280,
    Int.ofNat 2555568664, Int.ofNat 1474253743, Int.negSucc 1338088088, Int.negSucc 389100896, Int.ofNat 514275845, Int.ofNat 86680925, Int.negSucc 145746589, Int.negSucc 14591350,
    Int.ofNat 21231093, Int.negSucc 598739, Int.ofNat 8685832, Int.ofNat 2945128, Int.negSucc 10676444, Int.negSucc 2699977, Int.ofNat 7189860, Int.ofNat 2002624,
    Int.negSucc 3889968, Int.negSucc 1047548, Int.ofNat 1740838, Int.ofNat 33573, Int.negSucc 696120, Int.ofNat 466890, Int.ofNat 268548, Int.negSucc 345517,
    Int.negSucc 27897, Int.ofNat 95477, Int.negSucc 60955, Int.ofNat 3092, Int.ofNat 26917, Int.negSucc 11678, Int.ofNat 2321, Int.ofNat 2772,
    Int.negSucc 2145, Int.ofNat 901, Int.negSucc 117, Int.negSucc 97, Int.ofNat 94, Int.negSucc 49, Int.ofNat 19, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 112814566966546, Int.negSucc 230506327046527, Int.ofNat 237987179036139, Int.negSucc 228511362115539, Int.ofNat 181187365093575, Int.negSucc 94436698529721, Int.negSucc 3582605339605, Int.ofNat 72453268611761,
    Int.negSucc 90993094142443, Int.ofNat 70391423594719, Int.negSucc 38260244684967, Int.ofNat 14741072710035, Int.negSucc 3850119809553, Int.ofNat 588478638346, Int.ofNat 15508977652, Int.negSucc 63425144145,
    Int.ofNat 26712441484, Int.ofNat 11541377169, Int.negSucc 38489863937, Int.ofNat 53179770005, Int.negSucc 35259393951, Int.negSucc 13470594534, Int.ofNat 47712760214, Int.negSucc 32835089473,
    Int.negSucc 9840166954, Int.ofNat 31168095208, Int.negSucc 13897085347, Int.negSucc 12012600627, Int.ofNat 14567920314, Int.ofNat 518480491, Int.negSucc 8199490800, Int.ofNat 2340113214,
    Int.ofNat 3491532108, Int.negSucc 1843517243, Int.negSucc 1280518107, Int.ofNat 934337877, Int.ofNat 437108654, Int.negSucc 368789132, Int.negSucc 145345721, Int.ofNat 115338670,
    Int.ofNat 47313919, Int.negSucc 24482199, Int.negSucc 14417241, Int.negSucc 987944, Int.ofNat 3737391, Int.ofNat 4891206, Int.negSucc 845560, Int.negSucc 3356925,
    Int.ofNat 666061, Int.ofNat 1527269, Int.negSucc 1062681, Int.negSucc 573601, Int.ofNat 983878, Int.ofNat 170571, Int.negSucc 469844, Int.ofNat 61196,
    Int.ofNat 88200, Int.negSucc 106752, Int.ofNat 16938, Int.ofNat 33542, Int.negSucc 16430, Int.ofNat 4396, Int.ofNat 3491, Int.negSucc 2642,
    Int.ofNat 1026, Int.negSucc 50, Int.negSucc 144, Int.ofNat 100, Int.negSucc 37, Int.ofNat 8, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40808867311768, Int.ofNat 70608084292188, Int.negSucc 30021911117810, Int.negSucc 45846449296472, Int.ofNat 134758756774389, Int.negSucc 191606218154055, Int.ofNat 185148536275100, Int.negSucc 125696538761112,
    Int.ofNat 53714419650736, Int.negSucc 4640676897327, Int.negSucc 13042535565703, Int.ofNat 11587977439833, Int.negSucc 5598685221112, Int.ofNat 1780276954329, Int.negSucc 380243808317, Int.ofNat 24680660344,
    Int.ofNat 45288154586, Int.negSucc 43984907080, Int.ofNat 23794624997, Int.ofNat 8043384351, Int.negSucc 40821109638, Int.ofNat 44479968975, Int.negSucc 10041521635, Int.negSucc 28749332089,
    Int.ofNat 33001039179, Int.negSucc 4099569090, Int.negSucc 20367557528, Int.ofNat 14898118785, Int.ofNat 4966168159, Int.negSucc 10967117552, Int.ofNat 1315248585, Int.ofNat 5433178209,
    Int.negSucc 2023156048, Int.negSucc 2241012821, Int.ofNat 1277415360, Int.ofNat 853610580, Int.negSucc 609523164, Int.negSucc 318350250, Int.ofNat 244896341, Int.ofNat 119782023,
    Int.negSucc 85035899, Int.negSucc 45434256, Int.ofNat 25174935, Int.ofNat 17146479, Int.negSucc 6092704, Int.negSucc 6789184, Int.ofNat 1276324, Int.ofNat 3415300,
    Int.negSucc 389310, Int.negSucc 2213635, Int.ofNat 133418, Int.ofNat 1241174, Int.negSucc 39488, Int.negSucc 402233, Int.ofNat 99455, Int.ofNat 48476,
    Int.negSucc 103040, Int.negSucc 2894, Int.ofNat 38130, Int.negSucc 5424, Int.negSucc 4504, Int.ofNat 7389, Int.negSucc 1573, Int.negSucc 973,
    Int.ofNat 1222, Int.negSucc 555, Int.ofNat 101, Int.ofNat 55, Int.negSucc 60, Int.ofNat 33, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 68027206154101, Int.ofNat 138903995015643, Int.negSucc 143016303619488, Int.ofNat 136477614140082, Int.negSucc 106966592412784, Int.ofNat 54128506284607, Int.ofNat 4669333441500, Int.negSucc 45249293592285,
    Int.ofNat 55415581125531, Int.negSucc 42368388141550, Int.ofNat 22814697670970, Int.negSucc 8693433266069, Int.ofNat 2224657879160, Int.negSucc 317061086725, Int.negSucc 21104324660, Int.ofNat 37435322379,
    Int.negSucc 7697064292, Int.negSucc 19181054958, Int.ofNat 34173687198, Int.negSucc 36723242053, Int.ofNat 17729528807, Int.ofNat 16658623391, Int.negSucc 36236087422, Int.ofNat 21603169001,
    Int.ofNat 9862180404, Int.negSucc 23965049920, Int.ofNat 10087275409, Int.ofNat 9395953060, Int.negSucc 11311637225, Int.negSucc 213108768, Int.ofNat 6280870247, Int.negSucc 1897145705,
    Int.negSucc 2611822762, Int.ofNat 1437707086, Int.ofNat 970587831, Int.negSucc 765437935, Int.negSucc 361829430, Int.ofNat 355330227, Int.ofNat 144745639, Int.negSucc 152383417,
    Int.negSucc 62933330, Int.ofNat 61908969, Int.ofNat 28763550, Int.negSucc 24671474, Int.negSucc 13552497, Int.ofNat 10110377, Int.ofNat 6762524, Int.negSucc 4267014,
    Int.negSucc 3422672, Int.ofNat 1673988, Int.ofNat 1338036, Int.negSucc 603926, Int.negSucc 192012, Int.ofNat 275895, Int.negSucc 73621, Int.negSucc 124175,
    Int.ofNat 17881, Int.ofNat 25292, Int.negSucc 2615, Int.negSucc 1089, Int.ofNat 6165, Int.negSucc 536, Int.negSucc 1132, Int.ofNat 1074,
    Int.negSucc 342, Int.negSucc 12, Int.ofNat 83, Int.negSucc 49, Int.ofNat 16, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16884977085526, Int.negSucc 27580170258550, Int.ofNat 5123668835621, Int.ofNat 35970010366710, Int.negSucc 82611865793013, Int.ofNat 109923518531809, Int.negSucc 101938189165510, Int.ofNat 66098802306390,
    Int.negSucc 25604890647191, Int.negSucc 534581814608, Int.ofNat 8870891094422, Int.negSucc 7038143514456, Int.ofNat 3256097347961, Int.negSucc 1003534354253, Int.ofNat 202817250567, Int.negSucc 5082120007,
    Int.negSucc 29978217018, Int.ofNat 24400868787, Int.negSucc 8646101761, Int.negSucc 11361571635, Int.ofNat 28206038371, Int.negSucc 26233251509, Int.ofNat 3386311401, Int.ofNat 19833824807,
    Int.negSucc 21395072347, Int.ofNat 2908486352, Int.ofNat 12943537671, Int.negSucc 10529125324, Int.negSucc 1847619770, Int.ofNat 6927185515, Int.negSucc 1946392505, Int.negSucc 2688137330,
    Int.ofNat 1689472570, Int.ofNat 746346161, Int.negSucc 866967779, Int.negSucc 178700172, Int.ofNat 390471970, Int.ofNat 54430659, Int.negSucc 176268926, Int.negSucc 27682796,
    Int.ofNat 80954574, Int.ofNat 17338557, Int.negSucc 37429012, Int.negSucc 10406810, Int.ofNat 17308480, Int.ofNat 5573150, Int.negSucc 7677095, Int.negSucc 2289075,
    Int.ofNat 2969304, Int.ofNat 201649, Int.negSucc 923727, Int.ofNat 563029, Int.ofNat 203268, Int.negSucc 345483, Int.ofNat 40580, Int.ofNat 19406,
    Int.negSucc 64240, Int.ofNat 46417, Int.ofNat 3668, Int.negSucc 12188, Int.ofNat 11957, Int.negSucc 3469, Int.negSucc 900, Int.ofNat 1799,
    Int.negSucc 1056, Int.ofNat 338, Int.negSucc 2, Int.negSucc 69, Int.ofNat 51, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 39520068299655, Int.negSucc 79780211242539, Int.ofNat 78717502318428, Int.negSucc 68543627900614, Int.ofNat 44530220631441, Int.negSucc 10817980964601, Int.negSucc 20136043737844, Int.ofNat 36241139622793,
    Int.negSucc 34811677339774, Int.ofNat 23119165183150, Int.negSucc 10944221144433, Int.ofNat 3517735812552, Int.negSucc 633752018029, Int.negSucc 10477334834, Int.ofNat 49180093484, Int.negSucc 21483039173,
    Int.negSucc 949259674, Int.ofNat 14865669824, Int.negSucc 20467835726, Int.ofNat 18789924649, Int.negSucc 6377781912, Int.negSucc 12001041610, Int.ofNat 20985235548, Int.negSucc 11901270974,
    Int.negSucc 5653707686, Int.ofNat 13985541857, Int.negSucc 7308911878, Int.negSucc 3810594300, Int.ofNat 6975516565, Int.negSucc 1966481250, Int.negSucc 2550374412, Int.ofNat 2191420085,
    Int.ofNat 135823622, Int.negSucc 1036861235, Int.ofNat 347729793, Int.ofNat 350348263, Int.negSucc 229587180, Int.negSucc 117096436, Int.ofNat 96520977, Int.ofNat 50972922,
    Int.negSucc 33168543, Int.negSucc 26668371, Int.ofNat 10064170, Int.ofNat 13789248, Int.negSucc 3186791, Int.negSucc 6211064, Int.ofNat 1960395, Int.ofNat 2073793,
    Int.negSucc 2004067, Int.negSucc 305789, Int.ofNat 1514309, Int.negSucc 220644, Int.negSucc 567800, Int.ofNat 297097, Int.negSucc 12490, Int.negSucc 164884,
    Int.ofNat 91790, Int.ofNat 15269, Int.negSucc 28779, Int.ofNat 18539, Int.negSucc 1521, Int.negSucc 3467, Int.ofNat 2739, Int.negSucc 916,
    Int.ofNat 22, Int.ofNat 166, Int.negSucc 106, Int.ofNat 37, Int.negSucc 6, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3578137655448, Int.ofNat 3589100585346, Int.ofNat 8924536743604, Int.negSucc 30721605332264, Int.ofNat 53489988315947, Int.negSucc 63485823608536, Int.ofNat 53603742163421, Int.negSucc 30314593919176,
    Int.ofNat 7534160573934, Int.ofNat 5101143694828, Int.negSucc 7434792682804, Int.ofNat 4854588964565, Int.negSucc 2054549776322, Int.ofNat 595901603016, Int.negSucc 113402026360, Int.ofNat 2292631183,
    Int.ofNat 14179098125, Int.negSucc 9443929024, Int.ofNat 872471789, Int.ofNat 8544493407, Int.negSucc 15173277541, Int.ofNat 12373707567, Int.negSucc 379225923, Int.negSucc 10958883994,
    Int.ofNat 11711056054, Int.negSucc 2631449608, Int.negSucc 6215577146, Int.ofNat 6870414138, Int.negSucc 1217812477, Int.negSucc 3207973127, Int.ofNat 2845074384, Int.negSucc 120537597,
    Int.negSucc 1505689122, Int.ofNat 949562302, Int.ofNat 365076004, Int.negSucc 650912855, Int.ofNat 20719157, Int.ofNat 297286279, Int.negSucc 59212813, Int.negSucc 117117869,
    Int.ofNat 31928855, Int.ofNat 46333319, Int.negSucc 13545731, Int.negSucc 20086368, Int.ofNat 6372924, Int.ofNat 10066544, Int.negSucc 3809959, Int.negSucc 5652751,
    Int.ofNat 2447603, Int.ofNat 2798544, Int.negSucc 1510794, Int.negSucc 782380, Int.ofNat 884527, Int.negSucc 93200, Int.negSucc 383453, Int.ofNat 179248,
    Int.ofNat 58600, Int.negSucc 75984, Int.ofNat 28204, Int.ofNat 10702, Int.negSucc 13229, Int.ofNat 5055, Int.ofNat 443, Int.negSucc 1507,
    Int.ofNat 888, Int.negSucc 259, Int.negSucc 7, Int.ofNat 55, Int.negSucc 37, Int.ofNat 16, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p4 : List (List Int) := [
  [
    Int.negSucc 22521585585220, Int.ofNat 44833263566945, Int.negSucc 41850992337413, Int.ofNat 31660318038852, Int.negSucc 13212690961923, Int.negSucc 8158561317812, Int.ofNat 23695419137860, Int.negSucc 27791224632845,
    Int.ofNat 21906938597139, Int.negSucc 12333772262379, Int.ofNat 4748215132300, Int.negSucc 992836787740, Int.negSucc 76432400483, Int.ofNat 133899531242, Int.negSucc 50870858730, Int.ofNat 11600802708,
    Int.ofNat 3005348544, Int.negSucc 8524418668, Int.ofNat 9465253250, Int.negSucc 7281606753, Int.ofNat 891540129, Int.ofNat 7154241351, Int.negSucc 10356479887, Int.ofNat 5562698596,
    Int.ofNat 2725405696, Int.negSucc 7221042946, Int.ofNat 5008548780, Int.ofNat 550538240, Int.negSucc 3947304424, Int.ofNat 3034465419, Int.ofNat 163139697, Int.negSucc 2229444794,
    Int.ofNat 1431241373, Int.ofNat 605029153, Int.negSucc 1174894912, Int.ofNat 146825060, Int.ofNat 577196375, Int.negSucc 239249817, Int.negSucc 223997563, Int.ofNat 149164867,
    Int.ofNat 83646233, Int.negSucc 72935089, Int.negSucc 35151719, Int.ofNat 33926380, Int.ofNat 16921345, Int.negSucc 16218923, Int.negSucc 8302241, Int.ofNat 7821087,
    Int.ofNat 3236457, Int.negSucc 3666279, Int.negSucc 457851, Int.ofNat 1620395, Int.negSucc 388654, Int.negSucc 548999, Int.ofNat 292286, Int.ofNat 63593,
    Int.negSucc 101542, Int.ofNat 34796, Int.ofNat 16211, Int.negSucc 15030, Int.ofNat 3506, Int.ofNat 1867, Int.negSucc 1700, Int.ofNat 516,
    Int.ofNat 66, Int.negSucc 136, Int.ofNat 65, Int.negSucc 14, Int.negSucc 2, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 822892407537, Int.ofNat 3637635565068, Int.negSucc 10387937450570, Int.ofNat 21529335435625, Int.negSucc 32039112430434, Int.ofNat 34617195559854, Int.negSucc 26449673425702, Int.ofNat 12282462077287,
    Int.negSucc 96895701902, Int.negSucc 5497755821693, Int.ofNat 5404726215366, Int.negSucc 3130277848820, Int.ofNat 1237128716643, Int.negSucc 341003090907, Int.ofNat 62445914110, Int.negSucc 2472981739,
    Int.negSucc 4841113808, Int.ofNat 2048850031, Int.ofNat 1624654891, Int.negSucc 5079522492, Int.ofNat 6855694871, Int.negSucc 4707525494, Int.negSucc 847024017, Int.ofNat 5539923861,
    Int.negSucc 5767853279, Int.ofNat 1842520141, Int.ofNat 2759919487, Int.negSucc 4245993010, Int.ofNat 2079645797, Int.ofNat 1256271686, Int.negSucc 2780404979, Int.ofNat 1273608153,
    Int.ofNat 1137448076, Int.negSucc 1545229666, Int.ofNat 109172236, Int.ofNat 875298714, Int.negSucc 426869809, Int.negSucc 337337917, Int.ofNat 320202202, Int.ofNat 104923752,
    Int.negSucc 170604345, Int.negSucc 33998216, Int.ofNat 79627770, Int.ofNat 14457229, Int.negSucc 35674311, Int.negSucc 6599434, Int.ofNat 15547887, Int.ofNat 1791661,
    Int.negSucc 6423406, Int.ofNat 577309, Int.ofNat 2404752, Int.negSucc 859592, Int.negSucc 676107, Int.ofNat 406997, Int.ofNat 67721, Int.negSucc 119118,
    Int.ofNat 26638, Int.ofNat 29293, Int.negSucc 13678, Int.negSucc 3654, Int.ofNat 6081, Int.negSucc 1961, Int.negSucc 644, Int.ofNat 972,
    Int.negSucc 485, Int.ofNat 105, Int.ofNat 30, Int.negSucc 42, Int.ofNat 24, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11521181044827, Int.negSucc 22644508572917, Int.ofNat 20032627892454, Int.negSucc 12825820980677, Int.ofNat 1248678768715, Int.ofNat 10620031734341, Int.negSucc 17567197811401, Int.ofNat 17334477739493,
    Int.negSucc 12037032385441, Int.ofNat 5854613186669, Int.negSucc 1715948380191, Int.ofNat 34523999168, Int.ofNat 241281344520, Int.negSucc 126865830165, Int.ofNat 36290079517, Int.negSucc 5754413430,
    Int.negSucc 2349335350, Int.ofNat 3937355849, Int.negSucc 3475965876, Int.ofNat 1905286421, Int.ofNat 879991500, Int.negSucc 3843182747, Int.ofNat 4550896983, Int.negSucc 2107989013,
    Int.negSucc 1414935769, Int.ofNat 3616733934, Int.negSucc 3009672376, Int.ofNat 288433265, Int.ofNat 2211488660, Int.negSucc 2624541277, Int.ofNat 550414212, Int.ofNat 1748844157,
    Int.negSucc 1622426703, Int.negSucc 192383235, Int.ofNat 1161718825, Int.negSucc 507499694, Int.negSucc 479363038, Int.ofNat 500358174, Int.ofNat 117803961, Int.negSucc 298226502,
    Int.negSucc 8503973, Int.ofNat 142320577, Int.negSucc 7098075, Int.negSucc 60687097, Int.ofNat 5309390, Int.ofNat 24041530, Int.negSucc 4058414, Int.negSucc 8702696,
    Int.ofNat 3188717, Int.ofNat 2653176, Int.negSucc 1747246, Int.negSucc 473851, Int.ofNat 555037, Int.negSucc 65560, Int.negSucc 90052, Int.ofNat 45427,
    Int.ofNat 10083, Int.negSucc 2182, Int.negSucc 5018, Int.ofNat 2529, Int.ofNat 1275, Int.negSucc 1758, Int.ofNat 743, Int.ofNat 12,
    Int.negSucc 192, Int.ofNat 122, Int.negSucc 39, Int.ofNat 2, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1612399361939, Int.negSucc 4182748058027, Int.ofNat 7285399501690, Int.negSucc 12055155852071, Int.ofNat 15939213295592, Int.negSucc 15712875695177, Int.ofNat 10634212199937, Int.negSucc 3473240207348,
    Int.negSucc 1944345741343, Int.ofNat 3843140859283, Int.negSucc 3123155924256, Int.ofNat 1659490121827, Int.negSucc 618398496732, Int.ofNat 162277745752, Int.negSucc 28622078662, Int.ofNat 1627558524,
    Int.ofNat 984117516, Int.ofNat 319512414, Int.negSucc 1585561564, Int.ofNat 2524374354, Int.negSucc 2609252542, Int.ofNat 1328953080, Int.ofNat 1039713574, Int.negSucc 2662403523,
    Int.ofNat 2578866446, Int.negSucc 921429602, Int.negSucc 1362680930, Int.ofNat 2417591462, Int.negSucc 1567694855, Int.negSucc 530175307, Int.ofNat 2018150114, Int.negSucc 1194544541,
    Int.negSucc 684350008, Int.ofNat 1280916756, Int.negSucc 382877058, Int.negSucc 633349631, Int.ofNat 617680638, Int.ofNat 143972268, Int.negSucc 434504772, Int.ofNat 32323587,
    Int.ofNat 219924241, Int.negSucc 49885489, Int.negSucc 91032042, Int.ofNat 31118915, Int.ofNat 32199679, Int.negSucc 16212576, Int.negSucc 9441971, Int.ofNat 7862123,
    Int.ofNat 1813320, Int.negSucc 3021717, Int.ofNat 212002, Int.ofNat 656164, Int.negSucc 327938, Int.ofNat 5399, Int.ofNat 67305, Int.negSucc 29750,
    Int.ofNat 21500, Int.negSucc 7463, Int.negSucc 4139, Int.ofNat 6898, Int.negSucc 3546, Int.ofNat 325, Int.ofNat 797, Int.negSucc 634,
    Int.ofNat 248, Int.negSucc 33, Int.negSucc 26, Int.ofNat 24, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4960029199358, Int.ofNat 9594911437807, Int.negSucc 7915601643717, Int.ofNat 3837375887617, Int.ofNat 2131427231341, Int.negSucc 7573127888557, Int.ofNat 9943110769066, Int.negSucc 8644110423045,
    Int.ofNat 5284259088901, Int.negSucc 2095018178362, Int.ofNat 287348593112, Int.ofNat 255259615662, Int.negSucc 213252195849, Int.ofNat 85232244184, Int.negSucc 21149664124, Int.ofNat 2705361988,
    Int.ofNat 1202892281, Int.negSucc 1428099461, Int.ofNat 934100395, Int.negSucc 75884777, Int.negSucc 942550859, Int.ofNat 1832021961, Int.negSucc 1749650514, Int.ofNat 546542857,
    Int.ofNat 819149435, Int.negSucc 1774926179, Int.ofNat 1528109211, Int.negSucc 175517762, Int.negSucc 1228839227, Int.ofNat 1668513830, Int.negSucc 457775716, Int.negSucc 1107388427,
    Int.ofNat 1158871041, Int.negSucc 56397577, Int.negSucc 772742867, Int.ofNat 597927581, Int.ofNat 216446890, Int.negSucc 537740432, Int.ofNat 57998860, Int.ofNat 302125767,
    Int.negSucc 102949528, Int.negSucc 125860086, Int.ofNat 70169343, Int.ofNat 39614354, Int.negSucc 36021359, Int.negSucc 7853883, Int.ofNat 15410720, Int.negSucc 715998,
    Int.negSucc 4956750, Int.ofNat 1678987, Int.ofNat 778869, Int.negSucc 848517, Int.ofNat 159303, Int.ofNat 153631, Int.negSucc 108175, Int.ofNat 36105,
    Int.ofNat 8988, Int.negSucc 16811, Int.ofNat 8661, Int.negSucc 605, Int.negSucc 1958, Int.ofNat 1351, Int.negSucc 333, Int.negSucc 113,
    Int.ofNat 144, Int.negSucc 67, Int.ofNat 13, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1350971723624, Int.ofNat 3063073417129, Int.negSucc 4126341480142, Int.ofNat 5507079305635, Int.negSucc 6186793851738, Int.ofNat 5185989570905, Int.negSucc 2626691726639, Int.negSucc 186682327860,
    Int.ofNat 1883515469867, Int.negSucc 2095736619274, Int.ofNat 1432595490952, Int.negSucc 685249441068, Int.ofNat 234026170469, Int.negSucc 56312295080, Int.ofNat 9084048710, Int.negSucc 531443272,
    Int.ofNat 88592109, Int.negSucc 573817995, Int.ofNat 893134709, Int.negSucc 1017962979, Int.ofNat 769947024, Int.negSucc 151304892, Int.negSucc 761803991, Int.ofNat 1180894138,
    Int.negSucc 1011915418, Int.ofNat 299185044, Int.ofNat 758159949, Int.negSucc 1236741140, Int.ofNat 827207520, Int.ofNat 296563873, Int.negSucc 1191358879, Int.ofNat 746808432,
    Int.ofNat 340097480, Int.negSucc 796601399, Int.ofNat 415319572, Int.ofNat 320175297, Int.negSucc 562745722, Int.ofNat 41508182, Int.ofNat 372026305, Int.negSucc 144938197,
    Int.negSucc 164406736, Int.ofNat 114440198, Int.ofNat 48042307, Int.negSucc 61898581, Int.negSucc 4631267, Int.ofNat 25772176, Int.negSucc 4882140, Int.negSucc 7562443,
    Int.ofNat 3949693, Int.ofNat 889549, Int.negSucc 1602583, Int.ofNat 383518, Int.ofNat 272434, Int.negSucc 210779, Int.ofNat 51435, Int.ofNat 29582,
    Int.negSucc 29974, Int.ofNat 9374, Int.ofNat 2640, Int.negSucc 3859, Int.ofNat 1546, Int.ofNat 54, Int.negSucc 405, Int.ofNat 242,
    Int.negSucc 67, Int.negSucc 5, Int.ofNat 16, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1707235715660, Int.negSucc 3206985378504, Int.ofNat 2300022774697, Int.negSucc 350457782483, Int.negSucc 2207832955592, Int.ofNat 4173820035093, Int.negSucc 4547553198033, Int.ofNat 3388250040563,
    Int.negSucc 1658538989572, Int.ofNat 339291792002, Int.ofNat 225357953256, Int.negSucc 265434669573, Int.ofNat 141559357588, Int.negSucc 47781058836, Int.ofNat 10671404210, Int.negSucc 1230319312,
    Int.negSucc 420354303, Int.ofNat 340202632, Int.negSucc 93415288, Int.negSucc 274997859, Int.ofNat 559045315, Int.negSucc 737600279, Int.ofNat 540246342, Int.ofNat 1048744,
    Int.negSucc 470316892, Int.ofNat 821963271, Int.negSucc 643159530, Int.negSucc 18919618, Int.ofNat 659558839, Int.negSucc 863801878, Int.ofNat 224194034, Int.ofNat 602917384,
    Int.negSucc 660967367, Int.ofNat 128937788, Int.ofNat 412594201, Int.negSucc 484008948, Int.negSucc 27387381, Int.ofNat 406516371, Int.negSucc 152320886, Int.negSucc 201492540,
    Int.ofNat 150271333, Int.ofNat 59074623, Int.negSucc 89383035, Int.negSucc 1325411, Int.ofNat 38175856, Int.negSucc 10126313, Int.negSucc 10884198, Int.ofNat 6915639,
    Int.ofNat 1081472, Int.negSucc 2594422, Int.ofNat 627006, Int.ofNat 448762, Int.negSucc 319383, Int.ofNat 44758, Int.ofNat 56759, Int.negSucc 33812,
    Int.ofNat 1862, Int.ofNat 6681, Int.negSucc 2884, Int.negSucc 536, Int.ofNat 1064, Int.negSucc 423, Int.negSucc 46, Int.ofNat 144,
    Int.negSucc 86, Int.ofNat 26, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 872966238941, Int.negSucc 1833014118002, Int.ofNat 2008145147532, Int.negSucc 2027257232634, Int.ofNat 1614029408276, Int.negSucc 718144148580, Int.negSucc 339778876902, Int.ofNat 1074518637045,
    Int.negSucc 1225377495319, Int.ofNat 923628148840, Int.negSucc 500014373496, Int.ofNat 194632183522, Int.negSucc 52305023069, Int.ofNat 8805185959, Int.negSucc 662812315, Int.negSucc 82579977,
    Int.negSucc 190865653, Int.ofNat 324140895, Int.negSucc 350792961, Int.ofNat 299802371, Int.negSucc 113495287, Int.negSucc 126593138, Int.ofNat 424317097, Int.negSucc 461078418,
    Int.ofNat 323500444, Int.negSucc 16401977, Int.negSucc 425946247, Int.ofNat 565948471, Int.negSucc 334600864, Int.negSucc 195421432, Int.ofNat 610373086, Int.negSucc 379148187,
    Int.negSucc 147952276, Int.ofNat 424713751, Int.negSucc 313948855, Int.negSucc 120329225, Int.ofNat 386569707, Int.negSucc 116526482, Int.negSucc 228387797, Int.ofNat 164567285,
    Int.ofNat 73386950, Int.negSucc 111987217, Int.negSucc 205647, Int.ofNat 50725523, Int.negSucc 15186877, Int.negSucc 14584058, Int.ofNat 10104109, Int.ofNat 1331342,
    Int.negSucc 3659733, Int.ofNat 873597, Int.ofNat 617643, Int.negSucc 411395, Int.ofNat 40553, Int.ofNat 69419, Int.negSucc 30383, Int.negSucc 2601,
    Int.ofNat 5643, Int.negSucc 91, Int.negSucc 1787, Int.ofNat 870, Int.ofNat 88, Int.negSucc 313, Int.ofNat 180, Int.negSucc 43,
    Int.negSucc 9, Int.ofNat 14, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 403290105580, Int.ofNat 695625570621, Int.negSucc 276720670683, Int.negSucc 505576674420, Int.ofNat 1380872008510, Int.negSucc 1849903147912, Int.ofNat 1627581220535, Int.negSucc 912916796347,
    Int.ofNat 183513070195, Int.ofNat 219422096655, Int.negSucc 281064522802, Int.ofNat 180620737999, Int.negSucc 76954869442, Int.ofNat 22721387635, Int.negSucc 4615145050, Int.ofNat 517754014,
    Int.ofNat 70246704, Int.ofNat 11032184, Int.negSucc 86520681, Int.ofNat 205905584, Int.negSucc 242143402, Int.ofNat 230529952, Int.negSucc 96494546, Int.negSucc 115964263,
    Int.ofNat 248975049, Int.negSucc 348287795, Int.ofNat 216050211, Int.ofNat 92040594, Int.negSucc 337593628, Int.ofNat 387309175, Int.negSucc 75227106, Int.negSucc 297772079,
    Int.ofNat 334572491, Int.negSucc 110515175, Int.negSucc 194214968, Int.ofNat 310200050, Int.negSucc 46926561, Int.negSucc 235122409, Int.ofNat 149924565, Int.ofNat 88869871,
    Int.negSucc 123353960, Int.negSucc 2677902, Int.ofNat 61030459, Int.negSucc 18874493, Int.negSucc 18143670, Int.ofNat 13033924, Int.ofNat 1590198, Int.negSucc 4654473,
    Int.ofNat 1104871, Int.ofNat 743322, Int.negSucc 469183, Int.ofNat 42697, Int.ofNat 59646, Int.negSucc 16644, Int.negSucc 3039, Int.negSucc 2177,
    Int.ofNat 5304, Int.negSucc 2181, Int.negSucc 780, Int.ofNat 1291, Int.negSucc 610, Int.ofNat 40, Int.ofNat 130, Int.negSucc 96,
    Int.ofNat 35, Int.negSucc 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 469126300256, Int.ofNat 931137986320, Int.negSucc 837209598108, Int.ofNat 529692288944, Int.negSucc 4616235038, Int.negSucc 550698223141, Int.ofNat 882726495619, Int.negSucc 872634235564,
    Int.ofNat 613809820916, Int.negSucc 306594115036, Int.ofNat 96379847450, Int.negSucc 7364432274, Int.negSucc 9938727458, Int.ofNat 5757792523, Int.negSucc 1632179374, Int.ofNat 248566116,
    Int.ofNat 98452819, Int.negSucc 114907138, Int.ofNat 84573680, Int.negSucc 34207090, Int.negSucc 54632898, Int.ofNat 123870137, Int.negSucc 193851826, Int.ofNat 149906933,
    Int.negSucc 66831843, Int.negSucc 62877839, Int.ofNat 226585542, Int.negSucc 234632738, Int.ofNat 102809982, Int.ofNat 125988329, Int.negSucc 286207410, Int.ofNat 172758403,
    Int.ofNat 58271155, Int.negSucc 209888701, Int.ofNat 193916235, Int.ofNat 29480106, Int.negSucc 214547928, Int.ofNat 109705243, Int.ofNat 101206841, Int.negSucc 120092839,
    Int.negSucc 8988555, Int.ofNat 67082932, Int.negSucc 20214455, Int.negSucc 21018319, Int.ofNat 15226697, Int.ofNat 1740803, Int.negSucc 5405084, Int.ofNat 1358996,
    Int.ofNat 746840, Int.negSucc 498341, Int.ofNat 92427, Int.ofNat 16477, Int.negSucc 8987, Int.ofNat 13328, Int.negSucc 15394, Int.ofNat 6628,
    Int.ofNat 1712, Int.negSucc 3319, Int.ofNat 1455, Int.ofNat 77, Int.negSucc 420, Int.ofNat 222, Int.negSucc 30, Int.negSucc 32,
    Int.ofNat 27, Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2963085008, Int.ofNat 55835317519, Int.negSucc 215381276610, Int.ofNat 454818726212, Int.negSucc 639340924648, Int.ofNat 610072457063, Int.negSucc 346332705344, Int.ofNat 4153893427,
    Int.ofNat 224630904429, Int.negSucc 268566564478, Int.ofNat 191928828831, Int.negSucc 95737599373, Int.ofNat 34329339747, Int.negSucc 8796575572, Int.ofNat 1583171159, Int.negSucc 178250770,
    Int.ofNat 30267514, Int.negSucc 71398242, Int.ofNat 75940292, Int.negSucc 99249800, Int.ofNat 77032247, Int.negSucc 40037305, Int.negSucc 26322377, Int.ofNat 96421468,
    Int.negSucc 120926500, Int.ofNat 134433955, Int.negSucc 49469883, Int.negSucc 85629111, Int.ofNat 166345796, Int.negSucc 159071142, Int.ofNat 14472501, Int.ofNat 138515480,
    Int.negSucc 161647010, Int.ofNat 73102216, Int.ofNat 84166054, Int.negSucc 168508023, Int.ofNat 55614087, Int.ofNat 105779246, Int.negSucc 102398368, Int.negSucc 18004054,
    Int.ofNat 67671247, Int.negSucc 18828274, Int.negSucc 22847359, Int.ofNat 16477837, Int.ofNat 1709021, Int.negSucc 5903160, Int.ofNat 1701697, Int.ofNat 627894,
    Int.negSucc 542307, Int.ofNat 204108, Int.negSucc 45129, Int.negSucc 18579, Int.ofNat 44095, Int.negSucc 28586, Int.ofNat 2835, Int.ofNat 7991,
    Int.negSucc 5306, Int.ofNat 551, Int.ofNat 1177, Int.negSucc 797, Int.ofNat 147, Int.ofNat 113, Int.negSucc 107, Int.ofNat 43,
    Int.negSucc 6, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 218313566057, Int.negSucc 410517858080, Int.ofNat 288440332195, Int.negSucc 15945040943, Int.negSucc 346078348344, Int.ofNat 622394216300, Int.negSucc 667261517838, Int.ofNat 491051191721,
    Int.negSucc 235747748077, Int.ofNat 43897689910, Int.ofNat 36385899928, Int.negSucc 40430394184, Int.ofNat 21322530768, Int.negSucc 7197844069, Int.ofNat 1612754619, Int.negSucc 216852143,
    Int.negSucc 27880438, Int.ofNat 18021660, Int.ofNat 6396590, Int.negSucc 32072091, Int.ofNat 64422747, Int.negSucc 73093875, Int.ofNat 75601230, Int.negSucc 35433191,
    Int.negSucc 7042433, Int.ofNat 61537453, Int.negSucc 114297618, Int.ofNat 91022012, Int.negSucc 20188229, Int.negSucc 74796275, Int.ofNat 128781320, Int.negSucc 77613083,
    Int.negSucc 19267296, Int.ofNat 100040218, Int.negSucc 106095959, Int.ofNat 3694386, Int.ofNat 98755934, Int.negSucc 74291623, Int.negSucc 27372343, Int.ofNat 62751420,
    Int.negSucc 14826784, Int.negSucc 23639711, Int.ofNat 16690467, Int.ofNat 1611352, Int.negSucc 6219302, Int.ofNat 2143841, Int.ofNat 432922, Int.negSucc 651905,
    Int.ofNat 386627, Int.negSucc 101841, Int.negSucc 64604, Int.ofNat 88495, Int.negSucc 31977, Int.negSucc 11233, Int.ofNat 15196, Int.negSucc 3591,
    Int.negSucc 2801, Int.ofNat 2345, Int.negSucc 334, Int.negSucc 505, Int.ofNat 385, Int.negSucc 98, Int.negSucc 35, Int.ofNat 46,
    Int.negSucc 22, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 82013493368, Int.negSucc 182700534092, Int.ofNat 226805064624, Int.negSucc 256431569178, Int.ofNat 216043253694, Int.negSucc 83316172985, Int.negSucc 92580899038, Int.ofNat 221230061942,
    Int.negSucc 246857064891, Int.ofNat 187628147643, Int.negSucc 103878410139, Int.ofNat 42062526450, Int.negSucc 12158436811, Int.ofNat 2397172769, Int.negSucc 306118695, Int.ofNat 32456042,
    Int.negSucc 37232527, Int.ofNat 53489362, Int.negSucc 40083283, Int.ofNat 36972125, Int.negSucc 12916672, Int.negSucc 12521765, Int.ofNat 40521975, Int.negSucc 58314064,
    Int.ofNat 55944295, Int.negSucc 48840189, Int.negSucc 355036, Int.ofNat 57233384, Int.negSucc 81108164, Int.ofNat 64291493, Int.ofNat 707163, Int.negSucc 61371772,
    Int.ofNat 78321220, Int.negSucc 44170655, Int.negSucc 31907180, Int.ofNat 80277120, Int.negSucc 42183660, Int.negSucc 34499420, Int.ofNat 53017082, Int.negSucc 8720596,
    Int.negSucc 23441788, Int.ofNat 15785845, Int.ofNat 1661621, Int.negSucc 6463018, Int.ofNat 2617741, Int.ofNat 292142, Int.negSucc 873007, Int.ofNat 594025,
    Int.negSucc 107159, Int.negSucc 146920, Int.ofNat 125662, Int.negSucc 17133, Int.negSucc 29942, Int.ofNat 17198, Int.ofNat 2223, Int.negSucc 6129,
    Int.ofNat 1995, Int.ofNat 930, Int.negSucc 1091, Int.ofNat 351, Int.ofNat 81, Int.negSucc 134, Int.ofNat 63, Int.negSucc 10,
    Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 94134115797, Int.ofNat 165687450059, Int.negSucc 74984185392, Int.negSucc 103290953377, Int.ofNat 311048540707, Int.negSucc 431102181828, Int.ofNat 390939262872, Int.negSucc 230581109012,
    Int.ofNat 59433862499, Int.ofNat 40103755109, Int.negSucc 60278755218, Int.ofNat 40474450360, Int.negSucc 17708824335, Int.ofNat 5357317142, Int.negSucc 1116450808, Int.ofNat 147601829,
    Int.negSucc 1103166, Int.ofNat 11521808, Int.negSucc 23349513, Int.ofNat 33702971, Int.negSucc 42505029, Int.ofNat 36351994, Int.negSucc 26312404, Int.ofNat 2045878,
    Int.ofNat 17662721, Int.negSucc 42063699, Int.ofNat 56573303, Int.negSucc 35823251, Int.negSucc 313330, Int.ofNat 40519375, Int.negSucc 57567125, Int.ofNat 37999994,
    Int.ofNat 2547508, Int.negSucc 45195640, Int.ofNat 53629557, Int.negSucc 12899149, Int.negSucc 36737975, Int.ofNat 39829062, Int.negSucc 1684542, Int.negSucc 22213507,
    Int.ofNat 13715628, Int.ofNat 2090382, Int.negSucc 6629278, Int.ofNat 2922914, Int.ofNat 321289, Int.negSucc 1169942, Int.ofNat 755536, Int.negSucc 37971,
    Int.negSucc 250568, Int.ofNat 138662, Int.ofNat 19801, Int.negSucc 48964, Int.ofNat 9841, Int.ofNat 12994, Int.negSucc 8308, Int.negSucc 950,
    Int.ofNat 3292, Int.negSucc 1416, Int.negSucc 224, Int.ofNat 536, Int.negSucc 256, Int.ofNat 17, Int.ofNat 52, Int.negSucc 38,
    Int.ofNat 13, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 70716274200, Int.ofNat 147338597698, Int.negSucc 151114691540, Int.ofNat 121679554555, Int.negSucc 39024474389, Int.negSucc 78967423736, Int.ofNat 180123813944, Int.negSucc 216639926252,
    Int.ofNat 182879329352, Int.negSucc 114144889804, Int.ofNat 52306175512, Int.negSucc 16670635061, Int.ofNat 3159443412, Int.negSucc 116434672, Int.negSucc 101135978, Int.ofNat 16177273,
    Int.ofNat 24625037, Int.negSucc 30349095, Int.ofNat 17586764, Int.negSucc 11200680, Int.negSucc 4577534, Int.ofNat 17997501, Int.negSucc 29478331, Int.ofNat 31407572,
    Int.negSucc 26680705, Int.ofNat 18705385, Int.ofNat 8113455, Int.negSucc 32394156, Int.ofNat 40397992, Int.negSucc 27948307, Int.ofNat 60915, Int.ofNat 24953578,
    Int.negSucc 38049908, Int.ofNat 25988905, Int.ofNat 7553545, Int.negSucc 33249681, Int.ofNat 25371703, Int.ofNat 4846403, Int.negSucc 19780581, Int.ofNat 10524882,
    Int.ofNat 2858691, Int.negSucc 6542868, Int.ofNat 2882823, Int.ofNat 547509, Int.negSucc 1457130, Int.ofNat 794031, Int.ofNat 110001, Int.negSucc 337140,
    Int.ofNat 104143, Int.ofNat 71446, Int.negSucc 53264, Int.negSucc 10519, Int.ofNat 23391, Int.negSucc 4955, Int.negSucc 6416, Int.ofNat 4778,
    Int.negSucc 321, Int.negSucc 1285, Int.ofNat 781, Int.negSucc 82, Int.negSucc 153, Int.ofNat 110, Int.negSucc 31, Int.negSucc 4,
    Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 43762725490, Int.negSucc 71685930736, Int.ofNat 11891939043, Int.ofNat 98294597415, Int.negSucc 216542984460, Int.ofNat 269536087915, Int.negSucc 220657188782, Int.ofNat 106525650341,
    Int.negSucc 495762803, Int.negSucc 50673033830, Int.ofNat 50868399469, Int.negSucc 30240064779, Int.ofNat 12355801917, Int.negSucc 3561995090, Int.ofNat 717391945, Int.negSucc 95207589,
    Int.ofNat 7703292, Int.negSucc 14355377, Int.ofNat 18826892, Int.negSucc 23028999, Int.ofNat 24155209, Int.negSucc 18000340, Int.ofNat 9308191, Int.ofNat 3342390,
    Int.negSucc 12311049, Int.ofNat 24971236, Int.negSucc 28535953, Int.ofNat 16772878, Int.ofNat 1471398, Int.negSucc 19226327, Int.ofNat 25568016, Int.negSucc 20900210,
    Int.ofNat 4029246, Int.ofNat 17233123, Int.negSucc 24896994, Int.ofNat 11929839, Int.ofNat 9251408, Int.negSucc 16060403, Int.ofNat 6703017, Int.ofNat 3657502,
    Int.negSucc 6025711, Int.ofNat 2423493, Int.ofNat 879085, Int.negSucc 1599032, Int.ofNat 678420, Int.ofNat 282676, Int.negSucc 365162, Int.ofNat 25603,
    Int.ofNat 119702, Int.negSucc 35746, Int.negSucc 40813, Int.ofNat 29503, Int.ofNat 4910, Int.negSucc 13697, Int.ofNat 4710, Int.ofNat 2369,
    Int.negSucc 2740, Int.ofNat 719, Int.ofNat 416, Int.negSucc 445, Int.ofNat 155, Int.ofNat 17, Int.negSucc 48, Int.ofNat 27,
    Int.negSucc 8, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p6 : List (List Int) := [
  [
    Int.ofNat 45344176287, Int.negSucc 92996987579, Int.ofNat 89354744420, Int.negSucc 58451006368, Int.negSucc 8385399708, Int.ofNat 91235725320, Int.negSucc 151363566806, Int.ofNat 161074080541,
    Int.negSucc 124971034925, Int.ofNat 72049432824, Int.negSucc 29915377150, Int.ofNat 8009476489, Int.negSucc 812115094, Int.negSucc 298054493, Int.ofNat 143459103, Int.negSucc 21612146,
    Int.negSucc 14475717, Int.ofNat 16387530, Int.negSucc 8139422, Int.ofNat 3333514, Int.ofNat 5498415, Int.negSucc 12350272, Int.ofNat 17789596, Int.negSucc 16303791,
    Int.ofNat 14382102, Int.negSucc 9284029, Int.negSucc 4371594, Int.ofNat 16104482, Int.negSucc 20391500, Int.ofNat 13732986, Int.negSucc 3281612, Int.negSucc 7944065,
    Int.ofNat 16885556, Int.negSucc 14639612, Int.ofNat 1976482, Int.ofNat 10822918, Int.negSucc 11586460, Int.ofNat 2930030, Int.ofNat 4113241, Int.negSucc 4993036,
    Int.ofNat 1680638, Int.ofNat 1129060, Int.negSucc 1529193, Int.ofNat 458072, Int.ofNat 415338, Int.negSucc 312970, Int.negSucc 80571, Int.ofNat 141187,
    Int.ofNat 11032, Int.negSucc 73105, Int.ofNat 22473, Int.ofNat 22344, Int.negSucc 18963, Int.ofNat 395, Int.ofNat 6442, Int.negSucc 3256,
    Int.negSucc 402, Int.ofNat 1194, Int.negSucc 534, Int.negSucc 24, Int.ofNat 151, Int.negSucc 83, Int.ofNat 16, Int.ofNat 8,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 26715966921, Int.ofNat 42977787716, Int.negSucc 3742408002, Int.negSucc 67958850902, Int.ofNat 143760296787, Int.negSucc 175639399984, Int.ofNat 140680291190, Int.negSucc 64315066093,
    Int.negSucc 4811836450, Int.ofNat 36728476253, Int.negSucc 35138037744, Int.ofNat 20498397244, Int.negSucc 8282916838, Int.ofNat 2369693320, Int.negSucc 475972322, Int.ofNat 63833764,
    Int.negSucc 6547014, Int.ofNat 9877689, Int.negSucc 11669251, Int.ofNat 13936216, Int.negSucc 13387862, Int.ofNat 10289954, Int.negSucc 4509032, Int.negSucc 1290821,
    Int.ofNat 5836905, Int.negSucc 13082165, Int.ofNat 14753175, Int.negSucc 10069572, Int.ofNat 856440, Int.ofNat 6750527, Int.negSucc 10522808, Int.ofNat 11325233,
    Int.negSucc 5453016, Int.negSucc 3844159, Int.ofNat 9719541, Int.negSucc 7016687, Int.negSucc 4713, Int.ofNat 3969271, Int.negSucc 3660416, Int.ofNat 909409,
    Int.ofNat 1182815, Int.negSucc 1270174, Int.ofNat 228222, Int.ofNat 443391, Int.negSucc 195616, Int.negSucc 168259, Int.ofNat 118348, Int.ofNat 74674,
    Int.negSucc 93874, Int.ofNat 611, Int.ofNat 43328, Int.negSucc 19797, Int.negSucc 8029, Int.ofNat 11128, Int.negSucc 2521, Int.negSucc 2513,
    Int.ofNat 2136, Int.negSucc 388, Int.negSucc 409, Int.ofNat 350, Int.negSucc 103, Int.negSucc 23, Int.ofNat 39, Int.negSucc 20,
    Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23096886023, Int.ofNat 48578390299, Int.negSucc 49356965483, Int.ofNat 34769702931, Int.ofNat 2949293373, Int.negSucc 54135772653, Int.ofNat 94900764501, Int.negSucc 105251818662,
    Int.ofNat 84962615583, Int.negSucc 51257211552, Int.ofNat 22701549956, Int.negSucc 6902315326, Int.ofNat 1170154720, Int.ofNat 17803117, Int.negSucc 59418901, Int.ofNat 10698677,
    Int.ofNat 8884281, Int.negSucc 9420030, Int.ofNat 5130170, Int.negSucc 1882102, Int.negSucc 2323500, Int.ofNat 6461597, Int.negSucc 9419913, Int.ofNat 8239452,
    Int.negSucc 8488436, Int.ofNat 6224394, Int.negSucc 210866, Int.negSucc 6615896, Int.ofNat 9413832, Int.negSucc 7093200, Int.ofNat 4177514, Int.ofNat 521502,
    Int.negSucc 5476614, Int.ofNat 7114069, Int.negSucc 3368578, Int.negSucc 1805614, Int.ofNat 3397719, Int.negSucc 2299508, Int.ofNat 298823, Int.ofNat 1016897,
    Int.negSucc 939561, Int.ofNat 93240, Int.ofNat 369783, Int.negSucc 70477, Int.negSucc 203435, Int.ofNat 54559, Int.ofNat 137692, Int.negSucc 90859,
    Int.negSucc 37111, Int.ofNat 61813, Int.negSucc 11082, Int.negSucc 20796, Int.ofNat 13920, Int.ofNat 1138, Int.negSucc 5465, Int.ofNat 2391,
    Int.ofNat 478, Int.negSucc 977, Int.ofNat 408, Int.ofNat 28, Int.negSucc 120, Int.ofNat 65, Int.negSucc 12, Int.negSucc 5,
    Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 19886234326, Int.negSucc 33479092727, Int.ofNat 8501797233, Int.ofNat 39688521689, Int.negSucc 93946434055, Int.ofNat 121781110556, Int.negSucc 104873806328, Int.ofNat 56805064005,
    Int.negSucc 9058315313, Int.negSucc 16475037480, Int.ofNat 19541269991, Int.negSucc 12314073663, Int.ofNat 5212936377, Int.negSucc 1544053230, Int.ofNat 319731000, Int.negSucc 43578046,
    Int.ofNat 3633707, Int.negSucc 4563140, Int.ofNat 6096057, Int.negSucc 7515356, Int.ofNat 7371377, Int.negSucc 6630031, Int.ofNat 3345160, Int.negSucc 1143179,
    Int.negSucc 1382754, Int.ofNat 5140791, Int.negSucc 7184447, Int.ofNat 6245967, Int.negSucc 2205171, Int.negSucc 693207, Int.ofNat 3149185, Int.negSucc 4775133,
    Int.ofNat 4076921, Int.negSucc 778932, Int.negSucc 2467972, Int.ofNat 2561422, Int.negSucc 1217308, Int.negSucc 66569, Int.ofNat 770046, Int.negSucc 656736,
    Int.ofNat 66748, Int.ofNat 242551, Int.ofNat 6481, Int.negSucc 167367, Int.negSucc 24888, Int.ofNat 170172, Int.negSucc 59888, Int.negSucc 78267,
    Int.ofNat 69373, Int.ofNat 6679, Int.negSucc 34754, Int.ofNat 13443, Int.ofNat 7529, Int.negSucc 8848, Int.ofNat 1812, Int.ofNat 2065,
    Int.negSucc 1712, Int.ofNat 325, Int.ofNat 313, Int.negSucc 277, Int.ofNat 88, Int.ofNat 14, Int.negSucc 29, Int.ofNat 16,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5929029742, Int.negSucc 15063968302, Int.ofNat 22208566576, Int.negSucc 25706618457, Int.ofNat 16194577557, Int.ofNat 8514385553, Int.negSucc 37859881648, Int.ofNat 55639332795,
    Int.negSucc 53794857864, Int.ofNat 37922919702, Int.negSucc 19916016192, Int.ofNat 7705854616, Int.negSucc 2123411692, Int.ofNat 394051699, Int.negSucc 45609728, Int.ofNat 4283661,
    Int.negSucc 6118028, Int.ofNat 6095159, Int.negSucc 4229722, Int.ofNat 2138201, Int.negSucc 546482, Int.negSucc 2353930, Int.ofNat 3978768, Int.negSucc 3797453,
    Int.ofNat 4610069, Int.negSucc 4481279, Int.ofNat 2478656, Int.ofNat 1527848, Int.negSucc 3211974, Int.ofNat 3108692, Int.negSucc 2735512, Int.ofNat 1678320,
    Int.ofNat 473085, Int.negSucc 2419890, Int.ofNat 1826801, Int.negSucc 429872, Int.negSucc 302121, Int.ofNat 531163, Int.negSucc 457866, Int.ofNat 113411,
    Int.ofNat 136325, Int.ofNat 2389, Int.negSucc 88576, Int.negSucc 80970, Int.ofNat 160471, Int.negSucc 10876, Int.negSucc 110194, Int.ofNat 60038,
    Int.ofNat 32187, Int.negSucc 45270, Int.ofNat 6572, Int.ofNat 16430, Int.negSucc 10842, Int.negSucc 718, Int.ofNat 4256, Int.negSucc 2044,
    Int.negSucc 227, Int.ofNat 742, Int.negSucc 366, Int.ofNat 19, Int.ofNat 80, Int.negSucc 53, Int.ofNat 15, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11939353465, Int.ofNat 21164745124, Int.negSucc 8500761962, Int.negSucc 19307494527, Int.ofNat 54788156916, Int.negSucc 78848460496, Int.ofNat 77071552540, Int.negSucc 52757507905,
    Int.ofNat 22665902197, Int.negSucc 1913432024, Int.negSucc 5673121170, Int.ofNat 5104520873, Int.negSucc 2520249136, Int.ofNat 821085525, Int.negSucc 182439575, Int.ofNat 25956475,
    Int.negSucc 1270077, Int.ofNat 901160, Int.negSucc 2574185, Int.ofNat 3228790, Int.negSucc 3683925, Int.ofNat 3876467, Int.negSucc 2544800, Int.ofNat 1711700,
    Int.negSucc 630989, Int.negSucc 722195, Int.ofNat 2651520, Int.negSucc 3098568, Int.ofNat 1984172, Int.negSucc 894844, Int.negSucc 79837, Int.ofNat 1043851,
    Int.negSucc 1840069, Int.ofNat 1142056, Int.ofNat 24183, Int.negSucc 428564, Int.ofNat 402923, Int.negSucc 320650, Int.ofNat 133380, Int.ofNat 85999,
    Int.negSucc 51471, Int.negSucc 6074, Int.negSucc 90021, Int.ofNat 109561, Int.ofNat 35283, Int.negSucc 116538, Int.ofNat 35708, Int.ofNat 55710,
    Int.negSucc 47818, Int.negSucc 5295, Int.ofNat 25602, Int.negSucc 10682, Int.negSucc 5099, Int.ofNat 6859, Int.negSucc 1839, Int.negSucc 1353,
    Int.ofNat 1369, Int.negSucc 376, Int.negSucc 176, Int.ofNat 211, Int.negSucc 85, Int.ofNat 1, Int.ofNat 19, Int.negSucc 12,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 122791238, Int.ofNat 2880464939, Int.negSucc 10686533938, Int.ofNat 20818460917, Int.negSucc 25696156436, Int.ofNat 18465578983, Int.negSucc 984953512, Int.negSucc 16443524958,
    Int.ofNat 24257766250, Int.negSucc 21242009707, Int.ofNat 13119412060, Int.negSucc 5931280375, Int.ofNat 1961315333, Int.negSucc 468006970, Int.ofNat 79873462, Int.negSucc 10379645,
    Int.ofNat 3924326, Int.negSucc 3870256, Int.ofNat 3221488, Int.negSucc 2192210, Int.ofNat 1665270, Int.negSucc 7535, Int.negSucc 961525, Int.ofNat 1250349,
    Int.negSucc 1840386, Int.ofNat 2548615, Int.negSucc 2309721, Int.ofNat 545162, Int.ofNat 414035, Int.negSucc 761842, Int.ofNat 944640, Int.negSucc 1239369,
    Int.ofNat 680551, Int.ofNat 323316, Int.negSucc 497909, Int.ofNat 292687, Int.negSucc 178613, Int.ofNat 111581, Int.ofNat 82530, Int.negSucc 111017,
    Int.ofNat 38114, Int.negSucc 53065, Int.ofNat 45468, Int.ofNat 59481, Int.negSucc 96451, Int.ofNat 4255, Int.ofNat 69679, Int.negSucc 39478,
    Int.negSucc 20186, Int.ofNat 31490, Int.negSucc 6720, Int.negSucc 10584, Int.ofNat 8508, Int.negSucc 527, Int.negSucc 2822, Int.ofNat 1794,
    Int.negSucc 132, Int.negSucc 468, Int.ofNat 323, Int.negSucc 74, Int.negSucc 35, Int.ofNat 40, Int.negSucc 18, Int.ofNat 3,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4288705077, Int.negSucc 8133325114, Int.ofNat 4469294194, Int.ofNat 6006399421, Int.negSucc 22034509691, Int.ofNat 36203564403, Int.negSucc 40583376443, Int.ofNat 33468277163,
    Int.negSucc 20279226115, Int.ofNat 8370140347, Int.negSucc 1608435072, Int.negSucc 582973419, Int.ofNat 619747205, Int.negSucc 260506705, Int.ofNat 66699739, Int.negSucc 10351117,
    Int.ofNat 65826, Int.ofNat 468110, Int.ofNat 661957, Int.negSucc 822132, Int.ofNat 1233117, Int.negSucc 1549653, Int.ofNat 1255735, Int.negSucc 910232,
    Int.ofNat 713349, Int.negSucc 637769, Int.negSucc 394361, Int.ofNat 979614, Int.negSucc 950454, Int.ofNat 523413, Int.negSucc 423633, Int.ofNat 191375,
    Int.ofNat 387409, Int.negSucc 479943, Int.ofNat 227914, Int.negSucc 37073, Int.ofNat 25341, Int.ofNat 82457, Int.negSucc 121281, Int.ofNat 42018,
    Int.negSucc 627, Int.negSucc 7978, Int.ofNat 54021, Int.negSucc 56534, Int.negSucc 21047, Int.ofNat 67159, Int.negSucc 23559, Int.negSucc 32315,
    Int.ofNat 32280, Int.negSucc 229, Int.negSucc 15895, Int.ofNat 8868, Int.ofNat 1807, Int.negSucc 4518, Int.ofNat 1908, Int.ofNat 460,
    Int.negSucc 891, Int.ofNat 392, Int.ofNat 17, Int.negSucc 117, Int.ofNat 68, Int.negSucc 15, Int.negSucc 5, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p7 : List (List Int) := [
  [
    Int.ofNat 2889332583, Int.negSucc 6660624598, Int.ofNat 9540013953, Int.negSucc 13881895809, Int.ofNat 16994675634, Int.negSucc 15652301177, Int.ofNat 9448451427, Int.negSucc 1640970035,
    Int.negSucc 3726847258, Int.ofNat 5100847920, Int.negSucc 3788774085, Int.ofNat 1925200203, Int.negSucc 698475449, Int.ofNat 181440597, Int.negSucc 33763006, Int.ofNat 4718399,
    Int.negSucc 1515275, Int.ofNat 1650341, Int.negSucc 1612331, Int.ofNat 1306095, Int.negSucc 1198273, Int.ofNat 640017, Int.negSucc 162157, Int.negSucc 71674,
    Int.ofNat 333831, Int.negSucc 795621, Int.ofNat 1073987, Int.negSucc 648720, Int.ofNat 251640, Int.negSucc 56349, Int.negSucc 58356, Int.ofNat 353848,
    Int.negSucc 399806, Int.ofNat 106854, Int.ofNat 39394, Int.negSucc 36875, Int.ofNat 59036, Int.negSucc 91450, Int.ofNat 15902, Int.ofNat 37381,
    Int.negSucc 29770, Int.ofNat 28304, Int.negSucc 15672, Int.negSucc 32898, Int.ofNat 50329, Int.negSucc 4483, Int.negSucc 37889, Int.ofNat 26649,
    Int.ofNat 7245, Int.negSucc 18897, Int.ofNat 7352, Int.ofNat 4415, Int.negSucc 5692, Int.ofNat 1594, Int.ofNat 1154, Int.negSucc 1244,
    Int.ofNat 383, Int.ofNat 142, Int.negSucc 198, Int.ofNat 88, Int.negSucc 6, Int.negSucc 16, Int.ofNat 12, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1521229183, Int.ofNat 3089797125, Int.negSucc 2676721947, Int.ofNat 762460166, Int.ofNat 2874501638, Int.negSucc 6938078922, Int.ofNat 9384349476, Int.negSucc 9049907677,
    Int.ofNat 6533704969, Int.negSucc 3508770363, Int.ofNat 1323383890, Int.negSucc 286861958, Int.negSucc 6715005, Int.ofNat 28305653, Int.negSucc 10129946, Int.ofNat 1634863,
    Int.ofNat 359635, Int.negSucc 588326, Int.ofNat 239096, Int.negSucc 220862, Int.ofNat 58335, Int.ofNat 141251, Int.negSucc 188433, Int.ofNat 187537,
    Int.negSucc 266414, Int.ofNat 470254, Int.negSucc 210601, Int.negSucc 32081, Int.ofNat 141970, Int.negSucc 56153, Int.ofNat 137825, Int.negSucc 192408,
    Int.ofNat 19179, Int.ofNat 82972, Int.negSucc 63846, Int.ofNat 15701, Int.negSucc 34000, Int.negSucc 6330, Int.ofNat 43173, Int.negSucc 24977,
    Int.negSucc 917, Int.ofNat 12466, Int.negSucc 28807, Int.ofNat 25836, Int.ofNat 10567, Int.negSucc 35115, Int.ofNat 16946, Int.ofNat 13368,
    Int.negSucc 19071, Int.ofNat 4467, Int.ofNat 6833, Int.negSucc 6192, Int.ofNat 858, Int.ofNat 1900, Int.negSucc 1469, Int.ofNat 257,
    Int.ofNat 305, Int.negSucc 266, Int.ofNat 83, Int.ofNat 15, Int.negSucc 30, Int.ofNat 15, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2000668241, Int.ofNat 4024594539, Int.negSucc 4100437842, Int.ofNat 4195971168, Int.negSucc 4167995289, Int.ofNat 3810538763, Int.negSucc 3034449860, Int.ofNat 1998585483,
    Int.negSucc 1025861831, Int.ofNat 369355155, Int.negSucc 64379293, Int.negSucc 16666296, Int.ofNat 15705130, Int.negSucc 5375035, Int.ofNat 1179694, Int.negSucc 173536,
    Int.ofNat 173873, Int.negSucc 234638, Int.ofNat 318795, Int.negSucc 249792, Int.ofNat 287043, Int.negSucc 208608, Int.ofNat 120632, Int.negSucc 77996,
    Int.ofNat 35666, Int.ofNat 36005, Int.negSucc 200860, Int.ofNat 155760, Int.negSucc 99505, Int.ofNat 43793, Int.negSucc 51693, Int.negSucc 20701,
    Int.ofNat 87588, Int.negSucc 36709, Int.ofNat 1117, Int.ofNat 8146, Int.negSucc 9830, Int.ofNat 26435, Int.negSucc 5214, Int.negSucc 18429,
    Int.ofNat 20574, Int.negSucc 15008, Int.ofNat 3402, Int.ofNat 18028, Int.negSucc 25654, Int.ofNat 5825, Int.ofNat 16481, Int.negSucc 16170,
    Int.ofNat 951, Int.ofNat 8318, Int.negSucc 5881, Int.negSucc 32, Int.ofNat 2488, Int.negSucc 1564, Int.ofNat 96, Int.ofNat 460,
    Int.negSucc 323, Int.ofNat 73, Int.ofNat 40, Int.negSucc 44, Int.ofNat 19, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 641111851, Int.negSucc 1258015076, Int.ofNat 1184536202, Int.negSucc 1058573681, Int.ofNat 877580020, Int.negSucc 651134832, Int.ofNat 411663539, Int.negSucc 206548643,
    Int.ofNat 71397521, Int.negSucc 8561805, Int.negSucc 7265729, Int.ofNat 5357540, Int.negSucc 1866289, Int.ofNat 453989, Int.negSucc 135380, Int.ofNat 138075,
    Int.negSucc 175664, Int.ofNat 204286, Int.negSucc 192176, Int.ofNat 185565, Int.negSucc 156813, Int.ofNat 105759, Int.negSucc 61186, Int.ofNat 13246,
    Int.ofNat 37714, Int.negSucc 100720, Int.ofNat 95803, Int.negSucc 62612, Int.ofNat 33729, Int.negSucc 25828, Int.negSucc 3200, Int.ofNat 31731,
    Int.negSucc 12175, Int.negSucc 11073, Int.ofNat 9654, Int.negSucc 998, Int.ofNat 1561, Int.ofNat 9616, Int.negSucc 20444, Int.ofNat 13274,
    Int.ofNat 318, Int.negSucc 10176, Int.ofNat 16998, Int.negSucc 13346, Int.negSucc 3338, Int.ofNat 16104, Int.negSucc 11213, Int.negSucc 2397,
    Int.ofNat 8661, Int.negSucc 4833, Int.negSucc 964, Int.ofNat 2840, Int.negSucc 1499, Int.negSucc 91, Int.ofNat 592, Int.negSucc 360,
    Int.ofNat 56, Int.ofNat 65, Int.negSucc 58, Int.ofNat 22, Int.negSucc 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 98794959, Int.ofNat 190601432, Int.negSucc 170376932, Int.ofNat 139330484, Int.negSucc 101612864, Int.ofNat 63297459, Int.negSucc 31128233, Int.ofNat 9918581,
    Int.negSucc 33654, Int.negSucc 2197098, Int.ofNat 1420971, Int.negSucc 501951, Int.ofNat 101463, Int.negSucc 28381, Int.ofNat 12046, Int.negSucc 45970,
    Int.ofNat 41619, Int.negSucc 67696, Int.ofNat 57386, Int.negSucc 73772, Int.ofNat 56372, Int.negSucc 50577, Int.ofNat 33875, Int.negSucc 8473,
    Int.negSucc 6518, Int.ofNat 28544, Int.negSucc 13958, Int.ofNat 27486, Int.negSucc 20215, Int.ofNat 21137, Int.negSucc 5984, Int.ofNat 4625,
    Int.negSucc 10227, Int.negSucc 3223, Int.ofNat 9391, Int.negSucc 13489, Int.ofNat 11723, Int.negSucc 11306, Int.ofNat 866, Int.ofNat 10032,
    Int.negSucc 13308, Int.ofNat 10194, Int.negSucc 2248, Int.negSucc 8431, Int.ofNat 12765, Int.negSucc 5612, Int.negSucc 4834, Int.ofNat 7879,
    Int.negSucc 3285, Int.negSucc 1786, Int.ofNat 2910, Int.negSucc 1279, Int.negSucc 291, Int.ofNat 684, Int.negSucc 370, Int.ofNat 32,
    Int.ofNat 88, Int.negSucc 69, Int.ofNat 24, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9708662, Int.negSucc 18411248, Int.ofNat 15585752, Int.negSucc 11560294, Int.ofNat 7184050, Int.negSucc 3393987, Int.ofNat 837684, Int.ofNat 335217,
    Int.negSucc 523839, Int.ofNat 310805, Int.negSucc 103940, Int.ofNat 15897, Int.ofNat 8083, Int.negSucc 1887, Int.ofNat 1759, Int.ofNat 12831,
    Int.negSucc 11347, Int.ofNat 25886, Int.negSucc 22767, Int.ofNat 31422, Int.negSucc 24271, Int.ofNat 22992, Int.negSucc 13982, Int.ofNat 2887,
    Int.ofNat 2201, Int.negSucc 12752, Int.ofNat 12216, Int.negSucc 21642, Int.ofNat 14631, Int.negSucc 10871, Int.ofNat 2409, Int.ofNat 2537,
    Int.negSucc 8574, Int.ofNat 15253, Int.negSucc 10540, Int.ofNat 5874, Int.ofNat 972, Int.negSucc 7328, Int.ofNat 11714, Int.negSucc 8875,
    Int.ofNat 2004, Int.ofNat 4825, Int.negSucc 9119, Int.ofNat 7798, Int.negSucc 726, Int.negSucc 5913, Int.ofNat 6216, Int.negSucc 1572,
    Int.negSucc 2355, Int.ofNat 2698, Int.negSucc 939, Int.negSucc 477, Int.ofNat 726, Int.negSucc 349, Int.ofNat 2, Int.ofNat 108,
    Int.negSucc 77, Int.ofNat 24, Int.ofNat 2, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 607309, Int.ofNat 1120956, Int.negSucc 863993, Int.ofNat 527288, Int.negSucc 204556, Int.negSucc 18201, Int.ofNat 114740, Int.negSucc 109619,
    Int.ofNat 64806, Int.negSucc 26082, Int.ofNat 8371, Int.negSucc 4870, Int.ofNat 4377, Int.negSucc 7054, Int.ofNat 6764, Int.negSucc 9653,
    Int.ofNat 7854, Int.negSucc 9755, Int.ofNat 6096, Int.negSucc 5552, Int.ofNat 763, Int.ofNat 1908, Int.negSucc 5773, Int.ofNat 8673,
    Int.negSucc 8728, Int.ofNat 9819, Int.negSucc 6541, Int.ofNat 4263, Int.ofNat 2356, Int.negSucc 5952, Int.ofNat 8798, Int.negSucc 9543,
    Int.ofNat 7730, Int.negSucc 3011, Int.negSucc 3651, Int.ofNat 7148, Int.negSucc 8839, Int.ofNat 7095, Int.negSucc 2014, Int.negSucc 3901,
    Int.ofNat 7087, Int.negSucc 6607, Int.ofNat 2806, Int.ofNat 2519, Int.negSucc 5609, Int.ofNat 4093, Int.negSucc 35, Int.negSucc 2579,
    Int.ofNat 2255, Int.negSucc 538, Int.negSucc 622, Int.ofNat 714, Int.negSucc 301, Int.negSucc 30, Int.ofNat 123, Int.negSucc 80,
    Int.ofNat 23, Int.ofNat 4, Int.negSucc 8, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9512, Int.negSucc 13479, Int.negSucc 1399, Int.ofNat 18012, Int.negSucc 30016, Int.ofNat 32612, Int.negSucc 27693, Int.ofNat 19362,
    Int.negSucc 12737, Int.ofNat 8971, Int.negSucc 7249, Int.ofNat 6083, Int.negSucc 4649, Int.ofNat 3183, Int.negSucc 1041, Int.negSucc 863,
    Int.ofNat 3424, Int.negSucc 5300, Int.ofNat 7510, Int.negSucc 8471, Int.ofNat 9108, Int.negSucc 8251, Int.ofNat 6531, Int.negSucc 3747,
    Int.ofNat 262, Int.ofNat 2942, Int.negSucc 6192, Int.ofNat 7954, Int.negSucc 8368, Int.ofNat 6436, Int.negSucc 3284, Int.negSucc 559,
    Int.ofNat 4537, Int.negSucc 7155, Int.ofNat 7166, Int.negSucc 4687, Int.ofNat 971, Int.ofNat 3185, Int.negSucc 5882, Int.ofNat 5634,
    Int.negSucc 2831, Int.negSucc 917, Int.ofNat 3840, Int.negSucc 4279, Int.ofNat 1980, Int.ofNat 1072, Int.negSucc 2447, Int.ofNat 1665,
    Int.negSucc 144, Int.negSucc 706, Int.ofNat 651, Int.negSucc 232, Int.negSucc 64, Int.ofNat 130, Int.negSucc 79, Int.ofNat 20,
    Int.ofNat 6, Int.negSucc 10, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p8 : List (List Int) := [
  [
    Int.ofNat 2660, Int.negSucc 5453, Int.ofNat 5548, Int.negSucc 5372, Int.ofNat 4553, Int.negSucc 3177, Int.ofNat 1592, Int.negSucc 113,
    Int.negSucc 930, Int.ofNat 1892, Int.negSucc 2566, Int.ofNat 3490, Int.negSucc 4056, Int.ofNat 4893, Int.negSucc 5147, Int.ofNat 5564,
    Int.negSucc 5191, Int.ofNat 4803, Int.negSucc 3572, Int.ofNat 2178, Int.negSucc 232, Int.negSucc 1805, Int.ofNat 3706, Int.negSucc 5338,
    Int.ofNat 5984, Int.negSucc 5963, Int.ofNat 4599, Int.negSucc 2512, Int.negSucc 389, Int.ofNat 3131, Int.negSucc 5150, Int.ofNat 5935,
    Int.negSucc 5112, Int.ofNat 2776, Int.ofNat 448, Int.negSucc 3224, Int.ofNat 4817, Int.negSucc 4584, Int.ofNat 2507, Int.ofNat 433,
    Int.negSucc 2780, Int.ofNat 3550, Int.negSucc 2494, Int.ofNat 273, Int.ofNat 1636, Int.negSucc 2026, Int.ofNat 1035, Int.ofNat 182,
    Int.negSucc 718, Int.ofNat 547, Int.negSucc 152, Int.negSucc 92, Int.ofNat 131, Int.negSucc 73, Int.ofNat 16, Int.ofNat 8,
    Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2803, Int.negSucc 5591, Int.ofNat 5732, Int.negSucc 5846, Int.ofNat 6082, Int.negSucc 6234, Int.ofNat 6384, Int.negSucc 6372,
    Int.ofNat 6253, Int.negSucc 5963, Int.ofNat 5482, Int.negSucc 4822, Int.ofNat 3872, Int.negSucc 2765, Int.ofNat 1337, Int.ofNat 139,
    Int.negSucc 1826, Int.ofNat 3332, Int.negSucc 4763, Int.ofNat 5698, Int.negSucc 6173, Int.ofNat 5914, Int.negSucc 4943, Int.ofNat 3321,
    Int.negSucc 1163, Int.negSucc 1096, Int.ofNat 3236, Int.negSucc 4693, Int.ofNat 5256, Int.negSucc 4666, Int.ofNat 3072, Int.negSucc 834,
    Int.negSucc 1547, Int.ofNat 3392, Int.negSucc 4115, Int.ofNat 3507, Int.negSucc 1836, Int.negSucc 359, Int.ofNat 2205, Int.negSucc 2928,
    Int.ofNat 2327, Int.negSucc 817, Int.negSucc 806, Int.ofNat 1689, Int.negSucc 1439, Int.ofNat 465, Int.ofNat 402, Int.negSucc 661,
    Int.ofNat 419, Int.negSucc 73, Int.negSucc 112, Int.ofNat 124, Int.negSucc 63, Int.ofNat 10, Int.ofNat 10, Int.negSucc 11,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 932, Int.ofNat 1876, Int.negSucc 1786, Int.ofNat 1703, Int.negSucc 1530, Int.ofNat 1315, Int.negSucc 1038, Int.ofNat 653,
    Int.negSucc 267, Int.negSucc 299, Int.ofNat 772, Int.negSucc 1483, Int.ofNat 1970, Int.negSucc 2706, Int.ofNat 3055, Int.negSucc 3587,
    Int.ofNat 3580, Int.negSucc 3616, Int.ofNat 3051, Int.negSucc 2381, Int.ofNat 1251, Int.ofNat 19, Int.negSucc 1343, Int.ofNat 2638,
    Int.negSucc 3421, Int.ofNat 3876, Int.negSucc 3444, Int.ofNat 2557, Int.negSucc 989, Int.negSucc 678, Int.ofNat 2207, Int.negSucc 3171,
    Int.ofNat 3254, Int.negSucc 2503, Int.ofNat 1025, Int.ofNat 584, Int.negSucc 1892, Int.ofNat 2412, Int.negSucc 2007, Int.ofNat 899,
    Int.ofNat 368, Int.negSucc 1240, Int.ofNat 1376, Int.negSucc 826, Int.ofNat 26, Int.ofNat 503, Int.negSucc 551, Int.ofNat 285,
    Int.negSucc 5, Int.negSucc 122, Int.ofNat 111, Int.negSucc 51, Int.ofNat 5, Int.ofNat 11, Int.negSucc 11, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1994, Int.ofNat 3962, Int.negSucc 4042, Int.ofNat 4071, Int.negSucc 4180, Int.ofNat 4234, Int.negSucc 4317, Int.ofNat 4340,
    Int.negSucc 4309, Int.ofNat 4215, Int.negSucc 3964, Int.ofNat 3652, Int.negSucc 3085, Int.ofNat 2482, Int.negSucc 1570, Int.ofNat 691,
    Int.ofNat 448, Int.negSucc 1430, Int.ofNat 2491, Int.negSucc 3232, Int.ofNat 3772, Int.negSucc 3874, Int.ofNat 3538, Int.negSucc 2808,
    Int.ofNat 1638, Int.negSucc 359, Int.negSucc 1036, Int.ofNat 2111, Int.negSucc 2830, Int.ofNat 2929, Int.negSucc 2449, Int.ofNat 1484,
    Int.negSucc 238, Int.negSucc 935, Int.ofNat 1768, Int.negSucc 2000, Int.ofNat 1626, Int.negSucc 776, Int.negSucc 201, Int.ofNat 934,
    Int.negSucc 1168, Int.ofNat 888, Int.negSucc 304, Int.negSucc 246, Int.ofNat 498, Int.negSucc 411, Int.ofNat 161, Int.ofNat 46,
    Int.negSucc 120, Int.ofNat 93, Int.negSucc 37, Int.negSucc 0, Int.ofNat 12, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1237, Int.negSucc 2480, Int.ofNat 2437, Int.negSucc 2395, Int.ofNat 2307, Int.negSucc 2189, Int.ofNat 2035, Int.negSucc 1802,
    Int.ofNat 1552, Int.negSucc 1166, Int.ofNat 801, Int.negSucc 251, Int.negSucc 214, Int.ofNat 874, Int.negSucc 1357, Int.ofNat 1983,
    Int.negSucc 2317, Int.ofNat 2674, Int.negSucc 2652, Int.ofNat 2505, Int.negSucc 1996, Int.ofNat 1285, Int.negSucc 404, Int.negSucc 591,
    Int.ofNat 1406, Int.negSucc 2103, Int.ofNat 2298, Int.negSucc 2185, Int.ofNat 1554, Int.negSucc 705, Int.negSucc 269, Int.ofNat 1105,
    Int.negSucc 1576, Int.ofNat 1636, Int.negSucc 1222, Int.ofNat 556, Int.ofNat 192, Int.negSucc 752, Int.ofNat 972, Int.negSucc 814,
    Int.ofNat 401, Int.ofNat 57, Int.negSucc 363, Int.ofNat 416, Int.negSucc 268, Int.ofNat 61, Int.ofNat 77, Int.negSucc 109,
    Int.ofNat 73, Int.negSucc 24, Int.negSucc 4, Int.ofNat 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 921, Int.negSucc 1820, Int.ofNat 1887, Int.negSucc 1914, Int.ofNat 2011, Int.negSucc 2077, Int.ofNat 2173, Int.negSucc 2255,
    Int.ofNat 2302, Int.negSucc 2357, Int.ofNat 2295, Int.negSucc 2267, Int.ofNat 2032, Int.negSucc 1862, Int.ofNat 1419, Int.negSucc 1076,
    Int.ofNat 455, Int.ofNat 20, Int.negSucc 685, Int.ofNat 1162, Int.negSucc 1644, Int.ofNat 1917, Int.negSucc 1985, Int.ofNat 1879,
    Int.negSucc 1456, Int.ofNat 972, Int.negSucc 249, Int.negSucc 358, Int.ofNat 960, Int.negSucc 1298, Int.ofNat 1396, Int.negSucc 1220,
    Int.ofNat 787, Int.negSucc 259, Int.negSucc 290, Int.ofNat 664, Int.negSucc 816, Int.ofNat 696, Int.negSucc 393, Int.ofNat 32,
    Int.ofNat 246, Int.negSucc 357, Int.ofNat 298, Int.negSucc 142, Int.negSucc 9, Int.ofNat 89, Int.negSucc 91, Int.ofNat 52,
    Int.negSucc 13, Int.negSucc 7, Int.ofNat 11, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1245, Int.ofNat 2487, Int.negSucc 2487, Int.ofNat 2477, Int.negSucc 2462, Int.ofNat 2421, Int.negSucc 2365, Int.ofNat 2256,
    Int.negSucc 2116, Int.ofNat 1897, Int.negSucc 1634, Int.ofNat 1269, Int.negSucc 865, Int.ofNat 363, Int.ofNat 144, Int.negSucc 703,
    Int.ofNat 1197, Int.negSucc 1649, Int.ofNat 1939, Int.negSucc 2080, Int.ofNat 1991, Int.negSucc 1695, Int.ofNat 1204, Int.negSucc 570,
    Int.negSucc 89, Int.ofNat 713, Int.negSucc 1141, Int.ofNat 1361, Int.negSucc 1285, Int.ofNat 996, Int.negSucc 541, Int.ofNat 48,
    Int.ofNat 366, Int.negSucc 634, Int.ofNat 693, Int.negSucc 580, Int.ofNat 335, Int.negSucc 55, Int.negSucc 175, Int.ofNat 290,
    Int.negSucc 279, Int.ofNat 176, Int.negSucc 46, Int.negSucc 49, Int.ofNat 85, Int.negSucc 70, Int.ofNat 34, Int.negSucc 4,
    Int.negSucc 9, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 34, Int.negSucc 86, Int.ofNat 44, Int.negSucc 30, Int.negSucc 32, Int.ofNat 82, Int.negSucc 160, Int.ofNat 251,
    Int.negSucc 335, Int.ofNat 463, Int.negSucc 536, Int.ofNat 686, Int.negSucc 722, Int.ofNat 861, Int.negSucc 826, Int.ofNat 903,
    Int.negSucc 768, Int.ofNat 730, Int.negSucc 491, Int.ofNat 317, Int.negSucc 21, Int.negSucc 241, Int.ofNat 486, Int.negSucc 714,
    Int.ofNat 777, Int.negSucc 826, Int.ofNat 647, Int.negSucc 468, Int.ofNat 141, Int.ofNat 135, Int.negSucc 385, Int.ofNat 533,
    Int.negSucc 532, Int.ofNat 441, Int.negSucc 237, Int.ofNat 36, Int.ofNat 145, Int.negSucc 237, Int.ofNat 244, Int.negSucc 175,
    Int.ofNat 75, Int.ofNat 14, Int.negSucc 65, Int.ofNat 71, Int.negSucc 48, Int.ofNat 19, Int.ofNat 1, Int.negSucc 9,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 800, Int.negSucc 1587, Int.ofNat 1611, Int.negSucc 1610, Int.ofNat 1635, Int.negSucc 1635, Int.ofNat 1638, Int.negSucc 1617,
    Int.ofNat 1566, Int.negSucc 1496, Int.ofNat 1358, Int.negSucc 1209, Int.ofNat 959, Int.negSucc 720, Int.ofNat 367, Int.negSucc 63,
    Int.negSucc 328, Int.ofNat 620, Int.negSucc 932, Int.ofNat 1102, Int.negSucc 1201, Int.ofNat 1157, Int.negSucc 985, Int.ofNat 733,
    Int.negSucc 377, Int.ofNat 56, Int.ofNat 274, Int.negSucc 473, Int.ofNat 594, Int.negSucc 579, Int.ofNat 476, Int.negSucc 317,
    Int.ofNat 130, Int.ofNat 28, Int.negSucc 153, Int.ofNat 210, Int.negSucc 212, Int.ofNat 158, Int.negSucc 82, Int.ofNat 6,
    Int.ofNat 44, Int.negSucc 62, Int.ofNat 53, Int.negSucc 30, Int.ofNat 7, Int.ofNat 5, Int.negSucc 9, Int.ofNat 7,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 585, Int.ofNat 1174, Int.negSucc 1164, Int.ofNat 1158, Int.negSucc 1138, Int.ofNat 1111, Int.negSucc 1068, Int.ofNat 1003,
    Int.negSucc 920, Int.ofNat 799, Int.negSucc 661, Int.ofNat 472, Int.negSucc 279, Int.ofNat 33, Int.ofNat 189, Int.negSucc 445,
    Int.ofNat 638, Int.negSucc 823, Int.ofNat 902, Int.negSucc 928, Int.ofNat 833, Int.negSucc 664, Int.ofNat 418, Int.negSucc 130,
    Int.negSucc 136, Int.ofNat 374, Int.negSucc 493, Int.ofNat 536, Int.negSucc 448, Int.ofNat 309, Int.negSucc 128, Int.negSucc 32,
    Int.ofNat 140, Int.negSucc 196, Int.ofNat 184, Int.negSucc 142, Int.ofNat 76, Int.negSucc 15, Int.negSucc 30, Int.ofNat 51,
    Int.negSucc 50, Int.ofNat 34, Int.negSucc 15, Int.ofNat 0, Int.ofNat 6, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 33, Int.ofNat 56, Int.negSucc 76, Int.ofNat 77, Int.negSucc 103, Int.ofNat 117, Int.negSucc 145, Int.ofNat 173,
    Int.negSucc 198, Int.ofNat 239, Int.negSucc 251, Int.ofNat 297, Int.negSucc 288, Int.ofNat 328, Int.negSucc 286, Int.ofNat 303,
    Int.negSucc 225, Int.ofNat 206, Int.negSucc 101, Int.ofNat 44, Int.ofNat 60, Int.negSucc 136, Int.ofNat 200, Int.negSucc 257,
    Int.ofNat 247, Int.negSucc 251, Int.ofNat 169, Int.negSucc 116, Int.ofNat 11, Int.ofNat 56, Int.negSucc 116, Int.ofNat 145,
    Int.negSucc 132, Int.ofNat 108, Int.negSucc 55, Int.ofNat 14, Int.ofNat 24, Int.negSucc 41, Int.ofNat 44, Int.negSucc 34,
    Int.ofNat 19, Int.negSucc 5, Int.negSucc 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 374, Int.negSucc 740, Int.ofNat 751, Int.negSucc 746, Int.ofNat 754, Int.negSucc 748, Int.ofNat 742, Int.negSucc 725,
    Int.ofNat 692, Int.negSucc 652, Int.ofNat 577, Int.negSucc 502, Int.ofNat 377, Int.negSucc 267, Int.ofNat 100, Int.ofNat 29,
    Int.negSucc 203, Int.ofNat 316, Int.negSucc 441, Int.ofNat 491, Int.negSucc 513, Int.ofNat 470, Int.negSucc 375, Int.ofNat 259,
    Int.negSucc 103, Int.negSucc 16, Int.ofNat 137, Int.negSucc 188, Int.ofNat 212, Int.negSucc 184, Int.ofNat 136, Int.negSucc 82,
    Int.ofNat 28, Int.ofNat 6, Int.negSucc 32, Int.ofNat 40, Int.negSucc 41, Int.ofNat 32, Int.negSucc 20, Int.ofNat 8,
    Int.ofNat 0, Int.negSucc 5, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 328, Int.ofNat 655, Int.negSucc 653, Int.ofNat 649, Int.negSucc 642, Int.ofNat 629, Int.negSucc 608, Int.ofNat 578,
    Int.negSucc 533, Int.ofNat 476, Int.negSucc 399, Int.ofNat 307, Int.negSucc 196, Int.ofNat 76, Int.ofNat 55, Int.negSucc 181,
    Int.ofNat 300, Int.negSucc 392, Int.ofNat 450, Int.negSucc 465, Int.ofNat 430, Int.negSucc 352, Int.ofNat 234, Int.negSucc 102,
    Int.negSucc 29, Int.ofNat 134, Int.negSucc 198, Int.ofNat 214, Int.negSucc 183, Int.ofNat 127, Int.negSucc 59, Int.ofNat 4,
    Int.ofNat 31, Int.negSucc 45, Int.ofNat 42, Int.negSucc 33, Int.ofNat 21, Int.negSucc 9, Int.ofNat 1, Int.ofNat 3,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 127, Int.negSucc 257, Int.ofNat 251, Int.negSucc 250, Int.ofNat 240, Int.negSucc 232, Int.ofNat 217, Int.negSucc 198,
    Int.ofNat 174, Int.negSucc 141, Int.ofNat 107, Int.negSucc 59, Int.ofNat 16, Int.ofNat 41, Int.negSucc 84, Int.ofNat 140,
    Int.negSucc 169, Int.ofNat 202, Int.negSucc 201, Int.ofNat 194, Int.negSucc 156, Int.ofNat 109, Int.negSucc 48, Int.negSucc 14,
    Int.ofNat 62, Int.negSucc 102, Int.ofNat 106, Int.negSucc 101, Int.ofNat 67, Int.negSucc 33, Int.negSucc 1, Int.ofNat 24,
    Int.negSucc 32, Int.ofNat 31, Int.negSucc 20, Int.ofNat 12, Int.negSucc 2, Int.negSucc 1, Int.ofNat 4, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26, Int.negSucc 49, Int.ofNat 54, Int.negSucc 53, Int.ofNat 58, Int.negSucc 59, Int.ofNat 63, Int.negSucc 66,
    Int.ofNat 68, Int.negSucc 71, Int.ofNat 69, Int.negSucc 71, Int.ofNat 62, Int.negSucc 62, Int.ofNat 45, Int.negSucc 41,
    Int.ofNat 17, Int.negSucc 9, Int.negSucc 14, Int.ofNat 24, Int.negSucc 40, Int.ofNat 47, Int.negSucc 49, Int.ofNat 49,
    Int.negSucc 36, Int.ofNat 29, Int.negSucc 8, Int.ofNat 0, Int.ofNat 14, Int.negSucc 18, Int.ofNat 21, Int.negSucc 19,
    Int.ofNat 12, Int.negSucc 8, Int.ofNat 1, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 81, Int.ofNat 160, Int.negSucc 162, Int.ofNat 160, Int.negSucc 161, Int.ofNat 158, Int.negSucc 155, Int.ofNat 150,
    Int.negSucc 140, Int.ofNat 130, Int.negSucc 111, Int.ofNat 93, Int.negSucc 65, Int.ofNat 40, Int.negSucc 4, Int.negSucc 22,
    Int.ofNat 58, Int.negSucc 79, Int.ofNat 101, Int.negSucc 106, Int.ofNat 105, Int.negSucc 90, Int.ofNat 66, Int.negSucc 39,
    Int.ofNat 6, Int.ofNat 16, Int.negSucc 36, Int.ofNat 41, Int.negSucc 40, Int.ofNat 29, Int.negSucc 17, Int.ofNat 6,
    Int.ofNat 1, Int.negSucc 4, Int.ofNat 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LL_ccc3_M : List (List Int) := st_LL_ccc3_p0 ++ st_LL_ccc3_p1 ++ st_LL_ccc3_p2 ++ st_LL_ccc3_p3 ++ st_LL_ccc3_p4 ++ st_LL_ccc3_p5 ++ st_LL_ccc3_p6 ++ st_LL_ccc3_p7 ++ st_LL_ccc3_p8 ++ st_LL_ccc3_p9
def st_LL_ccc3 : List (List Int) × Nat := (st_LL_ccc3_M, 1383449535112332)
private def c2_LL_3_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1275966036642336118, Int.negSucc 2808192240268132811, Int.ofNat 3157014357492086935, Int.negSucc 2845691455061027639, Int.ofNat 1688607358159578299, Int.negSucc 297203169751522889, Int.negSucc 550600497842927059, Int.ofNat 608827018506910496,
    Int.negSucc 220895578078358717, Int.negSucc 140404411626688712, Int.ofNat 261783019883125276, Int.negSucc 203736277756211625, Int.ofNat 103977150157901936, Int.negSucc 37679350722298242, Int.ofNat 9861111966965593, Int.negSucc 1848686111785886,
    Int.ofNat 225283753971937, Int.negSucc 15295702410843, Int.ofNat 8762100756049, Int.negSucc 855472140844, Int.negSucc 306377900834, Int.negSucc 4629730109399, Int.negSucc 2889000667875, Int.ofNat 11156624505104,
    Int.negSucc 951536315241, Int.negSucc 10104029753225, Int.ofNat 3281376659770, Int.ofNat 6451249198848, Int.negSucc 3718086872040, Int.negSucc 3788979354624, Int.ofNat 3175879468930, Int.ofNat 1717975498230,
    Int.negSucc 1731394799624, Int.negSucc 62365095615, Int.ofNat 285050107516, Int.negSucc 765855642326, Int.ofNat 396807248614, Int.ofNat 821047890530, Int.negSucc 430221853587, Int.negSucc 544842615282,
    Int.ofNat 252623389145, Int.ofNat 276390566539, Int.negSucc 109368822979, Int.negSucc 117398700009, Int.ofNat 39489984277, Int.ofNat 44900360108, Int.negSucc 13523857096, Int.negSucc 16799044240,
    Int.ofNat 5433956181, Int.ofNat 6782481173, Int.negSucc 3239707329, Int.negSucc 3089239294, Int.ofNat 2671657239, Int.ofNat 1380224527, Int.negSucc 2129197111, Int.negSucc 489502893,
    Int.ofNat 1044507006, Int.ofNat 209383302, Int.ofNat 140372142, Int.negSucc 37107539, Int.negSucc 403826599, Int.negSucc 115514448, Int.ofNat 6828116, Int.ofNat 11491637,
    Int.ofNat 58425468, Int.ofNat 28149119, Int.ofNat 18150571, Int.ofNat 10482719, Int.ofNat 3240473, Int.ofNat 1959102, Int.ofNat 352184, Int.ofNat 193863,
    Int.ofNat 13033, Int.ofNat 6976, Int.negSucc 2174, Int.negSucc 703, Int.negSucc 442, Int.negSucc 139, Int.negSucc 47, Int.negSucc 13
],
  [
    Int.negSucc 3342448136065189240, Int.ofNat 6777458222370872032, Int.negSucc 6517914751081769237, Int.ofNat 5044513991171014947, Int.negSucc 2442533593212462133, Int.negSucc 87903063653567755, Int.ofNat 1342621420292299015, Int.negSucc 1154809639427805000,
    Int.ofNat 302333003565840008, Int.ofNat 362854621451362644, Int.negSucc 534419248187334101, Int.ofNat 386397064220901909, Int.negSucc 187129481861763283, Int.ofNat 64341537504225664, Int.negSucc 15791486136136701, Int.ofNat 2700071085531152,
    Int.negSucc 270826627181980, Int.ofNat 8882653510004, Int.negSucc 14404491959754, Int.negSucc 1539861510799, Int.ofNat 3634008497073, Int.ofNat 7458305271214, Int.ofNat 8350412557621, Int.negSucc 20766447231210,
    Int.negSucc 1645088094826, Int.ofNat 23051600431279, Int.negSucc 8205080906581, Int.negSucc 14150029346511, Int.ofNat 8418699127570, Int.ofNat 5119835034249, Int.negSucc 3780092290412, Int.negSucc 1772979455946,
    Int.ofNat 1247729086404, Int.ofNat 2035311298543, Int.negSucc 1074276293756, Int.negSucc 2466952186735, Int.ofNat 1163098148985, Int.ofNat 2015603447988, Int.negSucc 842094420794, Int.negSucc 1198149680245,
    Int.ofNat 427737307857, Int.ofNat 554685887468, Int.negSucc 165637508646, Int.negSucc 207232384195, Int.ofNat 53387123009, Int.ofNat 61883058851, Int.negSucc 16518448122, Int.negSucc 12397307869,
    Int.ofNat 5813607147, Int.negSucc 1062897515, Int.negSucc 2064466831, Int.ofNat 2899797936, Int.ofNat 178865322, Int.negSucc 1183905007, Int.ofNat 513017828, Int.negSucc 1121336691,
    Int.negSucc 372646228, Int.ofNat 2020194930, Int.ofNat 364389700, Int.negSucc 835088795, Int.negSucc 294142295, Int.negSucc 331460496, Int.negSucc 82011485, Int.ofNat 130976552,
    Int.ofNat 61027157, Int.ofNat 71148894, Int.ofNat 37972232, Int.ofNat 16074967, Int.ofNat 9715646, Int.ofNat 2293227, Int.ofNat 1324958, Int.ofNat 171794,
    Int.ofNat 87937, Int.negSucc 2763, Int.negSucc 486, Int.negSucc 2220, Int.negSucc 728, Int.negSucc 300, Int.negSucc 91, Int.negSucc 27
],
  [
    Int.ofNat 3576365513254444974, Int.negSucc 6492586006853876528, Int.ofNat 4618583698577211614, Int.negSucc 1995524138654178117, Int.negSucc 463237953747887126, Int.ofNat 1815338808299860823, Int.negSucc 1758846583696744328, Int.ofNat 826227369444956035,
    Int.ofNat 124932766596474279, Int.negSucc 574015678745523670, Int.ofNat 540940901546062989, Int.negSucc 315636985321369767, Int.ofNat 126602224690705602, Int.negSucc 34519619303586805, Int.ofNat 5797633786901634, Int.negSucc 343173860645323,
    Int.negSucc 115004847230648, Int.ofNat 25049040876915, Int.ofNat 14761674257565, Int.ofNat 1142421940806, Int.ofNat 664486673388, Int.negSucc 8564314806647, Int.negSucc 9779011073654, Int.ofNat 21275599879331,
    Int.ofNat 3520152529585, Int.negSucc 21071491969391, Int.ofNat 2427606494166, Int.ofNat 14652368291472, Int.negSucc 5328309963063, Int.negSucc 8894700623658, Int.ofNat 5525107648325, Int.ofNat 4076924909065,
    Int.negSucc 3113500139978, Int.negSucc 387666572280, Int.ofNat 346642983351, Int.negSucc 1410247438843, Int.ofNat 954484058443, Int.ofNat 1578411269300, Int.negSucc 957699634671, Int.negSucc 1059583359491,
    Int.ofNat 551826897587, Int.ofNat 541494176767, Int.negSucc 236267598583, Int.negSucc 231533873303, Int.ofNat 83835258688, Int.ofNat 89049976671, Int.negSucc 27594712557, Int.negSucc 33454503715,
    Int.ofNat 10357615902, Int.ofNat 13597435389, Int.negSucc 5926038021, Int.negSucc 6322322997, Int.ofNat 5014346527, Int.ofNat 2954222899, Int.negSucc 4186827713, Int.negSucc 1126619174,
    Int.ofNat 2176251350, Int.ofNat 476351544, Int.ofNat 190785910, Int.negSucc 78090782, Int.negSucc 788252025, Int.negSucc 237537877, Int.ofNat 24476586, Int.ofNat 25886173,
    Int.ofNat 114460777, Int.ofNat 56828083, Int.ofNat 35167581, Int.ofNat 20567035, Int.ofNat 6326296, Int.ofNat 3758714, Int.ofNat 694192, Int.ofNat 362435,
    Int.ofNat 26410, Int.ofNat 11948, Int.negSucc 4125, Int.negSucc 1459, Int.negSucc 849, Int.negSucc 272, Int.negSucc 90, Int.negSucc 26
],
  [
    Int.negSucc 448489479681918987, Int.ofNat 51217764893447932, Int.ofNat 1923123067624740636, Int.negSucc 3733166432621960953, Int.ofNat 4256066287070110799, Int.negSucc 3275013389425788678, Int.ofNat 1505711288875736832, Int.ofNat 43951035409582217,
    Int.negSucc 789482062258781594, Int.ofNat 794730855260038460, Int.negSucc 474280501939900365, Int.ofNat 181560036705660047, Int.negSucc 35498064732219271, Int.negSucc 4375527153046470, Int.ofNat 5456628034380311, Int.negSucc 1836655004221754,
    Int.ofNat 363787522027963, Int.negSucc 23857817808323, Int.negSucc 15626401194572, Int.negSucc 6619099457112, Int.ofNat 900755509898, Int.ofNat 5271231609485, Int.ofNat 16420501570884, Int.negSucc 17994124586867,
    Int.negSucc 12361699735985, Int.ofNat 23783927369969, Int.ofNat 52049795047, Int.negSucc 16761667735534, Int.ofNat 3787935105646, Int.ofNat 7559344287769, Int.negSucc 1656278447603, Int.negSucc 3249947670644,
    Int.ofNat 479884175757, Int.ofNat 2612806145349, Int.negSucc 941046785597, Int.negSucc 2536315368963, Int.ofNat 1251283480116, Int.ofNat 1924246038686, Int.negSucc 953101227151, Int.negSucc 1112134125759,
    Int.ofNat 501238003782, Int.ofNat 508307392840, Int.negSucc 203323845312, Int.negSucc 188163153427, Int.ofNat 70389822647, Int.ofNat 55205137646, Int.negSucc 23960872392, Int.negSucc 10118403584,
    Int.ofNat 9264649801, Int.negSucc 2092328961, Int.negSucc 3813028971, Int.ofNat 3687194377, Int.ofNat 1043018615, Int.negSucc 1898500035, Int.ofNat 214737872, Int.negSucc 626646262,
    Int.negSucc 374010133, Int.ofNat 1858111808, Int.ofNat 425670025, Int.negSucc 880994681, Int.negSucc 321515824, Int.negSucc 284981255, Int.negSucc 80085514, Int.ofNat 132358616,
    Int.ofNat 64867720, Int.ofNat 66959363, Int.ofNat 37457564, Int.ofNat 15181969, Int.ofNat 9128753, Int.ofNat 2207842, Int.ofNat 1189581, Int.ofNat 168870,
    Int.ofNat 72992, Int.negSucc 2012, Int.negSucc 1251, Int.negSucc 2036, Int.negSucc 716, Int.negSucc 276, Int.negSucc 85, Int.negSucc 25
],
  [
    Int.negSucc 4372797569569788805, Int.ofNat 8979915230646183680, Int.negSucc 9142691581060266824, Int.ofNat 8198806693624258420, Int.negSucc 5750969054095778049, Int.ofNat 2543043409526811134, Int.ofNat 125854591134247654, Int.negSucc 1414961027427410482,
    Int.ofNat 1417107361322514041, Int.negSucc 819579204084742416, Int.ofNat 261371697219293279, Int.ofNat 11090139646178184, Int.negSucc 63581266556925336, Int.ofNat 37506228443115665, Int.negSucc 12283913666598211, Int.ofNat 2441285516871471,
    Int.negSucc 273405768492094, Int.negSucc 23851027298987, Int.ofNat 18486264296201, Int.ofNat 8959104057314, Int.ofNat 5290469036510, Int.negSucc 3918408454590, Int.negSucc 20722805091437, Int.ofNat 14075901512195,
    Int.ofNat 19435310669852, Int.negSucc 19861320824534, Int.negSucc 10693313444428, Int.ofNat 17530215005871, Int.ofNat 1935917600934, Int.negSucc 11710880104820, Int.ofNat 2392442395484, Int.ofNat 5550862243285,
    Int.negSucc 1752329486124, Int.negSucc 1032542653089, Int.negSucc 422441434332, Int.negSucc 1072965338387, Int.ofNat 1444934958944, Int.ofNat 1379776178002, Int.negSucc 1235732704278, Int.negSucc 957730107413,
    Int.ofNat 680397291928, Int.ofNat 499913113040, Int.negSucc 283317219896, Int.negSucc 217697115021, Int.ofNat 96242945738, Int.ofNat 84864947845, Int.negSucc 28495737098, Int.negSucc 32098207633,
    Int.ofNat 8555661530, Int.ofNat 13226981752, Int.negSucc 4113509181, Int.negSucc 6514335617, Int.ofNat 3898919546, Int.ofNat 3432699111, Int.negSucc 3869907514, Int.negSucc 1548435292,
    Int.ofNat 2383722451, Int.ofNat 659719845, Int.negSucc 68957659, Int.negSucc 99435426, Int.negSucc 723801720, Int.negSucc 254862201, Int.ofNat 53724543, Int.ofNat 35135810,
    Int.ofNat 107016228, Int.ofNat 58110940, Int.ofNat 31994815, Int.ofNat 19338294, Int.ofNat 5902824, Int.ofNat 3302232, Int.ofNat 664539, Int.ofNat 293046,
    Int.ofNat 26994, Int.ofNat 6710, Int.negSucc 3542, Int.negSucc 1571, Int.negSucc 752, Int.negSucc 252, Int.negSucc 80, Int.negSucc 23
],
  [
    Int.ofNat 6155081074523253293, Int.negSucc 11766561628232901125, Int.ofNat 9947242807191997037, Int.negSucc 6719330906996002757, Int.ofNat 2703169803894278751, Int.ofNat 773963655299537128, Int.negSucc 2571005441805316199, Int.ofNat 2551693310663705174,
    Int.negSucc 1521848062433039754, Int.ofNat 468263802834997055, Int.ofNat 97989210541453962, Int.negSucc 213094355940590711, Int.ofNat 134702869537684530, Int.negSucc 50370901823992418, Int.ofNat 11377677606910761, Int.negSucc 1296657150683491,
    Int.negSucc 21567078462179, Int.ofNat 66255916102661, Int.negSucc 8321652706323, Int.negSucc 16168658567806, Int.negSucc 5755571874540, Int.negSucc 4090240386274, Int.ofNat 29338879108723, Int.negSucc 4567201167874,
    Int.negSucc 31865608200002, Int.ofNat 17541131364738, Int.ofNat 17244757769835, Int.negSucc 17024035714822, Int.negSucc 6960701440738, Int.ofNat 10078771936732, Int.ofNat 3632724399359, Int.negSucc 5254579655228,
    Int.negSucc 1543521379656, Int.ofNat 3373063387862, Int.negSucc 480796381298, Int.negSucc 2481553398053, Int.ofNat 1349300090649, Int.ofNat 1641472812938, Int.negSucc 1142444256385, Int.negSucc 893748186994,
    Int.ofNat 635895087926, Int.ofNat 397993425900, Int.negSucc 274869277161, Int.negSucc 145134140450, Int.ofNat 103426383245, Int.ofNat 41336948600, Int.negSucc 38613388282, Int.negSucc 6119209505,
    Int.ofNat 16122397843, Int.negSucc 3548430653, Int.negSucc 7368508614, Int.ofNat 4855172463, Int.ofNat 2900056842, Int.negSucc 3141140337, Int.negSucc 516292779, Int.ofNat 342272652,
    Int.negSucc 295583167, Int.ofNat 1487655083, Int.ofNat 525517227, Int.negSucc 940473630, Int.negSucc 379051246, Int.negSucc 196009522, Int.negSucc 72483958, Int.ofNat 131940168,
    Int.ofNat 72063474, Int.ofNat 59062238, Int.ofNat 36123996, Int.ofNat 13617910, Int.ofNat 7991511, Int.ofNat 2054618, Int.ofNat 946036, Int.ofNat 161907,
    Int.ofNat 47775, Int.negSucc 900, Int.negSucc 2395, Int.negSucc 1724, Int.negSucc 680, Int.negSucc 235, Int.negSucc 74, Int.negSucc 21
],
  [
    Int.negSucc 3109233196906937157, Int.ofNat 5428889246883407802, Int.negSucc 3196781962449716014, Int.ofNat 88547688367352427, Int.ofNat 2800046809450278363, Int.negSucc 4308849742900013191, Int.ofNat 4001298758702357924, Int.negSucc 2470031504567468035,
    Int.ofNat 810169414378741635, Int.ofNat 201534142288887878, Int.negSucc 470512107408137528, Int.ofNat 337146628896858722, Int.negSucc 145816451569295620, Int.ofNat 38420134428395364, Int.negSucc 4687060434762876, Int.negSucc 256308631194746,
    Int.ofNat 160828130010895, Int.negSucc 57779546333500, Int.negSucc 10824987189486, Int.ofNat 17235457863356, Int.ofNat 13638694998622, Int.ofNat 11753867518110, Int.negSucc 31317493301514, Int.negSucc 10079394801079,
    Int.ofNat 40224149474932, Int.negSucc 5447471880255, Int.negSucc 31548190457145, Int.ofNat 13816839943405, Int.ofNat 15359324167936, Int.negSucc 11991337773637, Int.negSucc 4237056535060, Int.ofNat 6152533249839,
    Int.ofNat 1271564930833, Int.negSucc 1478678254828, Int.negSucc 1919426214259, Int.negSucc 653935651825, Int.ofNat 2238484509942, Int.ofNat 1041131320726, Int.negSucc 1631227697565, Int.negSucc 755130762729,
    Int.ofNat 848824691251, Int.ofNat 406428793979, Int.negSucc 340619313816, Int.negSucc 181459745223, Int.ofNat 109263492480, Int.ofNat 71478588498, Int.negSucc 27661186753, Int.negSucc 26744871655,
    Int.ofNat 4852085182, Int.ofNat 11030982406, Int.negSucc 734076207, Int.negSucc 6002927841, Int.ofNat 1693097231, Int.ofNat 3848837924, Int.negSucc 3028560665, Int.negSucc 2152169706,
    Int.ofNat 2546309056, Int.ofNat 987519764, Int.negSucc 459257243, Int.negSucc 165243647, Int.negSucc 599591226, Int.negSucc 275440778, Int.ofNat 91892215, Int.ofNat 51858379,
    Int.ofNat 94065127, Int.ofNat 59228048, Int.ofNat 27434688, Int.ofNat 17214727, Int.ofNat 5312302, Int.ofNat 2615055, Int.ofNat 616886, Int.ofNat 197162,
    Int.ofNat 26712, Int.ofNat 220, Int.negSucc 2801, Int.negSucc 1634, Int.negSucc 618, Int.negSucc 219, Int.negSucc 65, Int.negSucc 19
],
  [
    Int.negSucc 1519210023284204721, Int.ofNat 3484578007660944658, Int.negSucc 4595400823750950851, Int.ofNat 5724764561630599065, Int.negSucc 6049997002074127606, Int.ofNat 5088269340119596879, Int.negSucc 3116008561076011756, Int.ofNat 1015152945978590121,
    Int.ofNat 380995071595690015, Int.negSucc 829007494717542048, Int.ofNat 652258492284229254, Int.negSucc 319175915477015283, Int.ofNat 96922084148983954, Int.negSucc 13238271638607953, Int.negSucc 1536184390917077, Int.ofNat 623486411511034,
    Int.negSucc 28216235641837, Int.ofNat 32620310585454, Int.ofNat 31845528262483, Int.negSucc 14891849287328, Int.negSucc 13606670821182, Int.negSucc 28063255128875, Int.ofNat 32899900075131, Int.ofNat 30717379936714,
    Int.negSucc 47618747397739, Int.negSucc 9111314205347, Int.ofNat 37968462261298, Int.negSucc 4735447114086, Int.negSucc 22964322772493, Int.ofNat 7090230931047, Int.ofNat 12451346356454, Int.negSucc 5280271076455,
    Int.negSucc 5158287932873, Int.ofNat 3271137231352, Int.ofNat 497209900904, Int.negSucc 1859847057266, Int.ofNat 1343460918869, Int.ofNat 978632188034, Int.negSucc 1344705015307, Int.negSucc 468816144524,
    Int.ofNat 799914772317, Int.ofNat 199546879209, Int.negSucc 367275041333, Int.negSucc 72944480349, Int.ofNat 147597943145, Int.ofNat 20798155930, Int.negSucc 58521609356, Int.negSucc 1971778503,
    Int.ofNat 25549184481, Int.negSucc 4068079380, Int.negSucc 12460400774, Int.ofNat 5482283823, Int.ofNat 5816977411, Int.negSucc 4438732051, Int.negSucc 1877517434, Int.ofNat 1671587547,
    Int.ofNat 16104442, Int.ofNat 848371611, Int.ofNat 609233039, Int.negSucc 952641880, Int.negSucc 466487131, Int.negSucc 75977612, Int.negSucc 52540454, Int.ofNat 124636647,
    Int.ofNat 81265761, Int.ofNat 48557885, Int.ofNat 33473963, Int.ofNat 11750631, Int.ofNat 6398932, Int.ofNat 1857015, Int.ofNat 643744, Int.ofNat 149000,
    Int.ofNat 19866, Int.ofNat 11, Int.negSucc 3356, Int.negSucc 1366, Int.negSucc 605, Int.negSucc 186, Int.negSucc 60, Int.negSucc 16
]
]

private def c2_LL_3_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 3598152950186741050, Int.negSucc 7169674449649977751, Int.ofNat 6955753988081711063, Int.negSucc 6239756302621063451, Int.ofNat 4783476383312473327, Int.negSucc 2727521972871008019, Int.ofNat 647828551062165434, Int.ofNat 783706337225580265,
    Int.negSucc 1267105631060897859, Int.ofNat 1028438746127417880, Int.negSucc 549109882454505986, Int.ofNat 186936098807123943, Int.negSucc 28546609650183223, Int.negSucc 5021664422107911, Int.ofNat 2334790784707916, Int.ofNat 243760344348779,
    Int.negSucc 65915424253099, Int.negSucc 46365792273196, Int.negSucc 51271182491513, Int.ofNat 3258691649784, Int.ofNat 14850834022334, Int.ofNat 42739816816417, Int.negSucc 18465842952977, Int.negSucc 57817930944830,
    Int.ofNat 43666041233819, Int.ofNat 34238412794306, Int.negSucc 47220798954439, Int.negSucc 7839330403438, Int.ofNat 30133107491686, Int.negSucc 2611643336344, Int.negSucc 13330500523576, Int.ofNat 2522290252189,
    Int.ofNat 5831806763398, Int.negSucc 489205827266, Int.negSucc 3983437240402, Int.negSucc 488225942191, Int.ofNat 3110522815755, Int.ofNat 599812796686, Int.negSucc 1970043177532, Int.negSucc 422185363017,
    Int.ofNat 963672556196, Int.ofNat 232076839828, Int.negSucc 370103396608, Int.negSucc 105547128410, Int.ofNat 110879040735, Int.ofNat 40160051919, Int.negSucc 22389417336, Int.negSucc 13123521586,
    Int.negSucc 989100136, Int.ofNat 4774968092, Int.ofNat 4182483040, Int.negSucc 3525041306, Int.negSucc 1802848302, Int.ofNat 3539557030, Int.negSucc 1317752331, Int.negSucc 2699242353,
    Int.ofNat 2397348587, Int.ofNat 1446403188, Int.negSucc 890764865, Int.negSucc 310828470, Int.negSucc 404449865, Int.negSucc 284505628, Int.ofNat 124229517, Int.ofNat 76325618,
    Int.ofNat 75928750, Int.ofNat 58724915, Int.ofNat 22440407, Int.ofNat 14198243, Int.ofNat 4667422, Int.ofNat 1805141, Int.ofNat 551270, Int.ofNat 98212,
    Int.ofNat 24391, Int.negSucc 5257, Int.negSucc 2114, Int.negSucc 1553, Int.negSucc 476, Int.negSucc 176, Int.negSucc 49, Int.negSucc 14
],
  [
    Int.negSucc 2408105605960876643, Int.ofNat 4576289830473142420, Int.negSucc 3842745450743300358, Int.ofNat 2627043381664948223, Int.negSucc 1085642166265201128, Int.negSucc 416438398762223477, Int.ofNat 1431187717568056403, Int.negSucc 1703211444825509465,
    Int.ofNat 1350473746527797700, Int.negSucc 757074069490654020, Int.ofNat 279402832286649228, Int.negSucc 45960748439332043, Int.negSucc 11347258272848668, Int.ofNat 6140680494557943, Int.ofNat 767633760956711, Int.negSucc 713819027299004,
    Int.negSucc 186243421074797, Int.ofNat 50157660012219, Int.ofNat 81266578901739, Int.ofNat 16052546090593, Int.negSucc 1003725272373, Int.negSucc 60040188589083, Int.negSucc 5057928430572, Int.ofNat 81763527943245,
    Int.negSucc 26496683789966, Int.negSucc 60975531029514, Int.ofNat 40085513595817, Int.ofNat 29164739818400, Int.negSucc 33523704243577, Int.negSucc 8450789622234, Int.ofNat 20610870020030, Int.ofNat 504906109801,
    Int.negSucc 8962123980071, Int.ofNat 633052408894, Int.ofNat 1656012492751, Int.negSucc 56324006523, Int.ofNat 1216512171993, Int.negSucc 251781437780, Int.negSucc 1476486204621, Int.ofNat 205191284720,
    Int.ofNat 932530356573, Int.negSucc 89689519252, Int.negSucc 449066288815, Int.ofNat 23656387557, Int.ofNat 188569223086, Int.negSucc 2019606105, Int.negSucc 77188417211, Int.negSucc 762753726,
    Int.ofNat 34484299005, Int.negSucc 1516417370, Int.negSucc 17724918129, Int.ofNat 4098442131, Int.ofNat 9390909286, Int.negSucc 4918151258, Int.negSucc 3949201265, Int.ofNat 3033162732,
    Int.ofNat 743127666, Int.negSucc 67253031, Int.ofNat 581755042, Int.negSucc 842268684, Int.negSucc 570013639, Int.ofNat 51805179, Int.negSucc 13084743, Int.ofNat 106012747,
    Int.ofNat 89794656, Int.ofNat 37243388, Int.ofNat 29050311, Int.ofNat 9955071, Int.ofNat 4530583, Int.ofNat 1629587, Int.ofNat 343496, Int.ofNat 128441,
    Int.negSucc 3162, Int.ofNat 311, Int.negSucc 3704, Int.negSucc 1030, Int.negSucc 491, Int.negSucc 138, Int.negSucc 44, Int.negSucc 12
],
  [
    Int.ofNat 195008698551696856, Int.negSucc 210592046720043498, Int.negSucc 288420114365710365, Int.ofNat 979661414476696769, Int.negSucc 1643172826501785397, Int.ofNat 2020938568526896352, Int.negSucc 1947556442574693038, Int.ofNat 1471830872991961269,
    Int.negSucc 839771729035328323, Int.ofNat 324867665104225227, Int.negSucc 54192754529809740, Int.negSucc 19329795136442898, Int.ofNat 11165228332839140, Int.ofNat 1546977551056329, Int.negSucc 2232386070978203, Int.negSucc 175181902377327,
    Int.ofNat 442667005977261, Int.ofNat 99485663717476, Int.negSucc 100341108228292, Int.negSucc 46625120893620, Int.negSucc 21980085057992, Int.ofNat 61680618352378, Int.ofNat 51952573325207, Int.negSucc 99275573050768,
    Int.negSucc 10080863355355, Int.ofNat 87287193320074, Int.negSucc 25997138516076, Int.negSucc 48947474123743, Int.ofNat 28565293072173, Int.ofNat 21105256062772, Int.negSucc 17306874439149, Int.negSucc 8475589804783,
    Int.ofNat 9016923761682, Int.ofNat 3284474652816, Int.negSucc 5344795860445, Int.negSucc 998528501919, Int.ofNat 3394740919842, Int.ofNat 141200862524, Int.negSucc 1906268827505, Int.ofNat 48068124354,
    Int.ofNat 871832656446, Int.negSucc 43379398868, Int.negSucc 317595689830, Int.ofNat 24438798576, Int.ofNat 87252995467, Int.negSucc 16810088476, Int.negSucc 11557750585, Int.ofNat 12614887307,
    Int.negSucc 7471031507, Int.negSucc 7692838591, Int.ofNat 9407970980, Int.ofNat 2354113223, Int.negSucc 6159736823, Int.ofNat 1566043525, Int.ofNat 1417663799, Int.negSucc 2734835798,
    Int.ofNat 1634885383, Int.ofNat 1929913438, Int.negSucc 1208989940, Int.negSucc 558718307, Int.negSucc 148840049, Int.negSucc 260320476, Int.ofNat 134255974, Int.ofNat 105912830,
    Int.ofNat 54729566, Int.ofNat 54933845, Int.ofNat 18006941, Int.ofNat 10477264, Int.ofNat 4035674, Int.ofNat 1008165, Int.ofNat 466374, Int.ofNat 18000,
    Int.ofNat 19564, Int.negSucc 8174, Int.negSucc 1597, Int.negSucc 1307, Int.negSucc 346, Int.negSucc 128, Int.negSucc 34, Int.negSucc 9
],
  [
    Int.ofNat 1008083361858958623, Int.negSucc 2057879109189313284, Int.ofNat 2150836893053415756, Int.negSucc 2207525521323489172, Int.ofNat 2117555656332763046, Int.negSucc 1807615081387312608, Int.ofNat 1304177874639819240, Int.negSucc 742775969076041576,
    Int.ofNat 292202808991446553, Int.negSucc 45413943397292852, Int.negSucc 25240845061724375, Int.ofNat 14208517050885208, Int.ofNat 2812231330263251, Int.negSucc 4309086261033046, Int.ofNat 64828462169559, Int.ofNat 1158094312110972,
    Int.negSucc 124003555959367, Int.negSucc 321164928710735, Int.ofNat 25888752299902, Int.ofNat 76663138711914, Int.ofNat 64958256521381, Int.negSucc 41798817889350, Int.negSucc 104389452580392, Int.ofNat 86096046294344,
    Int.ofNat 65178469061591, Int.negSucc 99721169462548, Int.negSucc 11040422807879, Int.ofNat 70691883714839, Int.negSucc 15182468519543, Int.negSucc 34633801039133, Int.ofNat 16129119312709, Int.ofNat 13211748367043,
    Int.negSucc 8072682246281, Int.negSucc 5353774254849, Int.ofNat 1469487406163, Int.ofNat 3100232896550, Int.ofNat 1237109722318, Int.negSucc 1951415293720, Int.negSucc 1471015247803, Int.ofNat 1012662125887,
    Int.ofNat 940246026643, Int.negSucc 402928035974, Int.negSucc 462222390203, Int.ofNat 115866266001, Int.ofNat 197214684106, Int.negSucc 16449006352, Int.negSucc 80765093687, Int.negSucc 6536574543,
    Int.ofNat 36186765917, Int.ofNat 6216599320, Int.negSucc 19841699150, Int.negSucc 884990173, Int.ofNat 12193922542, Int.negSucc 3385571292, Int.negSucc 6382750001, Int.ofNat 3794721064,
    Int.ofNat 1978964360, Int.negSucc 1122230116, Int.ofNat 321099524, Int.negSucc 552895808, Int.negSucc 651707338, Int.ofNat 151709984, Int.ofNat 48860201, Int.ofNat 75604024,
    Int.ofNat 93635657, Int.ofNat 27343634, Int.ofNat 22766673, Int.ofNat 8454531, Int.ofNat 2651096, Int.ofNat 1372086, Int.ofNat 101235, Int.ofNat 100368,
    Int.negSucc 16571, Int.negSucc 19, Int.negSucc 3345, Int.negSucc 750, Int.negSucc 357, Int.negSucc 95, Int.negSucc 29, Int.negSucc 7
],
  [
    Int.negSucc 983571324954581799, Int.ofNat 1933681321746457604, Int.negSucc 1823740355582150601, Int.ofNat 1616847234174298229, Int.negSucc 1303765732678270823, Int.ofNat 912118066157686595, Int.negSucc 514529918326316435, Int.ofNat 200875630681609122,
    Int.negSucc 25791361854557137, Int.negSucc 24471691887845262, Int.ofNat 12220161139776223, Int.ofNat 4579008688584527, Int.negSucc 5854285066566613, Int.ofNat 185408610379597, Int.ofNat 2049471499010756, Int.negSucc 593129010117166,
    Int.negSucc 574516783826121, Int.ofNat 289139703691095, Int.ofNat 147200037683096, Int.negSucc 45441857768076, Int.negSucc 110281658151806, Int.negSucc 21645446812712, Int.ofNat 155199217819391, Int.negSucc 39411824898442,
    Int.negSucc 124703586696293, Int.ofNat 83717904597903, Int.ofNat 56622822162015, Int.negSucc 74128050029282, Int.negSucc 12398572843611, Int.ofNat 46008596665367, Int.negSucc 2561157729623, Int.negSucc 22908478349135,
    Int.ofNat 4472929173383, Int.ofNat 8824348565960, Int.negSucc 3308239673146, Int.negSucc 1987448295952, Int.ofNat 1975192980538, Int.negSucc 326910886065, Int.negSucc 997773089803, Int.ofNat 623624171620,
    Int.ofNat 418864245092, Int.negSucc 401713470406, Int.negSucc 141680174140, Int.ofNat 200993642443, Int.ofNat 34084278727, Int.negSucc 96270778185, Int.ofNat 361838146, Int.ofNat 49031320613,
    Int.negSucc 9792903560, Int.negSucc 26046887087, Int.ofNat 11628821848, Int.ofNat 12128096314, Int.negSucc 9676203938, Int.negSucc 2885847099, Int.ofNat 4730019838, Int.negSucc 1636474737,
    Int.ofNat 95108135, Int.ofNat 2186833400, Int.negSucc 1216708112, Int.negSucc 884232426, Int.ofNat 118534482, Int.negSucc 180640450, Int.ofNat 110743742, Int.ofNat 133489297,
    Int.ofNat 34670822, Int.ofNat 46665423, Int.ofNat 14793936, Int.ofNat 6498276, Int.ofNat 3412055, Int.ofNat 356651, Int.ofNat 363320, Int.negSucc 30475,
    Int.ofNat 12970, Int.negSucc 8278, Int.negSucc 1240, Int.negSucc 960, Int.negSucc 237, Int.negSucc 83, Int.negSucc 22, Int.negSucc 6
],
  [
    Int.ofNat 514850259364965681, Int.negSucc 991220958049660319, Int.ofNat 878503504379940619, Int.negSucc 702425430839787293, Int.ofNat 487554866295702067, Int.negSucc 273537025088909056, Int.ofNat 104857927378726501, Int.negSucc 9842072815811713,
    Int.negSucc 16264425266252104, Int.ofNat 6115775638624792, Int.ofNat 5734610466226447, Int.negSucc 5558199207104090, Int.negSucc 359324781651548, Int.ofNat 2842852423610524, Int.negSucc 1034827917463525, Int.negSucc 823969770693767,
    Int.ofNat 685486538299660, Int.ofNat 129254076151677, Int.negSucc 242279039430526, Int.negSucc 80128914078837, Int.ofNat 109496518435549, Int.ofNat 125230785209445, Int.negSucc 160000382223555, Int.negSucc 58248451522506,
    Int.ofNat 169072622647678, Int.negSucc 32349704881844, Int.negSucc 107039878808261, Int.ofNat 61105845094829, Int.ofNat 43942810235195, Int.negSucc 44330166648473, Int.negSucc 12532146767708, Int.ofNat 22787382529110,
    Int.ofNat 3561047456933, Int.negSucc 11067390546187, Int.negSucc 2214518419102, Int.ofNat 5985176909425, Int.ofNat 1853060562340, Int.negSucc 3259784859066, Int.negSucc 1274307565872, Int.ofNat 1527590645239,
    Int.ofNat 706082163872, Int.negSucc 564393028301, Int.negSucc 328063251445, Int.ofNat 145806971677, Int.ofNat 132483623762, Int.negSucc 8503638988, Int.negSucc 49466169321, Int.negSucc 20878391809,
    Int.ofNat 20831867938, Int.ofNat 18819582093, Int.negSucc 13557372232, Int.negSucc 9808171662, Int.ofNat 11476022819, Int.ofNat 1094888836, Int.negSucc 8064647442, Int.ofNat 3121147122,
    Int.ofNat 3528268287, Int.negSucc 1969189720, Int.negSucc 261363557, Int.negSucc 98058212, Int.negSucc 649202643, Int.ofNat 185216775, Int.ofNat 125963193, Int.ofNat 39437186,
    Int.ofNat 88517616, Int.ofNat 20733757, Int.ofNat 15205982, Int.ofNat 7222769, Int.ofNat 1059045, Int.ofNat 1079656, Int.negSucc 49279, Int.ofNat 68103,
    Int.negSucc 19911, Int.negSucc 634, Int.negSucc 2516, Int.negSucc 525, Int.negSucc 229, Int.negSucc 61, Int.negSucc 17, Int.negSucc 5
],
  [
    Int.negSucc 173748010102115071, Int.ofNat 327690207304077199, Int.negSucc 272425758086440842, Int.ofNat 193893783278375625, Int.negSucc 110660734558818009, Int.ofNat 42807372466051109, Int.negSucc 3866214134138595, Int.negSucc 6285239270099052,
    Int.ofNat 749538665405626, Int.ofNat 4677839430944501, Int.negSucc 3143088538122268, Int.negSucc 1484638847977368, Int.ofNat 3091031209494051, Int.negSucc 1006200972726789, Int.negSucc 1129402446050765, Int.ofNat 1070303823986168,
    Int.ofNat 56623728647794, Int.negSucc 458328304207860, Int.ofNat 48047882786964, Int.ofNat 221484887440629, Int.ofNat 2019895461273, Int.negSucc 229278239127904, Int.ofNat 85167444135719, Int.ofNat 171371421549919,
    Int.negSucc 157055678722836, Int.negSucc 58492940900470, Int.ofNat 136163516576798, Int.negSucc 14374518759403, Int.negSucc 77045317697103, Int.ofNat 32172623247576, Int.ofNat 32152037128348, Int.negSucc 22720252024812,
    Int.negSucc 11064104498210, Int.ofNat 9494001839834, Int.ofNat 3899477296164, Int.negSucc 1584853310806, Int.negSucc 1728634338653, Int.negSucc 1085724579334, Int.ofNat 844444036025, Int.ofNat 1219169162532,
    Int.negSucc 361134029433, Int.negSucc 743761268957, Int.ofNat 118745883317, Int.ofNat 365961430592, Int.negSucc 24599596752, Int.negSucc 169066011096, Int.ofNat 42838721, Int.ofNat 81936337090,
    Int.negSucc 64852458, Int.negSucc 43666408287, Int.ofNat 5727220228, Int.ofNat 23327988530, Int.negSucc 9198891341, Int.negSucc 9538022739, Int.ofNat 7191745279, Int.ofNat 1061040868,
    Int.negSucc 1975773046, Int.ofNat 1849848714, Int.negSucc 765036116, Int.negSucc 1182156101, Int.ofNat 311119146, Int.negSucc 37645215, Int.ofNat 56455475, Int.ofNat 148052321,
    Int.ofNat 20774635, Int.ofNat 34121321, Int.ofNat 12794135, Int.ofNat 2905294, Int.ofNat 2745848, Int.negSucc 61826, Int.ofNat 250690, Int.negSucc 46699,
    Int.ofNat 6336, Int.negSucc 6468, Int.negSucc 960, Int.negSucc 611, Int.negSucc 152, Int.negSucc 48, Int.negSucc 13, Int.negSucc 3
],
  [
    Int.ofNat 39964553768847550, Int.negSucc 73540084040329344, Int.ofNat 56488889950707210, Int.negSucc 34441414642704737, Int.ofNat 14541044882667030, Int.negSucc 2315423523976687, Int.negSucc 1147401607632057, Int.negSucc 428622827900671,
    Int.ofNat 1687219459896554, Int.negSucc 189420042740061, Int.negSucc 2154627089132526, Int.ofNat 2358591351249518, Int.negSucc 305542082934372, Int.negSucc 1458810490430471, Int.ofNat 1225882143243916, Int.ofNat 74875134512004,
    Int.negSucc 663828709222074, Int.ofNat 214261812246239, Int.ofNat 283795448352338, Int.negSucc 161219507471356, Int.negSucc 217661560530961, Int.ofNat 238256454772610, Int.ofNat 83122030977565, Int.negSucc 255313036424063,
    Int.ofNat 70708861463057, Int.ofNat 153258657097459, Int.negSucc 117994306613963, Int.negSucc 49993621196792, Int.ofNat 88338661845296, Int.ofNat 2618249470936, Int.negSucc 47844759590841, Int.ofNat 7917743504701,
    Int.ofNat 21502972724344, Int.negSucc 7035621504813, Int.negSucc 8291412382304, Int.ofNat 4565132588707, Int.ofNat 2683204263481, Int.negSucc 2472112839267, Int.negSucc 694895423815, Int.ofNat 1077712469072,
    Int.ofNat 122386424526, Int.negSucc 349456114934, Int.ofNat 10754512358, Int.ofNat 59359655655, Int.negSucc 33312931515, Int.ofNat 23985794257, Int.ofNat 29473225514, Int.negSucc 35869342766,
    Int.negSucc 18222547617, Int.ofNat 29790332033, Int.ofNat 5571887532, Int.negSucc 19507886092, Int.ofNat 4034220933, Int.ofNat 7961621196, Int.negSucc 7131908929, Int.ofNat 452762677,
    Int.ofNat 4719650819, Int.negSucc 2111407283, Int.negSucc 1110044072, Int.ofNat 394581731, Int.negSucc 499004588, Int.ofNat 132090965, Int.ofNat 196962878, Int.ofNat 9246231,
    Int.ofNat 72204331, Int.ofNat 17901750, Int.ofNat 7654688, Int.ofNat 6032355, Int.negSucc 13339, Int.ofNat 762956, Int.negSucc 106816, Int.ofNat 37666,
    Int.negSucc 16352, Int.negSucc 1084, Int.negSucc 1591, Int.negSucc 347, Int.negSucc 130, Int.negSucc 36, Int.negSucc 9, Int.negSucc 2
]
]

private def c2_LL_3_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 6146336870226858, Int.ofNat 10879259434200861, Int.negSucc 7298544643270809, Int.ofNat 3169695338111051, Int.negSucc 173783810925445, Int.negSucc 951504763671866, Int.ofNat 803257946763988, Int.negSucc 647443047362567,
    Int.ofNat 1091302398773961, Int.negSucc 1469598046615970, Int.ofNat 811745485021601, Int.ofNat 655744849867440, Int.negSucc 1534312913274981, Int.ofNat 959858102604207, Int.ofNat 290854090123798, Int.negSucc 816343305777908,
    Int.ofNat 303312049746114, Int.ofNat 341987519991683, Int.negSucc 320811584109853, Int.negSucc 151196939028259, Int.ofNat 355762711953411, Int.negSucc 61663165981343, Int.negSucc 280167072262452, Int.ofNat 222892036477853,
    Int.ofNat 89179348482171, Int.negSucc 212397348893257, Int.ofNat 44098830348878, Int.ofNat 116340230857678, Int.negSucc 69766070136691, Int.negSucc 40960935294154, Int.ofNat 46504134151455, Int.ofNat 9818866867263,
    Int.negSucc 23395671637866, Int.negSucc 3088785334251, Int.ofNat 11199516804600, Int.ofNat 2761717155051, Int.negSucc 5506201743641, Int.negSucc 2430141899833, Int.ofNat 2548211461802, Int.ofNat 1602483100815,
    Int.negSucc 986258113925, Int.negSucc 850104809859, Int.ofNat 279153058171, Int.ofNat 392674552594, Int.negSucc 29742553391, Int.negSucc 172112551594, Int.negSucc 28780287983, Int.ofNat 80660642186,
    Int.ofNat 26858711159, Int.negSucc 45330874404, Int.negSucc 11758926163, Int.ofNat 28740602647, Int.negSucc 1521436184, Int.negSucc 15755317395, Int.ofNat 6585786222, Int.ofNat 5010283817,
    Int.negSucc 3716659460, Int.ofNat 631793677, Int.ofNat 95364427, Int.negSucc 1271971466, Int.ofNat 338900913, Int.ofNat 143756851, Int.negSucc 7309496, Int.ofNat 139195853,
    Int.ofNat 16109564, Int.ofNat 19468085, Int.ofNat 11319388, Int.ofNat 314871, Int.ofNat 2011131, Int.negSucc 236903, Int.ofNat 145257, Int.negSucc 40617,
    Int.ofNat 1429, Int.negSucc 4082, Int.negSucc 697, Int.negSucc 337, Int.negSucc 90, Int.negSucc 25, Int.negSucc 7, Int.negSucc 1
],
  [
    Int.ofNat 97721093040182, Int.ofNat 8012263825934, Int.negSucc 478932525853958, Int.ofNat 899707696662730, Int.negSucc 1020037382254758, Int.ofNat 837745509052917, Int.negSucc 552830534814257, Int.ofNat 302359610730003,
    Int.ofNat 16981227145804, Int.negSucc 546240256312618, Int.ofNat 1070837763330815, Int.negSucc 1054138045165088, Int.ofNat 296993665918425, Int.ofNat 611113374567402, Int.negSucc 817504763880741, Int.ofNat 211911156213116,
    Int.ofNat 442172815077251, Int.negSucc 429781280747992, Int.negSucc 105171433605587, Int.ofNat 447323629982233, Int.negSucc 215667496362443, Int.negSucc 243636525543011, Int.ofNat 354250436696323, Int.negSucc 41394313114802,
    Int.negSucc 245522659158931, Int.ofNat 170834538636475, Int.ofNat 79570647292664, Int.negSucc 145413620807395, Int.ofNat 11861070169420, Int.ofNat 78166482936548, Int.negSucc 30948538173386, Int.negSucc 31635196226274,
    Int.ofNat 20435252440282, Int.ofNat 10728887245905, Int.negSucc 7889419548756, Int.negSucc 3505797370839, Int.ofNat 1272353892783, Int.ofNat 1294780937187, Int.ofNat 713236606402, Int.negSucc 552884466917,
    Int.negSucc 794348357420, Int.ofNat 243451893169, Int.ofNat 489649002980, Int.negSucc 103822527062, Int.negSucc 257638493757, Int.ofNat 46929328319, Int.ofNat 133495751696, Int.negSucc 28676155063,
    Int.negSucc 70617368210, Int.ofNat 24855252387, Int.ofNat 34438835046, Int.negSucc 21930108105, Int.negSucc 10794340737, Int.ofNat 13829801944, Int.negSucc 1935372067, Int.negSucc 3664111909,
    Int.ofNat 4490310235, Int.negSucc 1188287727, Int.negSucc 1923550844, Int.ofNat 699561047, Int.negSucc 186911177, Int.ofNat 13934268, Int.ofNat 231738120, Int.negSucc 3301990,
    Int.ofNat 46960109, Int.ofNat 17399171, Int.ofNat 1678280, Int.ofNat 4658708, Int.negSucc 501441, Int.ofNat 459358, Int.negSucc 98771, Int.ofNat 14985,
    Int.negSucc 10354, Int.negSucc 1134, Int.negSucc 854, Int.negSucc 210, Int.negSucc 65, Int.negSucc 19, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.negSucc 51490873005459, Int.ofNat 104354772971330, Int.negSucc 127193991852045, Int.ofNat 205748022065611, Int.negSucc 346031771933758, Int.ofNat 508396127152636, Int.negSucc 637316530249305, Int.ofNat 704042870496858,
    Int.negSucc 689349692921318, Int.ofNat 529007049739339, Int.negSucc 139921042651068, Int.negSucc 396986638069931, Int.ofNat 741170033391915, Int.negSucc 547255507424688, Int.negSucc 82091935330751, Int.ofNat 570691726892888,
    Int.negSucc 438658316975465, Int.negSucc 144207680198239, Int.ofNat 534273159395011, Int.negSucc 330282954833135, Int.negSucc 200945162402641, Int.ofNat 454495339659034, Int.negSucc 191809666135950, Int.negSucc 219536226580331,
    Int.ofNat 292526642060675, Int.negSucc 22954360667100, Int.negSucc 182750861008733, Int.ofNat 103362234338580, Int.ofNat 66173106364665, Int.negSucc 82940888961434, Int.negSucc 10883193682983, Int.ofNat 45385069314569,
    Int.negSucc 4548616370163, Int.negSucc 20578029514233, Int.ofNat 5842618507469, Int.ofNat 8384822649572, Int.negSucc 3858336825131, Int.negSucc 3203736029619, Int.ofNat 1856695161475, Int.ofNat 1177860216684,
    Int.negSucc 630892436442, Int.negSucc 416351352873, Int.ofNat 95276445469, Int.ofNat 135284430318, Int.ofNat 63713164170, Int.negSucc 38281632338, Int.negSucc 79961527082, Int.ofNat 13053599777,
    Int.ofNat 59955460611, Int.negSucc 13625445803, Int.negSucc 35247160340, Int.ofNat 18209200847, Int.ofNat 12850194337, Int.negSucc 16320294895, Int.ofNat 1326167302, Int.ofNat 8420351063,
    Int.negSucc 3864328105, Int.negSucc 1313591512, Int.ofNat 1002402246, Int.negSucc 985212454, Int.ofNat 175051547, Int.ofNat 300315701, Int.negSucc 48192280, Int.ofNat 104526326,
    Int.ofNat 19114794, Int.ofNat 6325656, Int.ofNat 9468121, Int.negSucc 981016, Int.ofNat 1265927, Int.negSucc 233887, Int.ofNat 65005, Int.negSucc 25906,
    Int.negSucc 986, Int.negSucc 2127, Int.negSucc 450, Int.negSucc 164, Int.negSucc 48, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.ofNat 236927957724323, Int.negSucc 467111136875121, Int.ofNat 446516151817315, Int.negSucc 408210161946944, Int.ofNat 341940327477672, Int.negSucc 233975551561059, Int.ofNat 79596233927969, Int.ofNat 112067707240969,
    Int.negSucc 315276489543265, Int.ofNat 488582306675949, Int.negSucc 549520177998082, Int.ofNat 394886614246688, Int.ofNat 3920235749818, Int.negSucc 456692421751187, Int.ofNat 616424258599905, Int.negSucc 283118542319125,
    Int.negSucc 306492301082990, Int.ofNat 628660394272145, Int.negSucc 377020157464864, Int.negSucc 201857992016316, Int.ofNat 533811633340973, Int.negSucc 317306395087799, Int.negSucc 169139894870932, Int.ofNat 383904398728243,
    Int.negSucc 151756741055275, Int.negSucc 171759635793411, Int.ofNat 204114367650508, Int.ofNat 2608899642173, Int.negSucc 122738023574692, Int.ofNat 46042180245542, Int.ofNat 49151001015682, Int.negSucc 36798249681247,
    Int.negSucc 16395351020932, Int.ofNat 20467789330444, Int.ofNat 6953926902621, Int.negSucc 10206896472640, Int.negSucc 4358104413954, Int.ofNat 4761340774093, Int.ofNat 2817586649204, Int.negSucc 1958659628467,
    Int.negSucc 1588429986409, Int.ofNat 647287863567, Int.ofNat 790780119419, Int.negSucc 138439434844, Int.negSucc 371224336418, Int.negSucc 8494284415, Int.ofNat 179583114188, Int.ofNat 26007756445,
    Int.negSucc 96430770721, Int.negSucc 9461411845, Int.ofNat 55052919592, Int.negSucc 7670884222, Int.negSucc 26779468534, Int.ofNat 12937930105, Int.ofNat 6845907065, Int.negSucc 6997969989,
    Int.ofNat 2042769559, Int.ofNat 578958856, Int.negSucc 2202230345, Int.ofNat 617320193, Int.ofNat 201188296, Int.negSucc 102349890, Int.ofNat 208172868, Int.ofNat 4738746,
    Int.ofNat 19976846, Int.ofNat 16575507, Int.negSucc 1662485, Int.ofNat 3108069, Int.negSucc 535562, Int.ofNat 219026, Int.negSucc 63639, Int.ofNat 2539,
    Int.negSucc 5245, Int.negSucc 868, Int.negSucc 397, Int.negSucc 114, Int.negSucc 29, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 186413660100726, Int.negSucc 378925278253365, Int.ofNat 398209697059841, Int.negSucc 423587035385381, Int.ofNat 449418016883091, Int.negSucc 459627364705057, Int.ofNat 438066669823860, Int.negSucc 360239259563952,
    Int.ofNat 212243403245475, Int.ofNat 11452629583871, Int.negSucc 281143755456455, Int.ofNat 521930208671812, Int.negSucc 597935828021843, Int.ofNat 386290826487473, Int.ofNat 89449083048603, Int.negSucc 568942553349407,
    Int.ofNat 690149849889542, Int.negSucc 312691827532457, Int.negSucc 292414083110293, Int.ofNat 619842053773660, Int.negSucc 398811144859195, Int.negSucc 133917034972578, Int.ofNat 448202449533652, Int.negSucc 271731446438343,
    Int.negSucc 125047149789154, Int.ofNat 281147998640215, Int.negSucc 90573318912412, Int.negSucc 130043263116775, Int.ofNat 118683361393321, Int.ofNat 22556634108793, Int.negSucc 73491643133511, Int.ofNat 11733954175531,
    Int.ofNat 33030365220557, Int.negSucc 10812793677838, Int.negSucc 12563234687349, Int.ofNat 3910011266065, Int.ofNat 4615433909061, Int.negSucc 165718433132, Int.negSucc 1824309404066, Int.negSucc 760193387838,
    Int.ofNat 788623021501, Int.ofNat 641497386705, Int.negSucc 356729377016, Int.negSucc 383044357221, Int.ofNat 169305369181, Int.ofNat 207668186191, Int.negSucc 92076286026, Int.negSucc 108474756570,
    Int.ofNat 61541214358, Int.ofNat 49491815370, Int.negSucc 44321253975, Int.negSucc 12108704075, Int.ofNat 25473300190, Int.negSucc 6435988106, Int.negSucc 7050056657, Int.ofNat 8403278743,
    Int.negSucc 1665688265, Int.negSucc 3118830763, Int.ofNat 1390558829, Int.negSucc 326642602, Int.negSucc 88704977, Int.ofNat 356674391, Int.negSucc 43766490, Int.ofNat 54903046,
    Int.ofNat 23712491, Int.negSucc 2031911, Int.ofNat 6845824, Int.negSucc 1175137, Int.ofNat 637111, Int.negSucc 152644, Int.ofNat 18529, Int.negSucc 12812,
    Int.negSucc 1427, Int.negSucc 940, Int.negSucc 252, Int.negSucc 71, Int.negSucc 22, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 34768960899641, Int.ofNat 57083083011772, Int.negSucc 17727212627139, Int.negSucc 47871811771057, Int.ofNat 141334556469007, Int.negSucc 258066454131066, Int.ofNat 390201178254758, Int.negSucc 516506965645122,
    Int.ofNat 605979472031683, Int.negSucc 613587353716054, Int.ofNat 495053204519311, Int.negSucc 223185330350596, Int.negSucc 171711375655830, Int.ofNat 568234747704418, Int.negSucc 764800413122120, Int.ofNat 589996939881007,
    Int.negSucc 73220086648070, Int.negSucc 491287458856594, Int.ofNat 707104893609115, Int.negSucc 406686477582158, Int.negSucc 163672990150355, Int.ofNat 515589692612170, Int.negSucc 366984208362913, Int.negSucc 73697982157098,
    Int.ofNat 332838539347051, Int.negSucc 190676778896100, Int.negSucc 99462515178744, Int.ofNat 180867998740742, Int.negSucc 32876961010576, Int.negSucc 91926813598364, Int.ofNat 54479316556851, Int.ofNat 30953763482835,
    Int.negSucc 36558488946350, Int.negSucc 5575585761770, Int.ofNat 18213737725866, Int.negSucc 1242500036954, Int.negSucc 7725265515980, Int.ofNat 1559210463044, Int.ofNat 2986907496458, Int.negSucc 647188549691,
    Int.negSucc 1099381416301, Int.ofNat 47326478525, Int.ofNat 393774799194, Int.ofNat 150369572813, Int.negSucc 141726175080, Int.negSucc 156099228467, Int.ofNat 60872545686, Int.ofNat 110466274063,
    Int.negSucc 42207087353, Int.negSucc 62301232394, Int.ofNat 38899385005, Int.ofNat 22503935431, Int.negSucc 29977849517, Int.ofNat 1586949107, Int.ofNat 14347656990, Int.negSucc 6496983830,
    Int.negSucc 2041219930, Int.ofNat 2169657593, Int.negSucc 1567517006, Int.ofNat 165479081, Int.ofNat 488204744, Int.negSucc 141176933, Int.ofNat 132624452, Int.ofNat 23084728,
    Int.ofNat 26454, Int.ofNat 13491414, Int.negSucc 2440515, Int.ofNat 1658931, Int.negSucc 355724, Int.ofNat 72630, Int.negSucc 30882, Int.negSucc 1653,
    Int.negSucc 2193, Int.negSucc 521, Int.negSucc 165, Int.negSucc 54, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 359116185448161, Int.ofNat 718981263956275, Int.negSucc 716337473860981, Int.ofNat 706846946691061, Int.negSucc 677238309356754, Int.ofNat 616341554897176, Int.negSucc 505424483774301, Int.ofNat 333546898765428,
    Int.negSucc 93215388798454, Int.negSucc 199125921202888, Int.ofNat 503074713697247, Int.negSucc 740713314239583, Int.ofNat 813870238026127, Int.negSucc 637685997885044, Int.ofNat 208483326983789, Int.ofNat 333147414610920,
    Int.negSucc 725590675901951, Int.ofNat 718928663164588, Int.negSucc 288796615692394, Int.negSucc 289995650972998, Int.ofNat 597106131536968, Int.negSucc 413460194444555, Int.negSucc 62262448918613, Int.ofNat 381712589337689,
    Int.negSucc 279176766515041, Int.negSucc 54159674773474, Int.ofNat 226901684479445, Int.negSucc 106792765270578, Int.negSucc 81966552034173, Int.ofNat 100888145900067, Int.ofNat 4438100560466, Int.negSucc 55337851322200,
    Int.ofNat 14692444002370, Int.ofNat 25494538642817, Int.negSucc 12791834337649, Int.negSucc 12033338540728, Int.ofNat 7543671864287, Int.ofNat 6098916832625, Int.negSucc 3568256630782, Int.negSucc 3103783440844,
    Int.ofNat 1347360834822, Int.ofNat 1511891483187, Int.negSucc 369232272511, Int.negSucc 713396649908, Int.ofNat 41653223676, Int.ofNat 343960250419, Int.ofNat 23541350804, Int.negSucc 179082623540,
    Int.negSucc 9339141409, Int.ofNat 97698074562, Int.negSucc 14261642934, Int.negSucc 45993379225, Int.ofNat 21894910102, Int.ofNat 11654943138, Int.negSucc 12624037221, Int.ofNat 3206796350,
    Int.ofNat 1913766058, Int.negSucc 3507947761, Int.ofNat 910322175, Int.ofNat 415365733, Int.negSucc 271778248, Int.ofNat 281256594, Int.negSucc 2409993, Int.ofNat 10603805,
    Int.ofNat 23462615, Int.negSucc 4713049, Int.ofNat 3926340, Int.negSucc 802120, Int.ofNat 229754, Int.negSucc 73010, Int.ofNat 379, Int.negSucc 5070,
    Int.negSucc 1001, Int.negSucc 369, Int.negSucc 122, Int.negSucc 27, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10250322015385, Int.ofNat 38973356057861, Int.negSucc 92273638084577, Int.ofNat 181866261325888, Int.negSucc 303388331906033, Int.ofNat 451774711088986, Int.negSucc 611822221698967, Int.ofNat 760617598880207,
    Int.negSucc 862697063510626, Int.ofNat 874340864532227, Int.negSucc 754012221887875, Int.ofNat 477004143111837, Int.negSucc 67014955265912, Int.negSucc 391302251253799, Int.ofNat 742194795152622, Int.negSucc 822232730538722,
    Int.ofNat 545475485517320, Int.negSucc 13921891320491, Int.negSucc 491692551568550, Int.ofNat 658951517221654, Int.negSucc 379298321344481, Int.negSucc 120662467664880, Int.ofNat 439081623344182, Int.negSucc 335514815781762,
    Int.negSucc 28225094316094, Int.ofNat 264382225811879, Int.negSucc 177693885058932, Int.negSucc 56169845640632, Int.ofNat 143514549207729, Int.negSucc 41484788802560, Int.negSucc 61303306953398, Int.ofNat 46899562177333,
    Int.ofNat 17046869281314, Int.negSucc 27843338336248, Int.negSucc 4395293821635, Int.ofNat 13241894850057, Int.ofNat 2487498850658, Int.negSucc 5822476022655, Int.negSucc 2000463343785, Int.ofNat 2499822617511,
    Int.ofNat 1343151365804, Int.negSucc 1057665597438, Int.negSucc 763264333297, Int.ofNat 451427607986, Int.ofNat 399331258650, Int.negSucc 211604596266, Int.negSucc 200368483546, Int.ofNat 121120013762,
    Int.ofNat 89310891898, Int.negSucc 79713370932, Int.negSucc 23336227648, Int.ofNat 45683826843, Int.negSucc 8946157739, Int.negSucc 14757296443, Int.ofNat 13329303575, Int.negSucc 1180648038,
    Int.negSucc 5283286506, Int.ofNat 2320087736, Int.negSucc 222579660, Int.negSucc 340493233, Int.ofNat 517650840, Int.negSucc 80777759, Int.ofNat 43852135, Int.ofNat 34734921,
    Int.negSucc 8226074, Int.ofNat 8500647, Int.negSucc 1743732, Int.ofNat 639263, Int.negSucc 168314, Int.ofNat 10694, Int.negSucc 11633, Int.negSucc 1760,
    Int.negSucc 803, Int.negSucc 259, Int.negSucc 62, Int.negSucc 22, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_3_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 472408775380202, Int.negSucc 945668028639009, Int.ofNat 945513483528029, Int.negSucc 938114525447939, Int.ofNat 911781970678980, Int.negSucc 852364213882654, Int.ofNat 742189170883188, Int.negSucc 567092695615192,
    Int.ofNat 318364791283085, Int.negSucc 5884322633862, Int.negSucc 338801516681561, Int.ofNat 651337249555581, Int.negSucc 847141167474622, Int.ofNat 837843991700536, Int.negSucc 580999727035445, Int.ofNat 122922585574130,
    Int.ofNat 374517899486695, Int.negSucc 683104999998583, Int.ofNat 630087007714281, Int.negSucc 234506318556059, Int.negSucc 252443089777881, Int.ofNat 498714750735384, Int.negSucc 343684094051984, Int.negSucc 42147181097283,
    Int.ofNat 300395677644478, Int.negSucc 227602819759209, Int.negSucc 33272507767270, Int.ofNat 175532836726126, Int.negSucc 90010187299003, Int.negSucc 56489425219172, Int.ofNat 81570006799044, Int.negSucc 3678958342083,
    Int.negSucc 41923833695937, Int.ofNat 14677995471501, Int.ofNat 15639555316230, Int.negSucc 9596800445577, Int.negSucc 4801524116369, Int.ofNat 4262722478781, Int.ofNat 1589600041597, Int.negSucc 1546314612973,
    Int.negSucc 806435541138, Int.ofNat 504629119335, Int.ofNat 537501767960, Int.negSucc 164899112366, Int.negSucc 356410528125, Int.ofNat 71173548373, Int.ofNat 219597386288, Int.negSucc 56506263788,
    Int.negSucc 120182257588, Int.ofNat 57826470219, Int.ofNat 47814214060, Int.negSucc 47513480606, Int.negSucc 3751631469, Int.ofNat 24408871289, Int.negSucc 8857008265, Int.negSucc 4680599315,
    Int.ofNat 4138118923, Int.negSucc 1897243820, Int.negSucc 115035167, Int.ofNat 801701152, Int.negSucc 244276354, Int.ofNat 127178148, Int.ofNat 39404191, Int.negSucc 12261503,
    Int.ofNat 16851449, Int.negSucc 3640523, Int.ofNat 1615259, Int.negSucc 376754, Int.ofNat 45664, Int.negSucc 26386, Int.negSucc 2756, Int.negSucc 1710,
    Int.negSucc 518, Int.negSucc 135, Int.negSucc 51, Int.negSucc 8, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 79946658910952, Int.ofNat 142015098659981, Int.negSucc 87883847636909, Int.negSucc 2442628301194, Int.ofNat 128027309038299, Int.negSucc 284592634199049, Int.ofNat 461619371659110, Int.negSucc 640865093861896,
    Int.ofNat 792237902517547, Int.negSucc 878688643305205, Int.ofNat 856777151839684, Int.negSucc 696369275605448, Int.ofNat 390657106699825, Int.ofNat 14410106867324, Int.negSucc 422143986358748, Int.ofNat 691999821903192,
    Int.negSucc 702623788403624, Int.ofNat 421731235948591, Int.ofNat 34878381913125, Int.negSucc 427620940057100, Int.ofNat 529201853209487, Int.negSucc 284107237783010, Int.negSucc 108964911267360, Int.ofNat 341442628735187,
    Int.negSucc 251074873954283, Int.negSucc 27375350467831, Int.ofNat 198874377963864, Int.negSucc 129304945208699, Int.negSucc 44066290462971, Int.ofNat 108427679451382, Int.negSucc 29611300075812, Int.negSucc 48747786777328,
    Int.ofNat 36618773043397, Int.ofNat 12287057472623, Int.negSucc 24091235470463, Int.ofNat 530912554204, Int.ofNat 12806914662128, Int.negSucc 2336472596611, Int.negSucc 6161882048012, Int.ofNat 1292575175349,
    Int.ofNat 2822169056234, Int.negSucc 361201103167, Int.negSucc 1278049689799, Int.negSucc 21970031400, Int.ofNat 600011101930, Int.ofNat 87999962047, Int.negSucc 306686559974, Int.negSucc 46595597843,
    Int.ofNat 167653672388, Int.negSucc 4705538809, Int.negSucc 82907293035, Int.ofNat 28134034102, Int.ofNat 25707193160, Int.negSucc 20673003292, Int.ofNat 1626154245, Int.ofNat 5168587591,
    Int.negSucc 4889780900, Int.ofNat 797220607, Int.ofNat 956930147, Int.negSucc 505573714, Int.ofNat 304326701, Int.ofNat 18684982, Int.negSucc 13199344, Int.ofNat 30464688,
    Int.negSucc 7265370, Int.ofNat 3762072, Int.negSucc 816837, Int.ofNat 145528, Int.negSucc 58772, Int.negSucc 3517, Int.negSucc 3598, Int.negSucc 977,
    Int.negSucc 280, Int.negSucc 110, Int.negSucc 20, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 418316467229445, Int.ofNat 839542907224055, Int.negSucc 849961470717614, Int.ofNat 858816123521586, Int.negSucc 860544417101029, Int.ofNat 838554977972953, Int.negSucc 781558927655288, Int.ofNat 669835864486482,
    Int.negSucc 496022638114514, Int.ofNat 254166896224535, Int.ofNat 36049081645965, Int.negSucc 339919617352289, Int.ofNat 592680021695144, Int.negSucc 722604927145347, Int.ofNat 667206215192011, Int.negSucc 412347929744954,
    Int.ofNat 24766066970636, Int.ofNat 354956338465860, Int.negSucc 550116531487947, Int.ofNat 460182876164048, Int.negSucc 131171221690369, Int.negSucc 227882335084695, Int.ofNat 378202081346912, Int.negSucc 235670898694290,
    Int.negSucc 54035673904949, Int.ofNat 225127247936566, Int.negSucc 155150361716985, Int.negSucc 33607026977200, Int.ofNat 127732660100993, Int.negSucc 57361403324106, Int.negSucc 45852712870988, Int.ofNat 55891731571123,
    Int.ofNat 1289134048578, Int.negSucc 33164590461022, Int.ofNat 9924318318833, Int.ofNat 17091526893063, Int.negSucc 8337134001756, Int.negSucc 8579844699437, Int.ofNat 4718055297419, Int.ofNat 4237253606304,
    Int.negSucc 2181115166526, Int.negSucc 2038058040488, Int.ofNat 895640899146, Int.ofNat 965931033413, Int.negSucc 368706484435, Int.negSucc 457896725006, Int.ofNat 185999805393, Int.ofNat 207335182545,
    Int.negSucc 121050154389, Int.negSucc 71276591558, Int.ofNat 76005479980, Int.ofNat 2153217897, Int.negSucc 30996691575, Int.ofNat 16295697418, Int.ofNat 2898428824, Int.negSucc 8675769279,
    Int.ofNat 2858213939, Int.ofNat 576359153, Int.negSucc 808284940, Int.ofNat 628811515, Int.negSucc 62340597, Int.negSucc 662047, Int.ofNat 49667935, Int.negSucc 13775868,
    Int.ofNat 8140971, Int.negSucc 1713801, Int.ofNat 401038, Int.negSucc 127662, Int.negSucc 2358, Int.negSucc 7524, Int.negSucc 1741, Int.negSucc 554,
    Int.negSucc 225, Int.negSucc 44, Int.negSucc 17, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 143652409967090, Int.negSucc 274839031748753, Int.ofNat 234286803091291, Int.negSucc 167330541319783, Int.ofNat 70690928977899, Int.ofNat 52251717532234, Int.negSucc 198958379142915, Int.ofNat 357109854351198,
    Int.negSucc 509728084298850, Int.ofNat 629579961976872, Int.negSucc 684540550665851, Int.ofNat 644174345663441, Int.negSucc 488647264558775, Int.ofNat 229088332713949, Int.ofNat 89585220747469, Int.negSucc 377889612848000,
    Int.ofNat 536551117786280, Int.negSucc 488199400797016, Int.ofNat 240452159655045, Int.ofNat 97441795520017, Int.negSucc 348741607334918, Int.ofNat 368064935397177, Int.negSucc 157991742167272, Int.negSucc 120731849158518,
    Int.ofNat 252936413351840, Int.negSucc 157357999159183, Int.negSucc 42022217949979, Int.ofNat 146770679488750, Int.negSucc 80944322488843, Int.negSucc 40351559717878, Int.ofNat 73998868016959, Int.negSucc 15984553410232,
    Int.negSucc 35959333228277, Int.ofNat 23042060707093, Int.ofNat 13234815953942, Int.negSucc 14943232197971, Int.negSucc 4822594247404, Int.ofNat 7728769987940, Int.ofNat 2108578506220, Int.negSucc 3738694993277,
    Int.negSucc 1031252447071, Int.ofNat 1807514443689, Int.ofNat 488793338961, Int.negSucc 898472743581, Int.negSucc 201421797092, Int.ofNat 466321922975, Int.ofNat 47149457150, Int.negSucc 244611157739,
    Int.ofNat 32747475772, Int.ofNat 110255460882, Int.negSucc 55683466852, Int.negSucc 27068173486, Int.ofNat 37769138835, Int.negSucc 6197125330, Int.negSucc 11129864689, Int.ofNat 6300698548,
    Int.negSucc 1022471271, Int.negSucc 951371920, Int.ofNat 1135510095, Int.negSucc 256785526, Int.ofNat 48831320, Int.ofNat 71174445, Int.negSucc 24614060, Int.ofNat 16442345,
    Int.negSucc 3479688, Int.ofNat 1001297, Int.negSucc 268847, Int.ofNat 5419, Int.negSucc 15652, Int.negSucc 2945, Int.negSucc 1055, Int.negSucc 435,
    Int.negSucc 92, Int.negSucc 38, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 278273468268156, Int.negSucc 561320840436168, Int.ofNat 573901948278903, Int.negSucc 591382008379952, Int.ofNat 607235615244530, Int.negSucc 613398052006188, Int.ofNat 598693822108279, Int.negSucc 551445441704730,
    Int.ofNat 460623199573153, Int.negSucc 319985716197988, Int.ofNat 133014774531835, Int.ofNat 83244535217693, Int.negSucc 293810699330604, Int.ofNat 451460264392377, Int.negSucc 504448530537403, Int.ofNat 421144265776395,
    Int.negSucc 208538049050649, Int.negSucc 68221012384956, Int.ofNat 301455076288555, Int.negSucc 381921582085678, Int.ofNat 265563120621131, Int.negSucc 19324565377924, Int.negSucc 203726726744057, Int.ofNat 256940295427181,
    Int.negSucc 120779400138039, Int.negSucc 76358458242155, Int.ofNat 164486469939088, Int.negSucc 88117591735343, Int.negSucc 43720811675216, Int.ofNat 91375594805945, Int.negSucc 32342729330599, Int.negSucc 38170968308148,
    Int.ofNat 38440276085299, Int.ofNat 4362702785069, Int.negSucc 21730711561150, Int.ofNat 5075848969454, Int.ofNat 9098813002027, Int.negSucc 4578801619640, Int.negSucc 3569814778670, Int.ofNat 2591740998244,
    Int.ofNat 1632583163411, Int.negSucc 1292622766594, Int.negSucc 887104853328, Int.ofNat 657905643291, Int.ofNat 492239066929, Int.negSucc 373381966723, Int.negSucc 239039006757, Int.ofNat 233446391949,
    Int.ofNat 75751270743, Int.negSucc 136230969500, Int.ofNat 8595323279, Int.ofNat 56210693532, Int.negSucc 25021111549, Int.negSucc 8025352028, Int.ofNat 10573936670, Int.negSucc 4680577626,
    Int.negSucc 504716444, Int.ofNat 1776899159, Int.negSucc 628938541, Int.ofNat 180389478, Int.ofNat 83922118, Int.negSucc 40959008, Int.ofNat 31077096, Int.negSucc 6839425,
    Int.ofNat 2311576, Int.negSucc 546793, Int.ofNat 31365, Int.negSucc 32260, Int.negSucc 4754, Int.negSucc 1948, Int.negSucc 791, Int.negSucc 182,
    Int.negSucc 82, Int.negSucc 11, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 129485892321927, Int.ofNat 250851618531497, Int.negSucc 227853175513482, Int.ofNat 187262128933412, Int.negSucc 129420737119759, Int.ofNat 52485945092883, Int.ofNat 41278413766077, Int.negSucc 147903180539439,
    Int.ofNat 258195432758856, Int.negSucc 356908364682853, Int.ofNat 425806883138836, Int.negSucc 441236470836250, Int.ofNat 388345107248562, Int.negSucc 258396280903374, Int.ofNat 71197784728728, Int.ofNat 135452677372315,
    Int.negSucc 296372738277031, Int.ofNat 352108992608202, Int.negSucc 270599749070241, Int.ofNat 78498640291092, Int.ofNat 132099806420131, Int.negSucc 252393266653959, Int.ofNat 210435455237331, Int.negSucc 44229803494275,
    Int.negSucc 122734183599571, Int.ofNat 168279139755114, Int.negSucc 70646327546676, Int.negSucc 59829344079969, Int.ofNat 102656441798975, Int.negSucc 38795890911904, Int.negSucc 43621387733761, Int.ofNat 52071498878229,
    Int.negSucc 2855211866442, Int.negSucc 28603740508979, Int.ofNat 16450540652028, Int.ofNat 9202832785555, Int.negSucc 13661674869245, Int.negSucc 1331184282287, Int.ofNat 8022544540389, Int.negSucc 317953268940,
    Int.negSucc 4056078372488, Int.ofNat 243792290561, Int.ofNat 1943197591856, Int.negSucc 77531536014, Int.negSucc 935610061183, Int.ofNat 54158019655, Int.ofNat 452922232408, Int.negSucc 84457121787,
    Int.negSucc 195181270149, Int.ofNat 88541941177, Int.ofNat 51934564536, Int.negSucc 52598371908, Int.ofNat 6405134401, Int.ofNat 13612269526, Int.negSucc 10991634044, Int.ofNat 1242075777,
    Int.ofNat 2317476873, Int.negSucc 1230770264, Int.ofNat 469275170, Int.ofNat 63150257, Int.negSucc 62300509, Int.ofNat 55043774, Int.negSucc 13016233, Int.ofNat 4986752,
    Int.negSucc 1071871, Int.ofNat 101301, Int.negSucc 65408, Int.negSucc 7361, Int.negSucc 3527, Int.negSucc 1355, Int.negSucc 341, Int.negSucc 164,
    Int.negSucc 24, Int.negSucc 10, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 155425672581613, Int.ofNat 315132100244694, Int.negSucc 323626184328684, Int.ofNat 338352707994732, Int.negSucc 352082391938862, Int.ofNat 364436942812425, Int.negSucc 364701852605766, Int.ofNat 350653844805188,
    Int.negSucc 309893184437108, Int.ofNat 242382169937718, Int.negSucc 141595298910700, Int.ofNat 18824345263371, Int.ofNat 114782794337285, Int.negSucc 230412131080957, Int.ofNat 299434390169851, Int.negSucc 294700203779283,
    Int.ofNat 204812491182671, Int.negSucc 53058578710039, Int.negSucc 114061123399091, Int.ofNat 221858618495389, Int.negSucc 222110180996027, Int.ofNat 109669045513968, Int.ofNat 50757672966265, Int.negSucc 156757895747697,
    Int.ofNat 145566277997105, Int.negSucc 31403030209680, Int.negSucc 82302925055315, Int.ofNat 102833782825350, Int.negSucc 31703017689578, Int.negSucc 50908579609594, Int.ofNat 59553009407569, Int.negSucc 5126168266003,
    Int.negSucc 34409097217139, Int.ofNat 24328380034475, Int.ofNat 8978626852952, Int.negSucc 21097910369284, Int.ofNat 1918558125509, Int.ofNat 12818277845457, Int.negSucc 3589002363278, Int.negSucc 6518589006865,
    Int.ofNat 2456772717189, Int.ofNat 3001506764055, Int.negSucc 1317115004567, Int.negSucc 1305406349025, Int.ofNat 683380085560, Int.ofNat 525703288112, Int.negSucc 379031098518, Int.negSucc 159553762813,
    Int.ofNat 203860915203, Int.negSucc 226338386, Int.negSucc 79788397923, Int.ofNat 37161938142, Int.ofNat 11188008516, Int.negSucc 19548647856, Int.ofNat 5235763365, Int.ofNat 2198948661,
    Int.negSucc 2055977233, Int.ofNat 1024717719, Int.negSucc 36637163, Int.negSucc 83614653, Int.ofNat 91393889, Int.negSucc 23980588, Int.ofNat 10116658, Int.negSucc 2024120,
    Int.ofNat 268407, Int.negSucc 129439, Int.negSucc 10975, Int.negSucc 6328, Int.negSucc 2194, Int.negSucc 601, Int.negSucc 314, Int.negSucc 49,
    Int.negSucc 21, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77590358146964, Int.negSucc 150300280628161, Int.ofNat 139341522846493, Int.negSucc 117817307738348, Int.ofNat 88616803017066, Int.negSucc 47674460899854, Int.negSucc 1687837508111, Int.ofNat 60389710811530,
    Int.negSucc 122359067844279, Int.ofNat 181874311621227, Int.negSucc 228730997138613, Int.ofNat 250346552368965, Int.negSucc 237482173798803, Int.ofNat 180712609974130, Int.negSucc 87339380402011, Int.negSucc 30386420589596,
    Int.ofNat 137605921724110, Int.negSucc 202079226610508, Int.ofNat 192768853311253, Int.negSucc 108120151436006, Int.negSucc 17369399806984, Int.ofNat 125865581488084, Int.negSucc 154533408593012, Int.ofNat 91656077616376,
    Int.ofNat 20763940042841, Int.negSucc 100895701283120, Int.ofNat 90539361936327, Int.negSucc 12963138269697, Int.negSucc 58542657428715, Int.ofNat 59804063265532, Int.negSucc 3399070946094, Int.negSucc 38114345714918,
    Int.ofNat 27937420638278, Int.ofNat 8569385777678, Int.negSucc 24542061005297, Int.ofNat 5033615977255, Int.ofNat 14531062139421, Int.negSucc 6933026765836, Int.negSucc 6986489034168, Int.ofNat 4926160990885,
    Int.ofNat 2891028187847, Int.negSucc 2806698029667, Int.negSucc 1019920200944, Int.ofNat 1453425421622, Int.ofNat 247151336323, Int.negSucc 712834845976, Int.ofNat 46736225492, Int.ofNat 306899508588,
    Int.negSucc 119475832936, Int.negSucc 85705247807, Int.ofNat 84460441859, Int.negSucc 3246782089, Int.negSucc 27960335775, Int.ofNat 12463317879, Int.ofNat 417096058, Int.negSucc 2971793290,
    Int.ofNat 1982293940, Int.negSucc 288239798, Int.negSucc 90759465, Int.ofNat 142151738, Int.negSucc 42744370, Int.ofNat 19382822, Int.negSucc 3683958, Int.ofNat 634088,
    Int.negSucc 248350, Int.negSucc 15743, Int.negSucc 11341, Int.negSucc 3371, Int.negSucc 1003, Int.negSucc 563, Int.negSucc 98, Int.negSucc 45,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 79616673757610, Int.negSucc 161040526711855, Int.ofNat 165605495923896, Int.negSucc 172708207079109, Int.ofNat 180133545060541, Int.negSucc 186545222424025, Int.ofNat 187988340760831, Int.negSucc 182214474240959,
    Int.ofNat 164114898010237, Int.negSucc 132318623827794, Int.ofNat 83736060203905, Int.negSucc 22310764208617, Int.negSucc 47401922167038, Int.ofNat 111976337106288, Int.negSucc 157708665148747, Int.ofNat 168086534009807,
    Int.negSucc 134576335422288, Int.ofNat 61004875092049, Int.ofNat 32530781138386, Int.negSucc 110356630308812, Int.ofNat 139061317086572, Int.negSucc 100784112925524, Int.ofNat 14768108592839, Int.ofNat 70789471065204,
    Int.negSucc 103197088319533, Int.ofNat 62756075311406, Int.ofNat 14461754478812, Int.negSucc 66374175061773, Int.ofNat 53425436485039, Int.ofNat 2595588739215, Int.negSucc 40859279327105, Int.ofNat 29506987249188,
    Int.ofNat 8175186168044, Int.negSucc 25605334572234, Int.ofNat 7897491589025, Int.ofNat 12945533511448, Int.negSucc 9589820815141, Int.negSucc 4506390258283, Int.ofNat 6649633040166, Int.ofNat 837502590696,
    Int.negSucc 3774551625672, Int.ofNat 330214343497, Int.ofNat 1917990173041, Int.negSucc 544255241401, Int.negSucc 867975609360, Int.ofNat 465513756303, Int.ofNat 304525449032, Int.negSucc 304419275568,
    Int.negSucc 37320707348, Int.ofNat 139329640656, Int.negSucc 37855656799, Int.negSucc 30996496726, Int.ofNat 23594174944, Int.negSucc 4523041316, Int.negSucc 3640434484, Int.ofNat 3478742363,
    Int.negSucc 795419043, Int.negSucc 54248658, Int.ofNat 206688685, Int.negSucc 73643532, Int.ofNat 35184127, Int.negSucc 6468922, Int.ofNat 1377577, Int.negSucc 459708,
    Int.negSucc 21502, Int.negSucc 20362, Int.negSucc 4948, Int.negSucc 1581, Int.negSucc 955, Int.negSucc 183, Int.negSucc 91, Int.negSucc 7,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 31274257637497, Int.ofNat 60977440391655, Int.negSucc 55162290118580, Int.ofNat 45804949544318, Int.negSucc 31683159289197, Int.ofNat 13321512807441, Int.ofNat 9761942689085, Int.negSucc 36450615978695,
    Int.ofNat 65020485699042, Int.negSucc 92720397550926, Int.ofNat 114380302733278, Int.negSucc 125799130708760, Int.ofNat 119907215334425, Int.negSucc 95201913327932, Int.ofNat 49708359266894, Int.ofNat 7608571271767,
    Int.negSucc 65785184478014, Int.ofNat 105588072182493, Int.negSucc 111387352503636, Int.ofNat 77324575933618, Int.negSucc 11767644821020, Int.negSucc 54947743114045, Int.ofNat 92167208305087, Int.negSucc 76496986545771,
    Int.ofNat 17791663573637, Int.ofNat 43985371961791, Int.negSucc 68660754979040, Int.ofNat 38220409441656, Int.ofNat 15579540235579, Int.negSucc 43944519818525, Int.ofNat 28697347169100, Int.ofNat 9776115185088,
    Int.negSucc 27715446350939, Int.ofNat 10516786129391, Int.ofNat 10836296398301, Int.negSucc 12006616903362, Int.ofNat 69642005240, Int.ofNat 7428815446484, Int.negSucc 3221858734509, Int.negSucc 3652304383912,
    Int.ofNat 2904195461355, Int.ofNat 1584726773666, Int.negSucc 1899163301480, Int.negSucc 561789051146, Int.ofNat 1078838142522, Int.ofNat 73578721433, Int.negSucc 524119439771, Int.ofNat 105652576376,
    Int.ofNat 181405196772, Int.negSucc 100762555177, Int.negSucc 20412470506, Int.ofNat 38543439416, Int.negSucc 14502520903, Int.negSucc 3456989720, Int.ofNat 5608211063, Int.negSucc 1690833427,
    Int.ofNat 77412555, Int.ofNat 279813472, Int.negSucc 122504016, Int.ofNat 60668793, Int.negSucc 10973031, Int.ofNat 2792407, Int.negSucc 818392, Int.negSucc 27170,
    Int.negSucc 36512, Int.negSucc 7029, Int.negSucc 2353, Int.negSucc 1522, Int.negSucc 326, Int.negSucc 175, Int.negSucc 15, Int.negSucc 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38304064389152, Int.ofNat 76350008255396, Int.negSucc 78672081208192, Int.ofNat 79889526116569, Int.negSucc 82912573819754, Int.ofNat 82985230662798, Int.negSucc 83127970278630, Int.ofNat 77299243559288,
    Int.negSucc 69064806864050, Int.ofNat 51886063918551, Int.negSucc 30818567585177, Int.ofNat 1347425681809, Int.ofNat 28809149675586, Int.negSucc 58745304109266, Int.ofNat 79170208067979, Int.negSucc 83887008905333,
    Int.ofNat 69550496061974, Int.negSucc 33142017788613, Int.negSucc 11822209707195, Int.ofNat 56278467353282, Int.negSucc 76565978336321, Int.ofNat 64824237532888, Int.negSucc 23473107076446, Int.negSucc 30000491953205,
    Int.ofNat 60082059853395, Int.negSucc 53803322095199, Int.ofNat 12160083422904, Int.ofNat 33258728319098, Int.negSucc 44109079644095, Int.ofNat 20936559601314, Int.ofNat 15736134022100, Int.negSucc 31221104274420,
    Int.ofNat 11224954271080, Int.ofNat 11906377849525, Int.negSucc 14854947947498, Int.ofNat 4037968280831, Int.ofNat 8199239958848, Int.negSucc 8286825866198, Int.negSucc 2670191888837, Int.ofNat 6470740222375,
    Int.ofNat 270609193183, Int.negSucc 3740366610478, Int.ofNat 414135769399, Int.ofNat 1817171088150, Int.negSucc 497268252000, Int.negSucc 724300366391, Int.ofNat 380219963862, Int.ofNat 181734184190,
    Int.negSucc 197824613513, Int.ofNat 14011761893, Int.ofNat 56143126712, Int.negSucc 31494893320, Int.negSucc 1543206714, Int.ofNat 8368813350, Int.negSucc 3125908601, Int.ofNat 382297580,
    Int.ofNat 350163643, Int.negSucc 196544451, Int.ofNat 99602889, Int.negSucc 18001058, Int.ofNat 5323051, Int.negSucc 1398922, Int.negSucc 29600, Int.negSucc 64917,
    Int.negSucc 9831, Int.negSucc 3313, Int.negSucc 2278, Int.negSucc 553, Int.negSucc 321, Int.negSucc 29, Int.negSucc 13, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5721185343924, Int.negSucc 12292224616370, Int.ofNat 8296996026649, Int.negSucc 5821135272820, Int.negSucc 1417119524417, Int.ofNat 7531937169492, Int.negSucc 17741357901325, Int.ofNat 26961965625190,
    Int.negSucc 38061596643814, Int.ofNat 47311861353409, Int.negSucc 53802249411305, Int.ofNat 56345525524759, Int.negSucc 49981738716630, Int.ofNat 38310008623987, Int.negSucc 15029382569257, Int.negSucc 9250107149575,
    Int.ofNat 37051653927000, Int.negSucc 53636451333364, Int.ofNat 56592588342075, Int.negSucc 40794798369304, Int.ofNat 7179037939919, Int.ofNat 26308944243307, Int.negSucc 51793454290558, Int.ofNat 47963124782989,
    Int.negSucc 19556800546282, Int.negSucc 17205093381718, Int.ofNat 43744491609794, Int.negSucc 34513651734665, Int.ofNat 3808569170132, Int.ofNat 24416312774185, Int.negSucc 31446663364609, Int.ofNat 7178378194925,
    Int.ofNat 17146140063393, Int.negSucc 17271920524930, Int.ofNat 4290405583284, Int.ofNat 10111337931374, Int.negSucc 12425917656273, Int.negSucc 1919347279141, Int.ofNat 10358991945216, Int.negSucc 1619855550504,
    Int.negSucc 5886058910182, Int.ofNat 2028867477808, Int.ofNat 2600531889255, Int.negSucc 1448868742115, Int.negSucc 851408582709, Int.ofNat 806002731280, Int.ofNat 111872406887, Int.negSucc 330602411866,
    Int.ofNat 82001415643, Int.ofNat 74161559400, Int.negSucc 57110076127, Int.ofNat 3161379487, Int.ofNat 11619783853, Int.negSucc 5251696142, Int.ofNat 963850909, Int.ofNat 399738196,
    Int.negSucc 303862459, Int.ofNat 156022306, Int.negSucc 28583926, Int.ofNat 9588984, Int.negSucc 2294781, Int.negSucc 21763, Int.negSucc 113413, Int.negSucc 13833,
    Int.negSucc 4423, Int.negSucc 3192, Int.negSucc 890, Int.negSucc 559, Int.negSucc 56, Int.negSucc 28, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16286525735732, Int.negSucc 31724244726033, Int.ofNat 32750285539825, Int.negSucc 31699194406273, Int.ofNat 32538600902676, Int.negSucc 30181326641574, Int.ofNat 29682571976656, Int.negSucc 24319652622951,
    Int.ofNat 20762440237752, Int.negSucc 10872595366547, Int.ofNat 3107669395023, Int.ofNat 10589410776788, Int.negSucc 20663453901134, Int.ofNat 32373523804537, Int.negSucc 37652080532901, Int.ofNat 36802790693818,
    Int.negSucc 28494072578331, Int.ofNat 9504526230779, Int.ofNat 9818711468687, Int.negSucc 31677536198465, Int.ofNat 39374596401788, Int.negSucc 34096495954053, Int.ofNat 13684574900447, Int.ofNat 15880268173630,
    Int.negSucc 33050694718989, Int.ofNat 35283995064813, Int.negSucc 13709026128786, Int.negSucc 16028528617126, Int.ofNat 28906432658200, Int.negSucc 23089663345406, Int.negSucc 2178807202611, Int.ofNat 23004761477821,
    Int.negSucc 16668002262771, Int.negSucc 409255329397, Int.ofNat 13047995475168, Int.negSucc 13537113288610, Int.negSucc 2633613558262, Int.ofNat 13536079958887, Int.negSucc 3151532485566, Int.negSucc 8068770023537,
    Int.ofNat 3920551153099, Int.ofNat 3382654777940, Int.negSucc 2699839418064, Int.negSucc 885195492904, Int.ofNat 1371769724194, Int.negSucc 42608226260, Int.negSucc 495307643320, Int.ofNat 189248178002,
    Int.ofNat 89842980737, Int.negSucc 92077215466, Int.ofNat 11686210354, Int.ofNat 15075910848, Int.negSucc 8191826905, Int.ofNat 1940071693, Int.ofNat 405425920, Int.negSucc 452406721,
    Int.ofNat 233660817, Int.negSucc 43954648, Int.ofNat 16378185, Int.negSucc 3613206, Int.ofNat 9528, Int.negSucc 193084, Int.negSucc 19941, Int.negSucc 5618,
    Int.negSucc 4171, Int.negSucc 1358, Int.negSucc 925, Int.negSucc 104, Int.negSucc 55, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3105865381267, Int.negSucc 4603049586448, Int.ofNat 7346579034529, Int.negSucc 6936501520239, Int.ofNat 10673098336286, Int.negSucc 11440940541661, Int.ofNat 15698584207178, Int.negSucc 17266708418863,
    Int.ofNat 20790852910181, Int.negSucc 21974892169901, Int.ofNat 22395394521430, Int.negSucc 21045023055574, Int.ofNat 15557915476792, Int.negSucc 9747209779407, Int.negSucc 2004312639643, Int.ofNat 10700195597398,
    Int.negSucc 22351995394023, Int.ofNat 26185521109141, Int.negSucc 25443894450698, Int.ofNat 16293154069361, Int.ofNat 839750095414, Int.negSucc 15512966621458, Int.ofNat 28566246054069, Int.negSucc 25446276587924,
    Int.ofNat 11168390583340, Int.ofNat 8423016304033, Int.negSucc 26042335770514, Int.ofNat 22882887133783, Int.negSucc 6979914262354, Int.negSucc 12551663624999, Int.ofNat 23781742618921, Int.negSucc 11045710159696,
    Int.negSucc 8011802725948, Int.ofNat 15116347320052, Int.negSucc 10515477750456, Int.negSucc 5129995481525, Int.ofNat 14869848444167, Int.negSucc 3322687532864, Int.negSucc 9928002473214, Int.ofNat 5466715350460,
    Int.ofNat 4157981645333, Int.negSucc 4030992055783, Int.negSucc 860576054200, Int.ofNat 2027534169559, Int.negSucc 269506582511, Int.negSucc 683029607777, Int.ofNat 333793755174, Int.ofNat 100925283423,
    Int.negSucc 135813356425, Int.ofNat 24707858712, Int.ofNat 18360031361, Int.negSucc 12010839177, Int.ofNat 3420892117, Int.ofNat 343019749, Int.negSucc 648463867, Int.ofNat 335214073,
    Int.negSucc 65459876, Int.ofNat 26590621, Int.negSucc 5464386, Int.ofNat 85717, Int.negSucc 318272, Int.negSucc 29631, Int.negSucc 6850, Int.negSucc 5049,
    Int.negSucc 1966, Int.negSucc 1452, Int.negSucc 183, Int.negSucc 105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5249122702143, Int.ofNat 9914006972360, Int.negSucc 10196503614278, Int.ofNat 9082428896661, Int.negSucc 9062444720419, Int.ofNat 6993041206211, Int.negSucc 6460801578830, Int.ofNat 2952107114315,
    Int.negSucc 1623006636903, Int.negSucc 3468552761903, Int.ofNat 5560549598406, Int.negSucc 11275815103041, Int.ofNat 13110296944237, Int.negSucc 16643611679485, Int.ofNat 15896117069159, Int.negSucc 13326289803585,
    Int.ofNat 7972271320184, Int.ofNat 1650511287803, Int.negSucc 9104924212717, Int.ofNat 18246851647646, Int.negSucc 18950924638540, Int.ofNat 15080467000331, Int.negSucc 4324172455850, Int.negSucc 10573501958413,
    Int.ofNat 18147596279964, Int.negSucc 19826082652512, Int.ofNat 8136907507774, Int.ofNat 8645787138669, Int.negSucc 17221249778008, Int.ofNat 16670022238610, Int.negSucc 1722843169660, Int.negSucc 14102651787253,
    Int.ofNat 13948302900878, Int.negSucc 4163575601757, Int.negSucc 8288358103809, Int.ofNat 13583822387878, Int.negSucc 1700505611161, Int.negSucc 11018566201339, Int.ofNat 6025660885008, Int.ofNat 4916205841089,
    Int.negSucc 5126314737056, Int.negSucc 860384775615, Int.ofNat 2686250360713, Int.negSucc 525157476598, Int.negSucc 880833848874, Int.ofNat 503706445444, Int.ofNat 106798400020, Int.negSucc 186211398112,
    Int.ofNat 42185858839, Int.ofNat 21113256089, Int.negSucc 16682919110, Int.ofNat 5475215878, Int.ofNat 193454614, Int.negSucc 894864547, Int.ofNat 461567360, Int.negSucc 94384905,
    Int.ofNat 41117722, Int.negSucc 7945131, Int.ofNat 237337, Int.negSucc 505714, Int.negSucc 44963, Int.negSucc 8122, Int.negSucc 5611, Int.negSucc 2696,
    Int.negSucc 2161, Int.negSucc 308, Int.negSucc 191, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3824225006147, Int.ofNat 6381166317288, Int.negSucc 7924539095709, Int.ofNat 6942872418062, Int.negSucc 8637337215303, Int.ofNat 7861006385368, Int.negSucc 9378721097880, Int.ofNat 8603771278618,
    Int.negSucc 9311243991395, Int.ofNat 8167975356799, Int.negSucc 7158280000812, Int.ofNat 5210284722474, Int.negSucc 1767734413521, Int.negSucc 1006476396901, Int.ofNat 6267643095802, Int.negSucc 8607161463045,
    Int.ofNat 12529595769144, Int.negSucc 11685110525734, Int.ofNat 9653744597472, Int.negSucc 4040855510807, Int.negSucc 4260196169997, Int.ofNat 10005174692561, Int.negSucc 15157004234350, Int.ofNat 11880371098490,
    Int.negSucc 4261404705587, Int.negSucc 5667026412804, Int.ofNat 14840894890118, Int.negSucc 13003316023931, Int.ofNat 4765673230337, Int.ofNat 6718219944485, Int.negSucc 14871553489288, Int.ofNat 8855479374272,
    Int.ofNat 2917455876193, Int.negSucc 10140304530772, Int.ofNat 9740881144373, Int.ofNat 1200439991121, Int.negSucc 10908539192592, Int.ofNat 5248117014521, Int.ofNat 5575715036590, Int.negSucc 5667789257571,
    Int.negSucc 975264981417, Int.ofNat 3236973391181, Int.negSucc 742360862169, Int.negSucc 1072917409377, Int.ofNat 677310558181, Int.ofNat 109243939709, Int.negSucc 239712718937, Int.ofNat 63071133502,
    Int.ofNat 23131978478, Int.negSucc 22067110388, Int.ofNat 8094026981, Int.negSucc 49956707, Int.negSucc 1189278157, Int.ofNat 611155643, Int.negSucc 131684905, Int.ofNat 60657854,
    Int.negSucc 11118443, Int.ofNat 502202, Int.negSucc 772493, Int.negSucc 68378, Int.negSucc 9556, Int.negSucc 5641, Int.negSucc 3492, Int.negSucc 3047,
    Int.negSucc 497, Int.negSucc 332, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 593060383599, Int.negSucc 949326037650, Int.ofNat 924542131039, Int.negSucc 314193611979, Int.ofNat 102494367565, Int.ofNat 1012182466332, Int.negSucc 1350823885469, Int.ofNat 3038412718360,
    Int.negSucc 3395441271929, Int.ofNat 5489706414703, Int.negSucc 5603409078862, Int.ofNat 7465465781400, Int.negSucc 6837296340738, Int.ofNat 7268766091475, Int.negSucc 5324873897531, Int.ofNat 3134121538296,
    Int.ofNat 29660024130, Int.negSucc 4413579523451, Int.ofNat 6899369734183, Int.negSucc 9885435953988, Int.ofNat 8383270436073, Int.negSucc 5422554876288, Int.negSucc 336785587266, Int.ofNat 7198955762809,
    Int.negSucc 9932666186670, Int.ofNat 10011820034616, Int.negSucc 3515261697910, Int.negSucc 5144331406032, Int.ofNat 9810239066245, Int.negSucc 9911862167984, Int.ofNat 1827167546368, Int.ofNat 7653990266818,
    Int.negSucc 9233628743090, Int.ofNat 4431880902211, Int.ofNat 4110680251133, Int.negSucc 9381649406215, Int.ofNat 3289512668235, Int.ofNat 5957611130345, Int.negSucc 5453048343582, Int.negSucc 1248322851819,
    Int.ofNat 3568348217995, Int.negSucc 850763066789, Int.negSucc 1241303449383, Int.ofNat 826567150228, Int.ofNat 112222171319, Int.negSucc 291645721500, Int.ofNat 85220690222, Int.ofNat 24475174636,
    Int.negSucc 27895258360, Int.ofNat 11160412047, Int.negSucc 375341541, Int.negSucc 1523046546, Int.ofNat 779615626, Int.negSucc 177643807, Int.ofNat 85489048, Int.negSucc 14991925,
    Int.ofNat 919961, Int.negSucc 1132786, Int.negSucc 102226, Int.negSucc 11409, Int.negSucc 5008, Int.negSucc 4266, Int.negSucc 4055, Int.negSucc 771,
    Int.negSucc 553, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2333822812137, Int.negSucc 3971609925030, Int.ofNat 4647045799934, Int.negSucc 3923934022300, Int.ofNat 4515351188818, Int.negSucc 3709862057223, Int.ofNat 4061385588195, Int.negSucc 3091846153773,
    Int.ofNat 2954040208753, Int.negSucc 1758511424488, Int.ofNat 867067669477, Int.ofNat 491854254413, Int.negSucc 2178608613811, Int.ofNat 3339120103349, Int.negSucc 5250398737064, Int.ofNat 5431766686749,
    Int.negSucc 6178905929418, Int.ofNat 4518730496615, Int.negSucc 2676350631914, Int.negSucc 534347929506, Int.ofNat 4241972351071, Int.negSucc 6234708354740, Int.ofNat 7616490698353, Int.negSucc 4996361513278,
    Int.ofNat 840788165833, Int.ofNat 4055109647105, Int.negSucc 8129290299943, Int.ofNat 6841880604425, Int.negSucc 2481901129637, Int.negSucc 3717845568257, Int.ofNat 8292296066643, Int.negSucc 5724075324296,
    Int.negSucc 586433490480, Int.ofNat 5700809539622, Int.negSucc 6640699881555, Int.ofNat 784601965114, Int.ofNat 5843703886016, Int.negSucc 4485988446232, Int.negSucc 1636305513985, Int.ofNat 3597765546629,
    Int.negSucc 802904640498, Int.negSucc 1366437630598, Int.ofNat 923161721177, Int.ofNat 120522252682, Int.negSucc 336759018276, Int.ofNat 105619545421, Int.ofNat 25482167073, Int.negSucc 33778319886,
    Int.ofNat 14438959552, Int.negSucc 749482005, Int.negSucc 1880949837, Int.ofNat 959828239, Int.negSucc 231520289, Int.ofNat 115243468, Int.negSucc 19498980, Int.ofNat 1522927,
    Int.negSucc 1593717, Int.negSucc 148098, Int.negSucc 14061, Int.negSucc 3742, Int.negSucc 4897, Int.negSucc 5080, Int.negSucc 1147, Int.negSucc 885,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 801781724224, Int.negSucc 1663309227879, Int.ofNat 1739233493289, Int.negSucc 1977732652403, Int.ofNat 2129728360305, Int.negSucc 2566142509982, Int.ofNat 2705677390785, Int.negSucc 3301481850465,
    Int.ofNat 3289338626337, Int.negSucc 3890872484008, Int.ofNat 3528240632354, Int.negSucc 3819740760654, Int.ofNat 2899734338576, Int.negSucc 2463808092740, Int.ofNat 953169287389, Int.ofNat 417161446232,
    Int.negSucc 2056079614417, Int.ofNat 3795873641681, Int.negSucc 4416740296877, Int.ofNat 4947092920457, Int.negSucc 3387036876475, Int.ofNat 1371975107944, Int.ofNat 1628332310314, Int.negSucc 4568609440316,
    Int.ofNat 5376119914270, Int.negSucc 4768896845333, Int.ofNat 1222403262231, Int.ofNat 3043245112089, Int.negSucc 5422265108379, Int.ofNat 5392358274708, Int.negSucc 1309795502776, Int.negSucc 3710896863260,
    Int.ofNat 5338476219363, Int.negSucc 3344116127287, Int.negSucc 1425632845230, Int.ofNat 5100457834219, Int.negSucc 2994220309003, Int.negSucc 2014236767304, Int.ofNat 3298083848987, Int.negSucc 594972461456,
    Int.negSucc 1428804668608, Int.ofNat 945778983346, Int.ofNat 137654766353, Int.negSucc 369876508335, Int.ofNat 120923209085, Int.ofNat 26669162163, Int.negSucc 39234965213, Int.ofNat 17594059714,
    Int.negSucc 1120250892, Int.negSucc 2242102834, Int.ofNat 1142358179, Int.negSucc 291275208, Int.ofNat 148745190, Int.negSucc 24487131, Int.ofNat 2324618, Int.negSucc 2151060,
    Int.negSucc 206133, Int.negSucc 17917, Int.negSucc 2094, Int.negSucc 5259, Int.negSucc 5960, Int.negSucc 1636, Int.negSucc 1360, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1028434229202, Int.ofNat 1752192219684, Int.negSucc 1974231134990, Int.ofNat 1580769963795, Int.negSucc 1696569122120, Int.ofNat 1189899776243, Int.negSucc 1144941605184, Int.ofNat 505708122344,
    Int.negSucc 232040698390, Int.negSucc 511945338256, Int.ofNat 1042747084290, Int.negSucc 1755013927535, Int.ofNat 2434005596688, Int.negSucc 2818605876364, Int.ofNat 3299240471714, Int.negSucc 2953805919312,
    Int.ofNat 2704532259064, Int.negSucc 1420498988847, Int.ofNat 160831173728, Int.ofNat 1528395111668, Int.negSucc 3074944483751, Int.ofNat 3667981133558, Int.negSucc 3708230013622, Int.ofNat 1994106545034,
    Int.ofNat 258939064879, Int.negSucc 2660691659691, Int.ofNat 4340465603834, Int.negSucc 3561443066439, Int.ofNat 1272846583749, Int.ofNat 1936695399124, Int.negSucc 4293712923353, Int.ofNat 3406182830524,
    Int.negSucc 384570759072, Int.negSucc 2675537231501, Int.ofNat 3791741960823, Int.negSucc 1356736996445, Int.negSucc 2226882145616, Int.ofNat 2712040608000, Int.negSucc 272213367977, Int.negSucc 1412512313403,
    Int.ofNat 886352872041, Int.ofNat 163859591713, Int.negSucc 386624847204, Int.ofNat 128215061463, Int.ofNat 28525297159, Int.negSucc 43743206706, Int.ofNat 20239039518, Int.negSucc 1424770603,
    Int.negSucc 2581911964, Int.ofNat 1316212763, Int.negSucc 353489604, Int.ofNat 183975006, Int.negSucc 29717229, Int.ofNat 3308825, Int.negSucc 2785857, Int.negSucc 274515,
    Int.negSucc 23264, Int.negSucc 512, Int.negSucc 5252, Int.negSucc 6497, Int.negSucc 2241, Int.negSucc 2009, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 902460533724, Int.ofNat 1811402696102, Int.negSucc 1856459404080, Int.ofNat 1926702732804, Int.negSucc 1989124432012, Int.ofNat 2111199855522, Int.negSucc 2130219704393, Int.ofNat 2257785381499,
    Int.negSucc 2142301496734, Int.ofNat 2183188616948, Int.negSucc 1825300509537, Int.ofNat 1649547103161, Int.negSucc 979947068923, Int.ofNat 483238456399, Int.ofNat 415740736339, Int.negSucc 1167023703086,
    Int.ofNat 1935026256716, Int.negSucc 2541951916129, Int.ofNat 2576707389284, Int.negSucc 2387033736118, Int.ofNat 1307977690855, Int.negSucc 65687078258, Int.negSucc 1465785540151, Int.ofNat 2711128206426,
    Int.negSucc 2917985343677, Int.ofNat 2318295860684, Int.negSucc 452554243183, Int.negSucc 1642566034781, Int.ofNat 2902691897954, Int.negSucc 2893815950699, Int.ofNat 990346364718, Int.ofNat 1500180331469,
    Int.negSucc 2755813779366, Int.ofNat 2196754523443, Int.ofNat 31770687810, Int.negSucc 2161961681307, Int.ofNat 1946469498550, Int.ofNat 84758413430, Int.negSucc 1310494928652, Int.ofNat 753112714971,
    Int.ofNat 195217145404, Int.negSucc 384181234414, Int.ofNat 125769084973, Int.ofNat 31282136466, Int.negSucc 46810908829, Int.ofNat 22007903568, Int.negSucc 1602011828, Int.negSucc 2874778464,
    Int.ofNat 1469799867, Int.negSucc 413561771, Int.ofNat 218207373, Int.negSucc 34875859, Int.ofNat 4422884, Int.negSucc 3463112, Int.negSucc 349397, Int.negSucc 30103,
    Int.ofNat 467, Int.negSucc 4835, Int.negSucc 6496, Int.negSucc 2946, Int.negSucc 2850, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 343372058352, Int.negSucc 570977269307, Int.ofNat 615845214501, Int.negSucc 426372660220, Int.ofNat 393739331488, Int.negSucc 123628898425, Int.ofNat 1005357526, Int.ofNat 346177666097,
    Int.negSucc 562688044071, Int.ofNat 948008149284, Int.negSucc 1225986660832, Int.ofNat 1546040240309, Int.negSucc 1782542242072, Int.ofNat 1860948804338, Int.negSucc 1873345190139, Int.ofNat 1523052795718,
    Int.negSucc 1128628518781, Int.ofNat 331456297281, Int.ofNat 435431838796, Int.negSucc 1295131602464, Int.ofNat 1946201575071, Int.negSucc 2104706092139, Int.ofNat 1870158522879, Int.negSucc 882495878299,
    Int.negSucc 329413183709, Int.ofNat 1546856200626, Int.negSucc 2294974751494, Int.ofNat 1944593173305, Int.negSucc 815840089109, Int.negSucc 806476868361, Int.ofNat 2054422036367, Int.negSucc 1946611641108,
    Int.ofNat 707019115710, Int.ofNat 900150761965, Int.negSucc 1805444494025, Int.ofNat 1145089205162, Int.ofNat 387735370438, Int.negSucc 1129314317686, Int.ofNat 569121222041, Int.ofNat 224449315639,
    Int.negSucc 361934134656, Int.ofNat 113570372213, Int.ofNat 34755629869, Int.negSucc 48055063754, Int.ofNat 22632420904, Int.negSucc 1606891576, Int.negSucc 3097095933, Int.ofNat 1591973193,
    Int.negSucc 466211628, Int.ofNat 248326331, Int.negSucc 39601194, Int.ofNat 5578358, Int.negSucc 4133500, Int.negSucc 425287, Int.negSucc 38045, Int.ofNat 395,
    Int.negSucc 4057, Int.negSucc 5819, Int.negSucc 3718, Int.negSucc 3886, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 671989696566, Int.negSucc 1342925791459, Int.ofNat 1358321044522, Int.negSucc 1373310249743, Int.ofNat 1385464444242, Int.negSucc 1401843372727, Int.ofNat 1376213263741, Int.negSucc 1361171811418,
    Int.ofNat 1247913517809, Int.negSucc 1152397528540, Int.ofNat 899722345017, Int.negSucc 674357863835, Int.ofNat 264477614381, Int.ofNat 98886853792, Int.negSucc 590565691408, Int.ofNat 995200532461,
    Int.negSucc 1352772470995, Int.ofNat 1561331924153, Int.negSucc 1484646700663, Int.ofNat 1222810390446, Int.negSucc 584294379822, Int.negSucc 139180773233, Int.ofNat 938768063257, Int.negSucc 1526395024793,
    Int.ofNat 1622800436731, Int.negSucc 1265343791507, Int.ofNat 335918390537, Int.ofNat 714945078756, Int.negSucc 1449798868515, Int.ofNat 1566639069985, Int.negSucc 807933908770, Int.negSucc 342683924183,
    Int.ofNat 1180838870734, Int.negSucc 1248848438486, Int.ofNat 447850424503, Int.ofNat 571021335002, Int.negSucc 890747961319, Int.ofNat 366499252739, Int.ofNat 243232641835, Int.negSucc 321872689036,
    Int.ofNat 93402371574, Int.ofNat 38338779468, Int.negSucc 47274370828, Int.ofNat 22003253638, Int.negSucc 1422034720, Int.negSucc 3230082750, Int.ofNat 1673089971, Int.negSucc 506233303,
    Int.ofNat 271277908, Int.negSucc 43520180, Int.ofNat 6660712, Int.negSucc 4738409, Int.negSucc 495836, Int.negSucc 46304, Int.negSucc 898, Int.negSucc 3059,
    Int.negSucc 4442, Int.negSucc 4507, Int.negSucc 5095, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 89772562970, Int.ofNat 137857136545, Int.negSucc 131668603863, Int.ofNat 41333967096, Int.ofNat 14067639912, Int.negSucc 153605737756, Int.ofNat 258414426149, Int.negSucc 439521959425,
    Int.ofNat 583713510818, Int.negSucc 777530622858, Int.ofNat 927118109239, Int.negSucc 1070504603099, Int.ofNat 1156239620102, Int.negSucc 1153343061291, Int.ofNat 1080055417477, Int.negSucc 842917113219,
    Int.ofNat 545290801324, Int.negSucc 88264781880, Int.negSucc 363235164203, Int.ofNat 820836243372, Int.negSucc 1143269466183, Int.ofNat 1218218104185, Int.negSucc 1053568735728, Int.ofNat 544956329586,
    Int.ofNat 94838512431, Int.negSucc 748230753326, Int.ofNat 1169398910948, Int.negSucc 1110947052475, Int.ofNat 643169811446, Int.ofNat 128212477469, Int.negSucc 810768047701, Int.ofNat 999045908990,
    Int.negSucc 646264360546, Int.negSucc 48150997352, Int.ofNat 611157265005, Int.negSucc 628299813928, Int.ofNat 178111361648, Int.ofNat 245108784053, Int.negSucc 268497964160, Int.ofNat 68448606903,
    Int.ofNat 41162276899, Int.negSucc 44497379566, Int.ofNat 20196969086, Int.negSucc 1063655284, Int.negSucc 3262072170, Int.ofNat 1706030735, Int.negSucc 529350475, Int.ofNat 284571489,
    Int.negSucc 46292694, Int.ofNat 7547002, Int.negSucc 5217883, Int.negSucc 554763, Int.negSucc 53845, Int.negSucc 3187, Int.negSucc 2052, Int.negSucc 2488,
    Int.negSucc 5246, Int.negSucc 6424, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 445417912807, Int.ofNat 891687174910, Int.negSucc 894371515297, Int.ofNat 897914019163, Int.negSucc 895137955971, Int.ofNat 890601989959, Int.negSucc 863488868419, Int.ofNat 830366027995,
    Int.negSucc 752184676491, Int.ofNat 663676571220, Int.negSucc 508479039036, Int.ofNat 343261492552, Int.negSucc 105990389456, Int.negSucc 127882087233, Int.ofNat 401359490085, Int.negSucc 636696669050,
    Int.ofNat 829509742047, Int.negSucc 933275624944, Int.ofNat 891985868743, Int.negSucc 731357037345, Int.ofNat 394413009104, Int.ofNat 6630506653, Int.negSucc 443923155450, Int.ofNat 781152972450,
    Int.negSucc 898354362823, Int.ofNat 776511444450, Int.negSucc 370662317954, Int.negSucc 141228526333, Int.ofNat 584258625309, Int.negSucc 778570760349, Int.ofNat 586605174479, Int.negSucc 146697859404,
    Int.negSucc 310966860763, Int.ofNat 528900531320, Int.negSucc 379133787133, Int.ofNat 29463762002, Int.ofNat 227768241948, Int.negSucc 208143321889, Int.ofNat 42524831114, Int.ofNat 42367235316,
    Int.negSucc 39991321677, Int.ofNat 17460478001, Int.negSucc 579517113, Int.negSucc 3189988680, Int.ofNat 1687112704, Int.negSucc 532977229, Int.ofNat 286718020, Int.negSucc 47656479,
    Int.ofNat 8128040, Int.negSucc 5520096, Int.negSucc 596699, Int.negSucc 59617, Int.negSucc 5868, Int.negSucc 1266, Int.negSucc 232, Int.negSucc 5864,
    Int.negSucc 7791, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41721909971, Int.negSucc 67684608743, Int.ofNat 53548742827, Int.negSucc 7786428253, Int.negSucc 36708923413, Int.ofNat 112100390935, Int.negSucc 185834830534, Int.ofNat 285749243922,
    Int.negSucc 380711032363, Int.ofNat 488416139894, Int.negSucc 582394701290, Int.ofNat 662924524976, Int.negSucc 714676083254, Int.ofNat 716169785645, Int.negSucc 672749828142, Int.ofNat 547659421834,
    Int.negSucc 375639011543, Int.ofNat 128056637439, Int.ofNat 133057708275, Int.negSucc 396714645327, Int.ofNat 600070907559, Int.negSucc 687223578667, Int.ofNat 646466082638, Int.negSucc 433913221828,
    Int.ofNat 127908283404, Int.ofNat 221381551930, Int.negSucc 495336085531, Int.ofNat 581692761607, Int.negSucc 470474506997, Int.ofNat 171140907408, Int.ofNat 162029868922, Int.negSucc 371580804748,
    Int.ofNat 374705853880, Int.negSucc 174347985848, Int.negSucc 66542266270, Int.ofNat 193774555375, Int.negSucc 147792386163, Int.ofNat 19184977110, Int.ofNat 41384824303, Int.negSucc 34225173809,
    Int.ofNat 14157307998, Int.negSucc 39217994, Int.negSucc 3019826306, Int.ofNat 1616772225, Int.negSucc 516694186, Int.ofNat 277499846, Int.negSucc 47465667, Int.ofNat 8329748,
    Int.negSucc 5610402, Int.negSucc 617795, Int.negSucc 62828, Int.negSucc 8132, Int.negSucc 895, Int.ofNat 1938, Int.negSucc 6294, Int.negSucc 9090,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 280458088949, Int.negSucc 563702350678, Int.ofNat 564196490216, Int.negSucc 569267593405, Int.ofNat 568307504067, Int.negSucc 568861786957, Int.ofNat 555985794429, Int.negSucc 539549899749,
    Int.ofNat 499607407966, Int.negSucc 450050023314, Int.ofNat 367624827163, Int.negSucc 271722414420, Int.ofNat 141468212524, Int.negSucc 1875157703, Int.negSucc 155821231151, Int.ofNat 304633640705,
    Int.negSucc 432019829253, Int.ofNat 519297893716, Int.negSucc 534773143804, Int.ofNat 484337828255, Int.negSucc 340928969587, Int.ofNat 146260714262, Int.ofNat 86409014110, Int.negSucc 295897333015,
    Int.ofNat 424683652535, Int.negSucc 447528554323, Int.ofNat 327987365332, Int.negSucc 125558590041, Int.negSucc 105049831557, Int.ofNat 272828623746, Int.negSucc 300794717593, Int.ofNat 206119615348,
    Int.negSucc 31475659282, Int.negSucc 110546466453, Int.ofNat 149524535416, Int.negSucc 93699482380, Int.ofNat 977215977, Int.ofNat 38116166516, Int.negSucc 27792466752, Int.ofNat 10691400736,
    Int.ofNat 480652146, Int.negSucc 2766022611, Int.ofNat 1499839635, Int.negSucc 482318343, Int.ofNat 258005613, Int.negSucc 45715766, Int.ofNat 8128219, Int.negSucc 5477840,
    Int.negSucc 616068, Int.negSucc 63136, Int.negSucc 9242, Int.negSucc 1038, Int.ofNat 3606, Int.negSucc 6486, Int.negSucc 10203, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 63391836085, Int.ofNat 120037143491, Int.negSucc 109376620447, Int.ofNat 85159759915, Int.negSucc 56338520983, Int.ofNat 14274021182, Int.ofNat 33032371773, Int.negSucc 91385599389,
    Int.ofNat 154059971290, Int.negSucc 221404791065, Int.ofNat 288612486261, Int.negSucc 347863720852, Int.ofNat 397697198488, Int.negSucc 421321865585, Int.ofNat 423248839944, Int.negSucc 381991508355,
    Int.ofNat 311324513047, Int.negSucc 196456674793, Int.ofNat 61373114637, Int.ofNat 87731881210, Int.negSucc 223905194444, Int.ofNat 317013145742, Int.negSucc 356191690689, Int.ofNat 311016744352,
    Int.negSucc 206756529715, Int.ofNat 51531936455, Int.ofNat 102760625136, Int.negSucc 207737962527, Int.ofNat 240664624929, Int.negSucc 177595688537, Int.ofNat 67669707267, Int.ofNat 47979760880,
    Int.negSucc 113622687123, Int.ofNat 103011138057, Int.negSucc 50227701569, Int.negSucc 10945601560, Int.ofNat 32951371391, Int.negSucc 21310936074, Int.ofNat 7429745882, Int.ofNat 912411570,
    Int.negSucc 2449733615, Int.ofNat 1345236651, Int.negSucc 433553335, Int.ofNat 230422972, Int.negSucc 42549429, Int.ofNat 7554425, Int.negSucc 5137398, Int.negSucc 591571,
    Int.negSucc 60714, Int.negSucc 8803, Int.negSucc 1668, Int.ofNat 4426, Int.negSucc 6417, Int.negSucc 11019, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 155421795216, Int.ofNat 314477890145, Int.negSucc 316038566284, Int.ofNat 324259835379, Int.negSucc 328606372902, Int.ofNat 337669113012, Int.negSucc 339217707312, Int.ofNat 341998406157,
    Int.negSucc 332101598407, Int.ofNat 318613609777, Int.negSucc 287163511700, Int.ofNat 247314096725, Int.negSucc 187347398132, Int.ofNat 117270540878, Int.negSucc 32954920811, Int.negSucc 55968516147,
    Int.ofNat 141414130076, Int.negSucc 216917331124, Int.ofNat 262731544535, Int.negSucc 280956463319, Int.ofNat 250889490917, Int.negSucc 188420610315, Int.ofNat 90086915217, Int.ofNat 17698163998,
    Int.negSucc 112449028292, Int.ofNat 176592020328, Int.negSucc 181859595232, Int.ofNat 143582702301, Int.negSucc 63032830515, Int.negSucc 19373922865, Int.ofNat 75604842668, Int.negSucc 91846455153,
    Int.ofNat 61383931876, Int.negSucc 19252596754, Int.negSucc 16797330479, Int.ofNat 26634764313, Int.negSucc 15322947097, Int.ofNat 4643458613, Int.ofNat 1209994677, Int.negSucc 2096187409,
    Int.ofNat 1165022763, Int.negSucc 375317219, Int.ofNat 197642803, Int.negSucc 38240346, Int.ofNat 6687262, Int.negSucc 4627381, Int.negSucc 546428, Int.negSucc 56149,
    Int.negSucc 6914, Int.negSucc 2642, Int.ofNat 4212, Int.negSucc 6094, Int.negSucc 11451, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 83213570301, Int.negSucc 163124231419, Int.ofNat 158145395371, Int.negSucc 146430594709, Int.ofNat 132176550465, Int.negSucc 111028095966, Int.ofNat 85981124855, Int.negSucc 54571941329,
    Int.ofNat 18224753675, Int.ofNat 22080947405, Int.negSucc 66781242982, Int.ofNat 109871552586, Int.negSucc 153921832235, Int.ofNat 187254233585, Int.negSucc 214985481887, Int.ofNat 221633538649,
    Int.negSucc 215456041013, Int.ofNat 182832258624, Int.negSucc 135278585151, Int.ofNat 69260683527, Int.ofNat 2699516839, Int.negSucc 69108449885, Int.ofNat 123061088619, Int.negSucc 144432968195,
    Int.ofNat 140673400721, Int.negSucc 100704730404, Int.ofNat 46723400909, Int.ofNat 11751060671, Int.negSucc 55980498766, Int.ofNat 69712057925, Int.negSucc 60805577673, Int.ofNat 29225573591,
    Int.negSucc 262173467, Int.negSucc 17793568828, Int.ofNat 20041021844, Int.negSucc 10219963476, Int.ofNat 2479147584, Int.ofNat 1355410710, Int.negSucc 1731501256, Int.ofNat 972884681,
    Int.negSucc 312919880, Int.ofNat 162772140, Int.negSucc 33156733, Int.ofNat 5636872, Int.negSucc 4002447, Int.negSucc 484716, Int.negSucc 50240, Int.negSucc 4146,
    Int.negSucc 3737, Int.ofNat 2988, Int.negSucc 5553, Int.negSucc 11451, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55575536708, Int.negSucc 114518746005, Int.ofNat 116607212553, Int.negSucc 125241730802, Int.ofNat 131780578498, Int.negSucc 144174977405, Int.ofNat 152737923068, Int.negSucc 165661321842,
    Int.ofNat 172062541244, Int.negSucc 180258950631, Int.ofNat 178671968960, Int.negSucc 175418451963, Int.ofNat 159808584735, Int.negSucc 139260999666, Int.ofNat 106800155670, Int.negSucc 68432802985,
    Int.ofNat 24216016316, Int.ofNat 22427309217, Int.negSucc 62775688852, Int.ofNat 97876459260, Int.negSucc 113345455420, Int.ofNat 116681628902, Int.negSucc 96232523126, Int.ofNat 65397082395,
    Int.negSucc 23840978995, Int.negSucc 15700868963, Int.ofNat 42990609712, Int.negSucc 56863564674, Int.ofNat 48580363474, Int.negSucc 31855218589, Int.ofNat 8001150919, Int.ofNat 8974744287,
    Int.negSucc 15624922789, Int.ofNat 13949933368, Int.negSucc 6206344967, Int.ofNat 962050295, Int.ofNat 1357988248, Int.negSucc 1379509978, Int.ofNat 782337797, Int.negSucc 251280349,
    Int.ofNat 128666589, Int.negSucc 27710464, Int.ofNat 4522775, Int.negSucc 3324041, Int.negSucc 412097, Int.negSucc 43775, Int.negSucc 1334, Int.negSucc 4716,
    Int.ofNat 987, Int.negSucc 4854, Int.negSucc 11019, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92996757813, Int.ofNat 182885312728, Int.negSucc 181506765383, Int.ofNat 173688151976, Int.negSucc 166908093223, Int.ofNat 153161256369, Int.negSucc 139246166990, Int.ofNat 117998177534,
    Int.negSucc 95284530416, Int.ofNat 65854646260, Int.negSucc 34307637904, Int.negSucc 1291378247, Int.ofNat 38097086527, Int.negSucc 73445724444, Int.ofNat 106972009163, Int.negSucc 131184466866,
    Int.ofNat 149170540994, Int.negSucc 150550261267, Int.ofNat 142666385652, Int.negSucc 116615640608, Int.ofNat 83414862650, Int.negSucc 40457583863, Int.negSucc 1146005594, Int.ofNat 36539150531,
    Int.negSucc 60964287969, Int.ofNat 67171218510, Int.negSucc 61414819623, Int.ofNat 41205311000, Int.negSucc 19524269969, Int.negSucc 943989642, Int.ofNat 12904766765, Int.negSucc 15231883198,
    Int.ofNat 12032509110, Int.negSucc 5516084779, Int.ofNat 1226204658, Int.ofNat 702362023, Int.negSucc 867601402, Int.ofNat 533453258, Int.negSucc 177340835, Int.ofNat 94025960,
    Int.negSucc 21080282, Int.ofNat 3639801, Int.negSucc 2652445, Int.negSucc 312413, Int.negSucc 57615, Int.ofNat 18039, Int.negSucc 15717, Int.ofNat 6378,
    Int.negSucc 4067, Int.negSucc 10203, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r0_e0_M : List (List Int) := c2_LL_3_r0_e0_p0 ++ c2_LL_3_r0_e0_p1 ++ c2_LL_3_r0_e0_p2 ++ c2_LL_3_r0_e0_p3 ++ c2_LL_3_r0_e0_p4 ++ c2_LL_3_r0_e0_p5 ++ c2_LL_3_r0_e0_p6
private def c2_LL_3_r0_e0 : List (List Int) × Nat := (c2_LL_3_r0_e0_M, 9655510950876449)
private def c2_LL_3_r0 : List (List (List Int) × Nat) := [c2_LL_3_r0_e0]

private def c2_LL_3_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 2562452433386472432, Int.negSucc 1750005309094595371, Int.negSucc 5607499207424009762, Int.ofNat 11195393300194782170, Int.negSucc 11296152442598977488, Int.ofNat 6809647030924501112, Int.negSucc 1495909603883038678, Int.negSucc 1600144730127748353,
    Int.ofNat 2010121725095317080, Int.negSucc 1061757424583699331, Int.ofNat 136418836066526396, Int.ofNat 245665362896908693, Int.negSucc 236058327455566094, Int.ofNat 120676356186779788, Int.negSucc 41207631188773929, Int.ofNat 9833157141101991,
    Int.negSucc 1647533677667966, Int.ofNat 179409343401660, Int.negSucc 2725944281363, Int.negSucc 3058538952016, Int.negSucc 1093332415103, Int.negSucc 385919306900, Int.ofNat 3858628017909, Int.ofNat 198123592210,
    Int.negSucc 6501950838856, Int.ofNat 1673087576825, Int.ofNat 5737532432290, Int.negSucc 2861592166924, Int.negSucc 3485081012594, Int.ofNat 3034749473028, Int.ofNat 1468371083924, Int.negSucc 2049703697710,
    Int.negSucc 270204617243, Int.ofNat 633930005792, Int.negSucc 195119926340, Int.ofNat 266759711005, Int.ofNat 252848725289, Int.negSucc 482900350422, Int.negSucc 183571668929, Int.ofNat 356926782459,
    Int.ofNat 119031789045, Int.negSucc 180842121797, Int.negSucc 79142373918, Int.ofNat 58620631665, Int.ofNat 49978125337, Int.ofNat 4857387346, Int.negSucc 24532038313, Int.negSucc 29348357407,
    Int.ofNat 3150815308, Int.ofNat 32564254896, Int.ofNat 13770281157, Int.negSucc 24381418258, Int.negSucc 25600596268, Int.ofNat 8378078425, Int.ofNat 28090834721, Int.ofNat 11252229977,
    Int.negSucc 14755544060, Int.negSucc 20818338579, Int.negSucc 8633465923, Int.ofNat 5452114307, Int.ofNat 11054744404, Int.ofNat 8244153760, Int.ofNat 2889627968, Int.negSucc 802172765,
    Int.negSucc 2118193177, Int.negSucc 1897193325, Int.negSucc 1216320028, Int.negSucc 635600566, Int.negSucc 281250011, Int.negSucc 109823800, Int.negSucc 37710457, Int.negSucc 11737881,
    Int.negSucc 3250566, Int.negSucc 820397, Int.negSucc 181539, Int.negSucc 35002, Int.negSucc 5072, Int.negSucc 253, Int.ofNat 184, Int.ofNat 98
],
  [
    Int.ofNat 5099257161575675558, Int.negSucc 14181119281991606757, Int.ofNat 22118531860323909814, Int.negSucc 25958216034564759374, Int.ofNat 21270436714183784086, Int.negSucc 10754268341307749302, Int.ofNat 863051259802421972, Int.ofNat 3989843667649022425,
    Int.negSucc 3938787443158053002, Int.ofNat 1814410214717052468, Int.negSucc 73930916701117238, Int.negSucc 544638820279142698, Int.ofNat 457412543341370798, Int.negSucc 218900014663592833, Int.ofNat 70382692696992380, Int.negSucc 15612311279784721,
    Int.ofNat 2355146263869438, Int.negSucc 203598247781967, Int.negSucc 12639249400452, Int.ofNat 8191312678717, Int.ofNat 1585923520481, Int.ofNat 877365777670, Int.negSucc 6861274487451, Int.negSucc 3215826400919,
    Int.ofNat 14389847982332, Int.negSucc 3728447659730, Int.negSucc 12112204014856, Int.ofNat 7021118887888, Int.ofNat 6036752811957, Int.negSucc 4519477526519, Int.negSucc 2444781725871, Int.ofNat 1967646817207,
    Int.ofNat 1420021550631, Int.negSucc 1425094298427, Int.negSucc 1165679163996, Int.ofNat 1485786428039, Int.ofNat 864582442028, Int.negSucc 1212128160916, Int.negSucc 533153826946, Int.ofNat 733280653657,
    Int.ofNat 301942157230, Int.negSucc 332379627818, Int.negSucc 173855400312, Int.ofNat 89814510349, Int.ofNat 97999799824, Int.ofNat 27600677772, Int.negSucc 43437328567, Int.negSucc 69822617906,
    Int.ofNat 1644328022, Int.ofNat 72970677399, Int.ofNat 29788401666, Int.negSucc 54723095875, Int.negSucc 51068617855, Int.ofNat 20645065114, Int.ofNat 54864076751, Int.ofNat 20940467728,
    Int.negSucc 28450115331, Int.negSucc 41832415718, Int.negSucc 17495568445, Int.ofNat 11500877863, Int.ofNat 21997435891, Int.ofNat 16362754284, Int.ofNat 5799848753, Int.negSucc 1700352221,
    Int.negSucc 4227066180, Int.negSucc 3786159775, Int.negSucc 2428838606, Int.negSucc 1259713576, Int.negSucc 561111942, Int.negSucc 216793014, Int.negSucc 75140893, Int.negSucc 23093550,
    Int.negSucc 6468034, Int.negSucc 1608470, Int.negSucc 360542, Int.negSucc 68276, Int.negSucc 10002, Int.negSucc 470, Int.ofNat 375, Int.ofNat 194
],
  [
    Int.negSucc 21787221514148834317, Int.ofNat 41804832604549835907, Int.negSucc 35937493776710549683, Int.ofNat 25617825326412792340, Int.negSucc 12797457903934309412, Int.ofNat 1536242744610081855, Int.ofNat 4726148715570263040, Int.negSucc 5573966612238019772,
    Int.ofNat 3341788260571629417, Int.negSucc 848279423503903896, Int.negSucc 460456692362307845, Int.ofNat 655661748260104756, Int.negSucc 396995352856852392, Int.ofNat 151832628233379487, Int.negSucc 37539419173335586, Int.ofNat 5321295089640128,
    Int.negSucc 162259751623046, Int.negSucc 113251106920972, Int.ofNat 38354493972201, Int.negSucc 4791545161436, Int.negSucc 3185321484822, Int.negSucc 2047948941509, Int.ofNat 7292052846937, Int.ofNat 3145090778033,
    Int.negSucc 13169533781331, Int.ofNat 246852332184, Int.ofNat 12650776117762, Int.negSucc 3695660610019, Int.negSucc 8215657600500, Int.ofNat 5142948143688, Int.ofNat 3708180668814, Int.negSucc 3737899074281,
    Int.negSucc 920182660682, Int.ofNat 1106600290037, Int.negSucc 197413322018, Int.ofNat 623936162262, Int.ofNat 397461087938, Int.negSucc 1017763721102, Int.negSucc 308954828295, Int.ofNat 741160873953,
    Int.ofNat 211669009230, Int.negSucc 375226848207, Int.negSucc 149583253327, Int.ofNat 123880086626, Int.ofNat 99572133027, Int.ofNat 6740242927, Int.negSucc 51812665798, Int.negSucc 57956340220,
    Int.ofNat 9671659076, Int.ofNat 65843799906, Int.ofNat 24710638310, Int.negSucc 50389744050, Int.negSucc 49562397755, Int.ofNat 18727525289, Int.ofNat 56086160223, Int.ofNat 21032903108,
    Int.negSucc 30607599366, Int.negSucc 41467116851, Int.negSucc 16333730443, Int.ofNat 11575577563, Int.ofNat 22178483374, Int.ofNat 16224947824, Int.ofNat 5488392067, Int.negSucc 1763681841,
    Int.negSucc 4267348448, Int.negSucc 3766806515, Int.negSucc 2394311164, Int.negSucc 1243360634, Int.negSucc 547289910, Int.negSucc 212620599, Int.negSucc 72689099, Int.negSucc 22512018,
    Int.negSucc 6207587, Int.negSucc 1557548, Int.negSucc 342678, Int.negSucc 65361, Int.negSucc 9273, Int.negSucc 374, Int.ofNat 376, Int.ofNat 194
],
  [
    Int.ofNat 21031124850167926823, Int.negSucc 36575114749969276557, Int.ofNat 22560516304980874621, Int.negSucc 6045218887811747101, Int.negSucc 6585597203431894341, Int.ofNat 11842946947633914538, Int.negSucc 10410021341957969239, Int.ofNat 5770223481774988225,
    Int.negSucc 1488199557763754804, Int.negSucc 728240195257754718, Int.ofNat 1110545799323445995, Int.negSucc 691662204698487670, Int.ofNat 256333961280409686, Int.negSucc 46428561211831941, Int.negSucc 5888436180878326, Int.ofNat 6208139797121640,
    Int.negSucc 1796638751698653, Int.ofNat 303874059870899, Int.negSucc 38369038308791, Int.ofNat 306861706063, Int.ofNat 2996119608086, Int.ofNat 3650243867059, Int.negSucc 5727929518632, Int.negSucc 8633572598219,
    Int.ofNat 14193200280221, Int.ofNat 2469312349627, Int.negSucc 13742820607524, Int.ofNat 2675102528696, Int.ofNat 8229242182309, Int.negSucc 2359426213531, Int.negSucc 4104304948632, Int.ofNat 1158232367405,
    Int.ofNat 2253966792232, Int.negSucc 1198128273364, Int.negSucc 1401093705932, Int.ofNat 1446358922927, Int.ofNat 836010481055, Int.negSucc 1217442106840, Int.negSucc 452479868478, Int.ofNat 746021332123,
    Int.ofNat 244607646929, Int.negSucc 345270115587, Int.negSucc 146906399477, Int.ofNat 100558620983, Int.ofNat 90397109947, Int.ofNat 20482889617, Int.negSucc 44908081775, Int.negSucc 66638461125,
    Int.ofNat 6011808322, Int.ofNat 73176141115, Int.ofNat 25644313034, Int.negSucc 57465190463, Int.negSucc 48719877866, Int.ofNat 24653803731, Int.ofNat 55087662517, Int.ofNat 17683274053,
    Int.negSucc 30701819439, Int.negSucc 41250719766, Int.negSucc 15685182206, Int.ofNat 12787777074, Int.ofNat 22160909839, Int.ofNat 15805289816, Int.ofNat 5220295059, Int.negSucc 2005574982,
    Int.negSucc 4290000555, Int.negSucc 3727292036, Int.negSucc 2352465412, Int.negSucc 1204851628, Int.negSucc 530848228, Int.negSucc 203185196, Int.negSucc 69725198, Int.negSucc 21248217,
    Int.negSucc 5888475, Int.negSucc 1450692, Int.negSucc 320448, Int.negSucc 59582, Int.negSucc 8306, Int.negSucc 228, Int.ofNat 389, Int.ofNat 186
],
  [
    Int.ofNat 791945851613309876, Int.negSucc 6171156257305291447, Int.ofNat 16586809863879022638, Int.negSucc 25443311207298498458, Int.ofNat 26926346203676353033, Int.negSucc 20615790531251527414, Int.ofNat 10765704113950019772, Int.negSucc 2453928328967096412,
    Int.negSucc 1767320564747275768, Int.ofNat 2426897261516999505, Int.negSucc 1479908094986763395, Int.ofNat 497831858800659748, Int.negSucc 22824649635899809, Int.negSucc 73672183384661038, Int.ofNat 43305671911111903, Int.negSucc 12916199378037484,
    Int.ofNat 2173799692347291, Int.negSucc 195212055800032, Int.ofNat 2650436719441, Int.ofNat 9615054032822, Int.negSucc 3789661329233, Int.negSucc 5983628086855, Int.ofNat 4161333962591, Int.ofNat 11137747086948,
    Int.negSucc 11243165189821, Int.negSucc 9387858623249, Int.ofNat 14161417624816, Int.ofNat 3132645284027, Int.negSucc 10811700764252, Int.ofNat 1692884752961, Int.ofNat 5540696795101, Int.negSucc 2257364507256,
    Int.negSucc 1897282377245, Int.ofNat 458498730005, Int.ofNat 334921356900, Int.ofNat 936029129028, Int.ofNat 84452382177, Int.negSucc 1170838351242, Int.negSucc 136660935424, Int.ofNat 813265680082,
    Int.ofNat 131964681706, Int.negSucc 409343883565, Int.negSucc 122188876041, Int.ofNat 141005032365, Int.ofNat 97232941786, Int.negSucc 1533203710, Int.negSucc 59324129679, Int.negSucc 55498712208,
    Int.ofNat 19534565216, Int.ofNat 67547907579, Int.ofNat 16078749537, Int.negSucc 54936469063, Int.negSucc 44265113779, Int.ofNat 24546687040, Int.ofNat 55388931108, Int.ofNat 16474611558,
    Int.negSucc 33681538030, Int.negSucc 40744594946, Int.negSucc 13502794582, Int.ofNat 13507264488, Int.ofNat 22293666447, Int.ofNat 15397944252, Int.ofNat 4628718522, Int.negSucc 2217140397,
    Int.negSucc 4343320211, Int.negSucc 3677625363, Int.negSucc 2279575152, Int.negSucc 1161901835, Int.negSucc 503474127, Int.negSucc 192618375, Int.negSucc 64992558, Int.negSucc 19824556,
    Int.negSucc 5396249, Int.negSucc 1329888, Int.negSucc 287412, Int.negSucc 52962, Int.negSucc 6990, Int.negSucc 40, Int.ofNat 392, Int.ofNat 181
],
  [
    Int.negSucc 23292383054535460554, Int.ofNat 47411998124437907167, Int.negSucc 47614278848434185771, Int.ofNat 42817735873286581715, Int.negSucc 31330917548261012162, Int.ofNat 16304568478358760587, Int.negSucc 3338932727053675574, Int.negSucc 3752883347938513539,
    Int.ofNat 5046809342349524594, Int.negSucc 3266244317725662180, Int.ofNat 1172780098701585076, Int.negSucc 26832901541929452, Int.negSucc 248424485603317269, Int.ofNat 164169082161014933, Int.negSucc 57515432833109749, Int.ofNat 11280583182435006,
    Int.negSucc 895422874626129, Int.negSucc 45883041330012, Int.ofNat 20501749657003, Int.negSucc 11440272983437, Int.ofNat 35127138676, Int.ofNat 8648155307915, Int.ofNat 177300408371, Int.negSucc 18242760914280,
    Int.ofNat 8915904244740, Int.ofNat 14950058196969, Int.negSucc 12829842887866, Int.negSucc 7150294712227, Int.ofNat 10208576055354, Int.ofNat 3059426609432, Int.negSucc 6360685379560, Int.negSucc 1111765179619,
    Int.ofNat 3508147599569, Int.negSucc 433332844411, Int.negSucc 1707645255800, Int.ofNat 1226319199028, Int.ofNat 708409757347, Int.negSucc 1163895781757, Int.negSucc 260367260441, Int.ofNat 744103785392,
    Int.ofNat 116921206612, Int.negSucc 361245662705, Int.negSucc 87553108839, Int.ofNat 119985212640, Int.ofNat 72898968389, Int.ofNat 5347542015, Int.negSucc 47050318850, Int.negSucc 58540062442,
    Int.ofNat 14791866836, Int.ofNat 71920725913, Int.ofNat 16802110879, Int.negSucc 61750773262, Int.negSucc 43216127824, Int.ofNat 32153232644, Int.ofNat 54779309470, Int.ofNat 11024632701,
    Int.negSucc 34841523994, Int.negSucc 39676276904, Int.negSucc 11975837190, Int.ofNat 15172606916, Int.ofNat 22303867171, Int.ofNat 14628916845, Int.ofNat 4084853237, Int.negSucc 2566097139,
    Int.negSucc 4381932838, Int.negSucc 3598107101, Int.negSucc 2200178720, Int.negSucc 1099388942, Int.negSucc 473932391, Int.negSucc 178047508, Int.negSucc 59881123, Int.negSucc 17940539,
    Int.negSucc 4865530, Int.negSucc 1175884, Int.negSucc 251837, Int.negSucc 44962, Int.negSucc 5546, Int.ofNat 142, Int.ofNat 399, Int.ofNat 169
],
  [
    Int.ofNat 26772137089482764947, Int.negSucc 51326591085934854494, Int.ofNat 44070585838850296159, Int.negSucc 31400007028253149660, Int.ofNat 15522555963148967446, Int.negSucc 1183415530363369514, Int.negSucc 7281905226109332519, Int.ofNat 8885661126507450265,
    Int.negSucc 6107040595769380678, Int.ofNat 2478019378139784745, Int.negSucc 177215165469564766, Int.negSucc 544813550699246043, Int.ofNat 434558778552969142, Int.negSucc 180897112814255585, Int.ofNat 42428165573942691, Int.negSucc 3567013223710324,
    Int.negSucc 589655895717590, Int.ofNat 94668573566481, Int.negSucc 10601576825352, Int.ofNat 13882187182534, Int.ofNat 2858057309630, Int.negSucc 9805062123252, Int.negSucc 6743049228582, Int.ofNat 21017288688270,
    Int.negSucc 233365090303, Int.negSucc 24039033844659, Int.ofNat 9593031992338, Int.ofNat 15302900246881, Int.negSucc 10757497268127, Int.negSucc 5462463791776, Int.ofNat 6567813942197, Int.ofNat 1202925309374,
    Int.negSucc 2769644943236, Int.negSucc 1051695060456, Int.ofNat 976487714348, Int.ofNat 1548780943061, Int.negSucc 361888347601, Int.negSucc 1399411759016, Int.ofNat 129129338035, Int.ofNat 893891115370,
    Int.ofNat 2152987535, Int.negSucc 441888008785, Int.negSucc 73484261919, Int.ofNat 159275601565, Int.ofNat 89380157616, Int.negSucc 12828232505, Int.negSucc 69034548087, Int.negSucc 50668830065,
    Int.ofNat 34752518982, Int.ofNat 68837894562, Int.ofNat 1531309192, Int.negSucc 61261494543, Int.negSucc 34348219519, Int.ofNat 33781876211, Int.ofNat 52901213301, Int.ofNat 8498045488,
    Int.negSucc 38039388425, Int.negSucc 38850084279, Int.negSucc 8731986474, Int.ofNat 16428665312, Int.ofNat 22190874096, Int.ofNat 13913515136, Int.ofNat 3247783928, Int.negSucc 2890218758,
    Int.negSucc 4416599096, Int.negSucc 3510167838, Int.negSucc 2090354579, Int.negSucc 1033248387, Int.negSucc 436332626, Int.negSucc 162687188, Int.negSucc 53707728, Int.negSucc 15964876,
    Int.negSucc 4251528, Int.negSucc 1015537, Int.negSucc 212559, Int.negSucc 36662, Int.negSucc 4100, Int.ofNat 339, Int.ofNat 392, Int.ofNat 158
],
  [
    Int.negSucc 12409820476925496854, Int.ofNat 22133563614807775404, Int.negSucc 14543535123822143279, Int.ofNat 3873510384502364067, Int.ofNat 6438740418645667552, Int.negSucc 12660464330525147993, Int.ofNat 13084298161823450374, Int.negSucc 9125755561985565423,
    Int.ofNat 4023162358656347854, Int.negSucc 427070763514341498, Int.negSucc 950131314529442013, Int.ofNat 888321532588715246, Int.negSucc 429855997124960326, Int.ofNat 118988005454274474, Int.negSucc 11655304980262171, Int.negSucc 3044917002137987,
    Int.ofNat 638401943806100, Int.ofNat 118182136913955, Int.ofNat 9990783685056, Int.negSucc 15057356192540, Int.negSucc 10885443098942, Int.ofNat 9296301121039, Int.ofNat 15999537726448, Int.negSucc 24621337110669,
    Int.negSucc 9703186741674, Int.ofNat 28873305060302, Int.negSucc 1069452370617, Int.negSucc 21183513713983, Int.ofNat 6421563166945, Int.ofNat 12111331455295, Int.negSucc 6388703974927, Int.negSucc 5407115650492,
    Int.ofNat 3972116001561, Int.ofNat 1239277830340, Int.negSucc 1618566313295, Int.ofNat 622012745535, Int.ofNat 315911352745, Int.negSucc 947159786731, Int.ofNat 97135055292, Int.ofNat 679383976123,
    Int.negSucc 97563390754, Int.negSucc 361563927923, Int.ofNat 9767724034, Int.ofNat 143153230548, Int.ofNat 42949990717, Int.negSucc 18661875608, Int.negSucc 48653696110, Int.negSucc 42649131559,
    Int.ofNat 27873709441, Int.ofNat 66048953371, Int.ofNat 2441916816, Int.negSucc 65057701817, Int.negSucc 33115337106, Int.ofNat 41837435529, Int.ofNat 52424412188, Int.ofNat 909061571,
    Int.negSucc 40023683363, Int.negSucc 36367023346, Int.negSucc 6292390429, Int.ofNat 18244067812, Int.ofNat 22076979330, Int.ofNat 12744859291, Int.ofNat 2459236327, Int.negSucc 3282190610,
    Int.negSucc 4440961507, Int.negSucc 3380784195, Int.negSucc 1975258251, Int.negSucc 952174646, Int.negSucc 397260743, Int.negSucc 145158705, Int.negSucc 47344752, Int.negSucc 13824786,
    Int.negSucc 3625473, Int.negSucc 850132, Int.negSucc 172963, Int.negSucc 28670, Int.negSucc 2654, Int.ofNat 480, Int.ofNat 384, Int.ofNat 143
]
]

private def c2_LL_3_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 3716953533935362767, Int.ofNat 8792248363349912010, Int.negSucc 12223910662779129598, Int.ofNat 15916903447609682352, Int.negSucc 17544312061450511207, Int.ofNat 15610048478346691617, Int.negSucc 10601293876207998559, Int.ofNat 4742138587177779154,
    Int.negSucc 389484906334770962, Int.negSucc 1487512202070118091, Int.ofNat 1486593620224392323, Int.negSucc 803506870343661375, Int.ofNat 254733121103731041, Int.negSucc 29181230548864897, Int.negSucc 9832882400231556, Int.ofNat 2975856830478986,
    Int.ofNat 602344417025152, Int.negSucc 194809409766143, Int.negSucc 81748826229611, Int.ofNat 12251289149687, Int.ofNat 17598278146235, Int.negSucc 2497288226278, Int.negSucc 27893893446480, Int.ofNat 19870935534503,
    Int.ofNat 26830539425408, Int.negSucc 33234206292726, Int.negSucc 10003700053240, Int.ofNat 27787062878200, Int.negSucc 1165772195398, Int.negSucc 15061112812927, Int.ofNat 3035144826212, Int.ofNat 6665994018464,
    Int.negSucc 1924299407806, Int.negSucc 3512026802813, Int.ofNat 1124592870054, Int.ofNat 2404057139942, Int.negSucc 727566158792, Int.negSucc 1597096995972, Int.ofNat 415807666374, Int.ofNat 902393762566,
    Int.negSucc 158524386426, Int.negSucc 429851141835, Int.negSucc 3101396710, Int.ofNat 161218751824, Int.ofNat 70350953024, Int.negSucc 22705548729, Int.negSucc 75715975945, Int.negSucc 42492642230,
    Int.ofNat 52235641015, Int.ofNat 67167618329, Int.negSucc 18095500484, Int.negSucc 67049775300, Int.negSucc 18864818842, Int.ofNat 45240412165, Int.ofNat 46851552338, Int.negSucc 3100706528,
    Int.negSucc 42409895630, Int.negSucc 34854296553, Int.negSucc 2117459489, Int.ofNat 19824480025, Int.ofNat 21474938286, Int.ofNat 11672041627, Int.ofNat 1450254568, Int.negSucc 3658625252,
    Int.negSucc 4418328146, Int.negSucc 3245077688, Int.negSucc 1833252720, Int.negSucc 868610597, Int.negSucc 354049369, Int.negSucc 127279580, Int.negSucc 40754344, Int.negSucc 11671682,
    Int.negSucc 3011809, Int.negSucc 686290, Int.negSucc 136486, Int.negSucc 20890, Int.negSucc 1489, Int.ofNat 609, Int.ofNat 361, Int.ofNat 128
],
  [
    Int.ofNat 9730849460236984967, Int.negSucc 19438673208479525122, Int.ofNat 19031749566060015003, Int.negSucc 17440053202438991106, Int.ofNat 14014222689862148962, Int.negSucc 8981826313985346971, Int.ofNat 3636530743708330289, Int.ofNat 380547821609310436,
    Int.negSucc 2178736869828728318, Int.ofNat 2099010227797531380, Int.negSucc 1209099924007754013, Int.ofNat 422915526082306813, Int.negSucc 53952873396845253, Int.negSucc 22873252093229633, Int.ofNat 8978332399313518, Int.ofNat 1590831803654036,
    Int.negSucc 1150935951930049, Int.negSucc 176299065048662, Int.ofNat 140255218178397, Int.ofNat 27040203876025, Int.negSucc 24956426560657, Int.negSucc 9826694651271, Int.ofNat 37050753965109, Int.negSucc 8766133998718,
    Int.negSucc 43307858899853, Int.ofNat 26880247545109, Int.ofNat 28098453132369, Int.negSucc 29057030273230, Int.negSucc 9808180127372, Int.ofNat 20363313246903, Int.ofNat 158407769316, Int.negSucc 10304703012720,
    Int.ofNat 1510400887802, Int.ofNat 3514637954868, Int.negSucc 309578381473, Int.negSucc 377908173155, Int.negSucc 580228125420, Int.negSucc 506833829727, Int.ofNat 659264079688, Int.ofNat 508389555811,
    Int.negSucc 392783305889, Int.negSucc 323776560820, Int.ofNat 138145144391, Int.ofNat 161213911633, Int.ofNat 2292619358, Int.negSucc 50211770090, Int.negSucc 48972428627, Int.negSucc 16554489905,
    Int.ofNat 44539146880, Int.ofNat 51687167783, Int.negSucc 17823202982, Int.negSucc 63588389468, Int.negSucc 16829843335, Int.ofNat 51222028563, Int.ofNat 45869622928, Int.negSucc 12183851956,
    Int.negSucc 44750297938, Int.negSucc 30450185057, Int.ofNat 1227143554, Int.ofNat 21332114091, Int.ofNat 21020128528, Int.ofNat 10102257202, Int.ofNat 480341473, Int.negSucc 4009314775,
    Int.negSucc 4390320479, Int.negSucc 3060337446, Int.negSucc 1687513729, Int.negSucc 776800268, Int.negSucc 310219370, Int.negSucc 109274266, Int.negSucc 34177070, Int.negSucc 9639127,
    Int.negSucc 2410798, Int.negSucc 541118, Int.negSucc 101504, Int.negSucc 14618, Int.negSucc 418, Int.ofNat 663, Int.ofNat 334, Int.ofNat 111
],
  [
    Int.negSucc 6539110433846286293, Int.ofNat 12534966478138834741, Int.negSucc 10869802527549421603, Int.ofNat 8091107516991593635, Int.negSucc 4511223307743116065, Int.ofNat 896252028838770959, Int.ofNat 1771202228201152665, Int.negSucc 2859880988739667121,
    Int.ofNat 2509547889293671299, Int.negSucc 1477046621812670295, Int.ofNat 548271260195999458, Int.negSucc 71878408176847612, Int.negSucc 40970694557033125, Int.ofNat 18630029570473789, Int.ofNat 3086369550495887, Int.negSucc 3542965028088951,
    Int.negSucc 99940960285129, Int.ofNat 577510556802424, Int.negSucc 18523395075304, Int.negSucc 80198203379911, Int.ofNat 8073810262713, Int.ofNat 30988879170255, Int.negSucc 41345874555549, Int.negSucc 14267532731640,
    Int.ofNat 59798870860574, Int.negSucc 12992211018665, Int.negSucc 44257139940339, Int.ofNat 23912400267352, Int.ofNat 22002049861899, Int.negSucc 18862325703909, Int.negSucc 8664980743913, Int.ofNat 10879833688650,
    Int.ofNat 2629517703668, Int.negSucc 5692161071210, Int.negSucc 111244287678, Int.ofNat 2956217754594, Int.negSucc 645241556102, Int.negSucc 1486111092781, Int.ofNat 581275198956, Int.ofNat 700547202738,
    Int.negSucc 304488858720, Int.negSucc 311608132577, Int.ofNat 82506753889, Int.ofNat 123521819526, Int.ofNat 33696348905, Int.negSucc 25269409417, Int.negSucc 71091522834, Int.negSucc 29634580186,
    Int.ofNat 65779336926, Int.ofNat 58755087812, Int.negSucc 39675927244, Int.negSucc 68429903964, Int.ofNat 2044600705, Int.ofNat 56365427827, Int.ofNat 35398070558, Int.negSucc 17844690171,
    Int.negSucc 44914325004, Int.negSucc 27756723124, Int.ofNat 5890151828, Int.ofNat 22890275003, Int.ofNat 19709028460, Int.ofNat 8649550985, Int.negSucc 577792317, Int.negSucc 4356686778,
    Int.negSucc 4275459702, Int.negSucc 2871315276, Int.negSucc 1522957220, Int.negSucc 683875018, Int.negSucc 266611666, Int.negSucc 91374334, Int.negSucc 28127644, Int.negSucc 7662122,
    Int.negSucc 1894848, Int.negSucc 403245, Int.negSucc 73854, Int.negSucc 8865, Int.ofNat 264, Int.ofNat 692, Int.ofNat 298, Int.ofNat 93
],
  [
    Int.ofNat 1360037825705102104, Int.negSucc 2328384417005426519, Int.ofNat 1230897168682616993, Int.ofNat 320461530941241807, Int.negSucc 1888264879358220267, Int.ofNat 2948999200753855020, Int.negSucc 3139043712135080872, Int.ofNat 2496804735201219014,
    Int.negSucc 1457910004744329002, Int.ofNat 553328274928239605, Int.negSucc 65968290352135849, Int.negSucc 57847944938696798, Int.ofNat 27524491415272567, Int.ofNat 5321437906823165, Int.negSucc 7383081652065411, Int.ofNat 370749500319324,
    Int.ofNat 1500610955641703, Int.negSucc 288317703489249, Int.negSucc 234530335787475, Int.ofNat 65325280658557, Int.ofNat 30974177314537, Int.negSucc 45577580561842, Int.ofNat 28260187542341, Int.ofNat 45795086296019,
    Int.negSucc 63809540701963, Int.negSucc 16296372631041, Int.ofNat 60753912311756, Int.negSucc 9419477968061, Int.negSucc 35660260667627, Int.ofNat 15281607741663, Int.ofNat 14585854114149, Int.negSucc 10161915977380,
    Int.negSucc 5285204180477, Int.ofNat 4339977797234, Int.ofNat 2808370483897, Int.negSucc 1159759299356, Int.negSucc 2048581132936, Int.ofNat 14818698068, Int.ofNat 1340507819081, Int.ofNat 244600635662,
    Int.negSucc 691594774134, Int.negSucc 234595683714, Int.ofNat 258878737906, Int.ofNat 161149572882, Int.negSucc 36691616799, Int.negSucc 82376508801, Int.negSucc 48787286890, Int.ofNat 18537917442,
    Int.ofNat 62625026167, Int.ofNat 26244459427, Int.negSucc 42667563574, Int.negSucc 53053894438, Int.ofNat 6322890846, Int.ofNat 56483501553, Int.ofNat 32812765038, Int.negSucc 26683426825,
    Int.negSucc 46802351194, Int.negSucc 21290411518, Int.ofNat 9967383487, Int.ofNat 23526514413, Int.ofNat 18677924699, Int.ofNat 6772726122, Int.negSucc 1620017951, Int.negSucc 4575374468,
    Int.negSucc 4159268530, Int.negSucc 2635638608, Int.negSucc 1356443467, Int.negSucc 590817101, Int.negSucc 223278903, Int.negSucc 75155416, Int.negSucc 22262121, Int.negSucc 6005153,
    Int.negSucc 1407874, Int.negSucc 296694, Int.negSucc 48593, Int.negSucc 4990, Int.ofNat 819, Int.ofNat 663, Int.ofNat 256, Int.ofNat 77
],
  [
    Int.ofNat 1231962054475253957, Int.negSucc 2569699044777951622, Int.ofNat 2826760232345401394, Int.negSucc 3070317749133071709, Int.ofNat 3088452422571241784, Int.negSucc 2728076719865212768, Int.ofNat 2008188226571634693, Int.negSucc 1144892839685619961,
    Int.ofNat 429194996592674298, Int.negSucc 36719012184792825, Int.negSucc 63620445027701975, Int.ofNat 28770134519756703, Int.ofNat 8602651786860069, Int.negSucc 11285991186524748, Int.ofNat 950268440081192, Int.ofNat 2872285054942841,
    Int.negSucc 928020754211914, Int.negSucc 492173005360619, Int.ofNat 263169768231273, Int.ofNat 61802456956835, Int.negSucc 64364323197145, Int.ofNat 44009048860314, Int.negSucc 1229658351996, Int.negSucc 77286754338836,
    Int.ofNat 49733068841518, Int.ofNat 52514702715741, Int.negSucc 60963974599345, Int.negSucc 16489498983462, Int.ofNat 44691290929845, Int.negSucc 2506478752842, Int.negSucc 24347188758596, Int.ofNat 6324072024043,
    Int.ofNat 10202459411218, Int.negSucc 4321863396899, Int.negSucc 2881000086191, Int.ofNat 1935514743143, Int.ofNat 104055238710, Int.negSucc 610257722745, Int.ofNat 490486930900, Int.ofNat 134666696280,
    Int.negSucc 377171236735, Int.negSucc 37651383879, Int.ofNat 168085366281, Int.ofNat 30885276851, Int.negSucc 24170188589, Int.negSucc 17287757077, Int.negSucc 45805217224, Int.negSucc 10071977011,
    Int.ofNat 66193155885, Int.ofNat 39042521588, Int.negSucc 56756470099, Int.negSucc 60074787138, Int.ofNat 25768919178, Int.ofNat 62765458970, Int.ofNat 17605035809, Int.negSucc 33857714482,
    Int.negSucc 43299630907, Int.negSucc 16943214071, Int.ofNat 14281396280, Int.ofNat 24575474414, Int.ofNat 16564366028, Int.ofNat 4992906673, Int.negSucc 2561841715, Int.negSucc 4802532059,
    Int.negSucc 3933930810, Int.negSucc 2397453759, Int.negSucc 1183954445, Int.negSucc 498140503, Int.negSucc 184133804, Int.negSucc 59427133, Int.negSucc 17425264, Int.negSucc 4446151,
    Int.negSucc 1039002, Int.negSucc 199721, Int.negSucc 31496, Int.negSucc 1691, Int.ofNat 1051, Int.ofNat 608, Int.ofNat 216, Int.ofNat 60
],
  [
    Int.negSucc 1318639564519941669, Int.ofNat 2601365882769102892, Int.negSucc 2475457429787144932, Int.ofNat 2218679461241757967, Int.negSucc 1804313090020503526, Int.ofNat 1263083374305139102, Int.negSucc 699455412704171831, Int.ofNat 251020169601605224,
    Int.negSucc 6120217695712165, Int.negSucc 52241956604411202, Int.ofNat 19883085720543567, Int.ofNat 11851519297734408, Int.negSucc 12801838739158898, Int.ofNat 733096034475151, Int.ofNat 4363784249352160, Int.negSucc 1749889479295083,
    Int.negSucc 816848426808431, Int.ofNat 671604910289655, Int.ofNat 80338214884001, Int.negSucc 161038435338680, Int.ofNat 36395164901458, Int.negSucc 20806762382140, Int.negSucc 41997791070772, Int.ofNat 97589010993331,
    Int.negSucc 9306057331287, Int.negSucc 89540367749210, Int.ofNat 45603605606920, Int.ofNat 46144522100740, Int.negSucc 43035568875026, Int.negSucc 14696276731196, Int.ofNat 25613459559134, Int.ofNat 2472389018237,
    Int.negSucc 12651215348218, Int.ofNat 268188401026, Int.ofNat 6353083484017, Int.negSucc 418021914893, Int.negSucc 3390912985591, Int.ofNat 190708612319, Int.ofNat 1746607582487, Int.ofNat 209805930,
    Int.negSucc 794714852016, Int.negSucc 103843384616, Int.ofNat 288738914928, Int.ofNat 126925051362, Int.negSucc 48404857893, Int.negSucc 99296207211, Int.negSucc 50096431560, Int.ofNat 53658335140,
    Int.ofNat 77118580158, Int.negSucc 8150546496, Int.negSucc 67217191760, Int.negSucc 30767156268, Int.ofNat 34373517746, Int.ofNat 53079097922, Int.ofNat 11943382405, Int.negSucc 39541526689,
    Int.negSucc 43527426391, Int.negSucc 9011803023, Int.ofNat 18609108166, Int.ofNat 23820705153, Int.ofNat 14787399405, Int.ofNat 3025761790, Int.negSucc 3520189673, Int.negSucc 4815714329,
    Int.negSucc 3709182164, Int.negSucc 2128300996, Int.negSucc 1011517645, Int.negSucc 413427527, Int.negSucc 146052491, Int.negSucc 46560896, Int.negSucc 12875139, Int.negSucc 3283604,
    Int.negSucc 704162, Int.negSucc 134596, Int.negSucc 16743, Int.ofNat 66, Int.ofNat 1169, Int.ofNat 533, Int.ofNat 171, Int.ofNat 47
],
  [
    Int.ofNat 645421224310324502, Int.negSucc 1242748197670315084, Int.ofNat 1100907006170588370, Int.negSucc 876990729694513212, Int.ofNat 601077159441971100, Int.negSucc 325140628129903703, Int.ofNat 109622896495066746, Int.ofNat 6287040249689684,
    Int.negSucc 29564498502833970, Int.ofNat 6970818237129233, Int.ofNat 12297106537626943, Int.negSucc 10305227669006506, Int.negSucc 760627096602262, Int.ofNat 5313312610791509, Int.negSucc 2155223071096365, Int.negSucc 1219745205674248,
    Int.ofNat 1195181302666238, Int.ofNat 57534306188072, Int.negSucc 360769713179353, Int.ofNat 66162083192588, Int.ofNat 18590485832424, Int.ofNat 46798760870, Int.ofNat 83723183536842, Int.negSucc 84807884623910,
    Int.negSucc 54436884312291, Int.ofNat 107801409965327, Int.negSucc 1946658694199, Int.negSucc 74969814679160, Int.ofNat 27139529097590, Int.ofNat 34425306461582, Int.negSucc 24124881568988, Int.negSucc 11331501321088,
    Int.ofNat 12944592507980, Int.ofNat 3451202641119, Int.negSucc 4683824406382, Int.negSucc 1765660984192, Int.ofNat 905240709593, Int.ofNat 1272664162114, Int.ofNat 229839412753, Int.negSucc 777936164424,
    Int.negSucc 357857247588, Int.ofNat 347844496788, Int.ofNat 233098079061, Int.negSucc 93839595189, Int.negSucc 96479697341, Int.negSucc 6182888585, Int.ofNat 3780822525, Int.ofNat 18913823763,
    Int.ofNat 44927417345, Int.ofNat 4597799089, Int.negSucc 60345300569, Int.negSucc 36674285797, Int.ofNat 46277720468, Int.ofNat 58550530302, Int.negSucc 5220834381, Int.negSucc 47300390200,
    Int.negSucc 35619633641, Int.negSucc 2848089534, Int.ofNat 21438993804, Int.ofNat 23800075955, Int.ofNat 12012600452, Int.ofNat 1089140968, Int.negSucc 4170226312, Int.negSucc 4843761641,
    Int.negSucc 3382772676, Int.negSucc 1858375321, Int.negSucc 848567019, Int.negSucc 330536954, Int.negSucc 114860511, Int.negSucc 34423438, Int.negSucc 9516920, Int.negSucc 2229072,
    Int.negSucc 481647, Int.negSucc 78168, Int.negSucc 8432, Int.ofNat 1367, Int.ofNat 1119, Int.ofNat 437, Int.ofNat 136, Int.ofNat 33
],
  [
    Int.negSucc 195216320263827806, Int.ofNat 367243789943417700, Int.negSucc 302541722957887411, Int.ofNat 210780567226678747, Int.negSucc 114288206833803781, Int.ofNat 37442919288313043, Int.ofNat 3552678914311826, Int.negSucc 9843793886132245,
    Int.negSucc 971828182779380, Int.ofNat 8508625929442575, Int.negSucc 5036363621414227, Int.negSucc 2535400152581263, Int.ofNat 4966192230791697, Int.negSucc 1630166513247170, Int.negSucc 1658702340343795, Int.ofNat 1548039014156135,
    Int.ofNat 73519850872894, Int.negSucc 617692138751664, Int.ofNat 156371946712834, Int.ofNat 106343327130101, Int.negSucc 12007103677975, Int.ofNat 24882868379184, Int.negSucc 120226586153523, Int.ofNat 32062305936527,
    Int.ofNat 121680015569526, Int.negSucc 86976301417601, Int.negSucc 56234852277759, Int.ofNat 81388642355455, Int.ofNat 7046094068938, Int.negSucc 49737641903854, Int.ofNat 9380214777963, Int.ofNat 23252672436476,
    Int.negSucc 9290531194148, Int.negSucc 8607140295436, Int.ofNat 5612158446245, Int.ofNat 2337668643994, Int.negSucc 2723219469774, Int.negSucc 299801722153, Int.ofNat 1137650085508, Int.negSucc 95169874882,
    Int.negSucc 423077050371, Int.ofNat 43972322595, Int.ofNat 131915722435, Int.ofNat 42594297358, Int.negSucc 7909087863, Int.negSucc 77431988725, Int.negSucc 51597575798, Int.ofNat 70284854852,
    Int.ofNat 78458340578, Int.negSucc 41279702197, Int.negSucc 81437973103, Int.ofNat 1095750815, Int.ofNat 60682548990, Int.ofNat 37640442687, Int.negSucc 15216141901, Int.negSucc 46492154507,
    Int.negSucc 32758473764, Int.ofNat 4989876411, Int.ofNat 25136210305, Int.ofNat 21422266231, Int.ofNat 9502442562, Int.negSucc 651349067, Int.negSucc 4864889796, Int.negSucc 4622994357,
    Int.negSucc 3056750379, Int.negSucc 1584532372, Int.negSucc 687873902, Int.negSucc 261759741, Int.negSucc 85265455, Int.negSucc 25502531, Int.negSucc 6465726, Int.negSucc 1534756,
    Int.negSucc 288577, Int.negSucc 45913, Int.negSucc 1846, Int.ofNat 1783, Int.ofNat 991, Int.ofNat 356, Int.ofNat 98, Int.ofNat 25
]
]

private def c2_LL_3_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 39124837354147324, Int.negSucc 71532175579126929, Int.ofNat 53709059450131398, Int.negSucc 31002418841662804, Int.ofNat 11214514586789443, Int.negSucc 190422381059015, Int.negSucc 1389815432818678, Int.negSucc 1681603194882652,
    Int.ofNat 3103090844972153, Int.negSucc 538842240298507, Int.negSucc 2912745529629863, Int.ofNat 3198996907701447, Int.negSucc 401594577659550, Int.negSucc 1871737211223953, Int.ofNat 1433087577485165, Int.ofNat 233713762099924,
    Int.negSucc 823128524534752, Int.ofNat 234964903902706, Int.ofNat 213014808056644, Int.negSucc 83450322386712, Int.negSucc 41150547469490, Int.negSucc 87775529593373, Int.ofNat 117031983933925, Int.ofNat 70911200673330,
    Int.negSucc 160451994213353, Int.ofNat 18666745532863, Int.ofNat 112115383036271, Int.negSucc 58709654087932, Int.negSucc 47080847179206, Int.ofNat 47773864485235, Int.ofNat 11208580821201, Int.negSucc 26203035466850,
    Int.negSucc 340524527397, Int.ofNat 12607549954539, Int.negSucc 787084195027, Int.negSucc 6255871547327, Int.ofNat 162511111656, Int.ofNat 3195436551334, Int.ofNat 223436523188, Int.negSucc 1518753682548,
    Int.negSucc 307959455347, Int.ofNat 603987414244, Int.ofNat 252684566804, Int.negSucc 161176470442, Int.negSucc 154722817178, Int.negSucc 14616641486, Int.ofNat 63754287585, Int.ofNat 57942631598,
    Int.ofNat 2522214559, Int.negSucc 42413583002, Int.negSucc 43295116334, Int.ofNat 3228054708, Int.ofNat 55019413824, Int.ofNat 38444652191, Int.negSucc 28472116031, Int.negSucc 52638156931,
    Int.negSucc 21360150494, Int.ofNat 12414741591, Int.ofNat 25417829398, Int.ofNat 19881847122, Int.ofNat 6490557301, Int.negSucc 2451027939, Int.negSucc 5094462618, Int.negSucc 4414781171,
    Int.negSucc 2669182368, Int.negSucc 1312194758, Int.negSucc 550600749, Int.negSucc 195937281, Int.negSucc 63447678, Int.negSucc 17362058, Int.negSucc 4469030, Int.negSucc 931540,
    Int.negSucc 178019, Int.negSucc 19736, Int.ofNat 956, Int.ofNat 1912, Int.ofNat 838, Int.ofNat 262, Int.ofNat 74, Int.ofNat 15
],
  [
    Int.negSucc 5300797687677557, Int.ofNat 9310154440209106, Int.negSucc 6083402986158044, Int.ofNat 2506244060614193, Int.negSucc 156344805335988, Int.negSucc 407528432475549, Int.ofNat 4714462657936, Int.negSucc 12820818250304,
    Int.ofNat 905684175161740, Int.negSucc 1667570760809923, Int.ofNat 1066178482609129, Int.ofNat 571770553836078, Int.negSucc 1520274377405559, Int.ofNat 819581204273160, Int.ofNat 487811577514118, Int.negSucc 845724157438367,
    Int.ofNat 198144257445016, Int.ofNat 309251733875637, Int.negSucc 154999370332907, Int.negSucc 95524148838790, Int.negSucc 12964817627365, Int.ofNat 168611400504878, Int.negSucc 26345089262571, Int.negSucc 181506136072933,
    Int.ofNat 121249448789515, Int.ofNat 87871853550128, Int.negSucc 130231108651720, Int.negSucc 2293839154636, Int.ofNat 80354035921219, Int.negSucc 27789718343601, Int.negSucc 33811344226254, Int.ofNat 23358876435923,
    Int.ofNat 10674041276130, Int.negSucc 11671180317468, Int.negSucc 3209606482159, Int.ofNat 3954960046825, Int.ofNat 1456944921251, Int.negSucc 733711793264, Int.negSucc 889536185826, Int.negSucc 146247524384,
    Int.ofNat 477889892641, Int.ofNat 209801287965, Int.negSucc 197839298473, Int.negSucc 96661219758, Int.ofNat 68769238495, Int.negSucc 54414714, Int.negSucc 39798357108, Int.ofNat 47848336120,
    Int.ofNat 52781054887, Int.negSucc 55848789834, Int.negSucc 71104873673, Int.ofNat 32978397016, Int.ofNat 73292929545, Int.ofNat 10917307967, Int.negSucc 42451232766, Int.negSucc 43421464721,
    Int.negSucc 14399247844, Int.ofNat 17898119586, Int.ofNat 27312448013, Int.ofNat 16177166690, Int.ofNat 3546327542, Int.negSucc 3637212809, Int.negSucc 5375925087, Int.negSucc 3995725367,
    Int.negSucc 2281552611, Int.negSucc 1066402808, Int.negSucc 417731174, Int.negSucc 146835228, Int.negSucc 43393293, Int.negSucc 12044588, Int.negSucc 2729792, Int.negSucc 586833,
    Int.negSucc 87419, Int.negSucc 7676, Int.ofNat 2760, Int.ofNat 1741, Int.ofNat 640, Int.ofNat 201, Int.ofNat 47, Int.ofNat 11
],
  [
    Int.ofNat 275602429353371, Int.negSucc 380305942819828, Int.negSucc 11278406971241, Int.ofNat 361529092624306, Int.negSucc 484336933317990, Int.ofNat 426848645683346, Int.negSucc 385680173048145, Int.ofNat 431859307511255,
    Int.negSucc 354932093882837, Int.negSucc 68050892821260, Int.ofNat 622285454709516, Int.negSucc 716254453325867, Int.ofNat 118170357536575, Int.ofNat 575882726311479, Int.negSucc 598692905440556, Int.ofNat 23660047591586,
    Int.ofNat 352767892061488, Int.negSucc 151651634085282, Int.negSucc 145735779519890, Int.ofNat 52319343887849, Int.ofNat 194285255484202, Int.negSucc 129985343546804, Int.negSucc 155113817702482, Int.ofNat 219020599757937,
    Int.ofNat 9359280321162, Int.negSucc 173706984442780, Int.ofNat 79049006218013, Int.ofNat 76920573684409, Int.negSucc 79734254988766, Int.negSucc 14885625373237, Int.ofNat 48100846717090, Int.negSucc 6067292407782,
    Int.negSucc 21817042005183, Int.ofNat 7895709532217, Int.ofNat 7985245557768, Int.negSucc 5066252811253, Int.negSucc 2423944158305, Int.ofNat 2512514764217, Int.ofNat 668030776934, Int.negSucc 1040939373190,
    Int.negSucc 252676521505, Int.ofNat 346610519415, Int.ofNat 177825697015, Int.negSucc 52436234587, Int.negSucc 141916599785, Int.negSucc 62595552150, Int.ofNat 94360256098, Int.ofNat 96292944383,
    Int.negSucc 42048239045, Int.negSucc 87379325517, Int.negSucc 7957937185, Int.ofNat 51225377337, Int.ofNat 44931136334, Int.ofNat 2228770507, Int.negSucc 44650729707, Int.negSucc 44588570142,
    Int.negSucc 2584626496, Int.ofNat 24988607606, Int.ofNat 24638650842, Int.ofNat 13064247512, Int.ofNat 919139705, Int.negSucc 4946735444, Int.negSucc 5162613206, Int.negSucc 3580496061,
    Int.negSucc 1893339476, Int.negSucc 825285703, Int.negSucc 316257438, Int.negSucc 101229288, Int.negSucc 30248373, Int.negSucc 7390686, Int.negSucc 1737859, Int.negSucc 303015,
    Int.negSucc 44429, Int.ofNat 1039, Int.ofNat 3027, Int.ofNat 1422, Int.ofNat 499, Int.ofNat 131, Int.ofNat 33, Int.ofNat 6
],
  [
    Int.ofNat 113941331113054, Int.negSucc 237819016826609, Int.ofNat 253084670904573, Int.negSucc 242764242818031, Int.ofNat 197684619442910, Int.negSucc 134514112611937, Int.ofNat 68999936609769, Int.ofNat 16535094241746,
    Int.negSucc 133079496892230, Int.ofNat 209975929758711, Int.negSucc 117493163255401, Int.negSucc 145835594820322, Int.ofNat 336258755740222, Int.negSucc 204271557712324, Int.negSucc 133059131207473, Int.ofNat 260534759165519,
    Int.negSucc 30958889828503, Int.negSucc 193653363694784, Int.ofNat 59253131580219, Int.ofNat 228335264274356, Int.negSucc 210281634169045, Int.negSucc 115496249194563, Int.ofNat 292584000444069, Int.negSucc 91071992927861,
    Int.negSucc 179885836821861, Int.ofNat 172262218444989, Int.ofNat 30499595902706, Int.negSucc 124869239140377, Int.ofNat 36141306262253, Int.ofNat 55636007723552, Int.negSucc 37839415361609, Int.negSucc 16669567193629,
    Int.ofNat 22926062779096, Int.ofNat 3468087364351, Int.negSucc 11871907961345, Int.negSucc 752081036414, Int.ofNat 5959451149338, Int.ofNat 522286373752, Int.negSucc 2863504131905, Int.negSucc 511616228995,
    Int.ofNat 1224112682727, Int.ofNat 402980014357, Int.negSucc 420249201295, Int.negSucc 247479759047, Int.ofNat 86705790353, Int.ofNat 109084023329, Int.ofNat 11885358021, Int.negSucc 14129440830,
    Int.negSucc 9917806995, Int.negSucc 38116906944, Int.negSucc 25347565945, Int.ofNat 49986118473, Int.ofNat 58690573294, Int.negSucc 19922698118, Int.negSucc 58845764189, Int.negSucc 28778547514,
    Int.ofNat 7951651839, Int.ofNat 26107225557, Int.ofNat 23710625050, Int.ofNat 8911230044, Int.negSucc 1869567331, Int.negSucc 5376084770, Int.negSucc 4981607606, Int.negSucc 3058166659,
    Int.negSucc 1507111789, Int.negSucc 633531837, Int.negSucc 220708527, Int.negSucc 71042052, Int.negSucc 18657544, Int.negSucc 4736021, Int.negSucc 918251, Int.negSucc 166723,
    Int.negSucc 12072, Int.ofNat 3664, Int.ofNat 2824, Int.ofNat 1139, Int.ofNat 333, Int.ofNat 94, Int.ofNat 18, Int.ofNat 3
],
  [
    Int.negSucc 57561647174261, Int.ofNat 109492171259400, Int.negSucc 91620522672927, Int.ofNat 60538737013863, Int.negSucc 19507606565504, Int.negSucc 25471420595355, Int.ofNat 67728584358044, Int.negSucc 100192508442190,
    Int.ofNat 105124491256948, Int.negSucc 65105916855828, Int.negSucc 7612001441853, Int.ofNat 47268216055305, Int.negSucc 5228375942968, Int.negSucc 59728604746510, Int.ofNat 15630717518086, Int.ofNat 131857023328646,
    Int.negSucc 172132776022045, Int.negSucc 41118418203624, Int.ofNat 301527228840652, Int.negSucc 251031528168229, Int.negSucc 107188425762492, Int.ofNat 350195089394954, Int.negSucc 182152627340274, Int.negSucc 160689807687858,
    Int.ofNat 251757703267737, Int.negSucc 42399989548128, Int.negSucc 146372493088148, Int.ofNat 103700372435916, Int.ofNat 37671315859435, Int.negSucc 74394720525828, Int.ofNat 8922256588082, Int.ofNat 34822617497107,
    Int.negSucc 14065184628785, Int.negSucc 12980543793198, Int.ofNat 7684113864767, Int.ofNat 4774244187427, Int.negSucc 2639606025661, Int.negSucc 2092011287280, Int.ofNat 508136291673, Int.ofNat 1019309131912,
    Int.ofNat 48107514442, Int.negSucc 470195035404, Int.negSucc 71026073643, Int.ofNat 207765578826, Int.negSucc 1703895984, Int.negSucc 115727370120, Int.ofNat 47825131357, Int.ofNat 99653535850,
    Int.negSucc 54394750299, Int.negSucc 99581821619, Int.ofNat 28651564224, Int.ofNat 84803480088, Int.ofNat 16627364740, Int.negSucc 40018364396, Int.negSucc 46274934932, Int.negSucc 21939267800,
    Int.ofNat 15788178876, Int.ofNat 30428188986, Int.ofNat 18815749118, Int.ofNat 4824497091, Int.negSucc 3530515529, Int.negSucc 5923119303, Int.negSucc 4434601143, Int.negSucc 2532855249,
    Int.negSucc 1178229164, Int.negSucc 449872677, Int.negSucc 156329255, Int.negSucc 44139273, Int.negSucc 12022697, Int.negSucc 2533099, Int.negSucc 522594, Int.negSucc 62394,
    Int.negSucc 655, Int.ofNat 4830, Int.ofNat 2369, Int.ofNat 786, Int.ofNat 242, Int.ofNat 53, Int.ofNat 12, Int.ofNat 1
],
  [
    Int.negSucc 108791886752512, Int.ofNat 219577230494031, Int.negSucc 225091306894667, Int.ofNat 230616216774398, Int.negSucc 231572448830557, Int.ofNat 220933097346362, Int.negSucc 192785007699289, Int.ofNat 141141801886761,
    Int.negSucc 65791899204647, Int.negSucc 24848195230266, Int.ofNat 107929227767090, Int.negSucc 162304566256239, Int.ofNat 184759108478584, Int.negSucc 184789534529442, Int.ofNat 137603809646705, Int.ofNat 11989182127040,
    Int.negSucc 244050126973916, Int.ofNat 376441449098479, Int.negSucc 210919877103221, Int.negSucc 175400944203923, Int.ofNat 413031633396964, Int.negSucc 239613196902863, Int.negSucc 148056563824430, Int.ofNat 315058408951913,
    Int.negSucc 121280010366535, Int.negSucc 141996629826919, Int.ofNat 168218840021496, Int.negSucc 4742712915177, Int.negSucc 98796497037587, Int.ofNat 48407749982075, Int.ofNat 34407966433145, Int.negSucc 37848433841148,
    Int.negSucc 4869188505200, Int.ofNat 19204092054514, Int.negSucc 2838790492481, Int.negSucc 7616396712429, Int.ofNat 2806981028198, Int.ofNat 2621120360430, Int.negSucc 1473939068918, Int.negSucc 932980161239,
    Int.ofNat 552907268446, Int.ofNat 436850953026, Int.negSucc 111185597837, Int.negSucc 261612838031, Int.negSucc 62034273562, Int.ofNat 155401214458, Int.ofNat 108532584295, Int.negSucc 71512893682,
    Int.negSucc 93732064426, Int.ofNat 4008792094, Int.ofNat 47201848512, Int.ofNat 41117394489, Int.ofNat 12386317333, Int.negSucc 42517117325, Int.negSucc 53142748976, Int.negSucc 5870052064,
    Int.ofNat 26858498391, Int.ofNat 26759582649, Int.ofNat 14926536274, Int.ofNat 1393098762, Int.negSucc 5467772278, Int.negSucc 5629250465, Int.negSucc 3888360457, Int.negSucc 2027637054,
    Int.negSucc 856814900, Int.negSucc 322557834, Int.negSucc 98133413, Int.negSucc 28619299, Int.negSucc 6482657, Int.negSucc 1465936, Int.negSucc 217342, Int.negSucc 23233,
    Int.ofNat 6358, Int.ofNat 4416, Int.ofNat 1719, Int.ofNat 581, Int.ofNat 139, Int.ofNat 35, Int.ofNat 5, Int.ofNat 0
],
  [
    Int.ofNat 37023304559081, Int.negSucc 66517148797034, Int.ofNat 42926678877753, Int.negSucc 3654961428074, Int.negSucc 52055943790028, Int.ofNat 121243635933407, Int.negSucc 199671332866409, Int.ofNat 275825157907264,
    Int.negSucc 335304943484852, Int.ofNat 356370589477705, Int.negSucc 321927556190328, Int.ofNat 221514120230466, Int.negSucc 64362803451743, Int.negSucc 128525535509495, Int.ofNat 314200540940379, Int.negSucc 417190265160619,
    Int.ofNat 336671991389524, Int.negSucc 38954078670620, Int.negSucc 324348748141481, Int.ofNat 466459195759752, Int.negSucc 229969884612311, Int.negSucc 181319399508582, Int.ofNat 371940768029663, Int.negSucc 182760189670854,
    Int.negSucc 132169136040898, Int.ofNat 224038897834774, Int.negSucc 61188158370201, Int.negSucc 104481896207645, Int.ofNat 93519955497362, Int.ofNat 15049608601869, Int.negSucc 57408679262510, Int.ofNat 14038297313527,
    Int.ofNat 24570551192661, Int.negSucc 14840626433140, Int.negSucc 8781644228827, Int.ofNat 9583025450208, Int.ofNat 3145267472797, Int.negSucc 5119849006585, Int.negSucc 1383405705840, Int.ofNat 2359905696326,
    Int.ofNat 765205562093, Int.negSucc 915616735827, Int.negSucc 439255194550, Int.ofNat 277676576636, Int.ofNat 215853057131, Int.negSucc 57744063641, Int.negSucc 68384555039, Int.ofNat 21036988204,
    Int.negSucc 14830382552, Int.negSucc 46229437788, Int.ofNat 42496349469, Int.ofNat 74174135913, Int.negSucc 18060192859, Int.negSucc 67174570710, Int.negSucc 30686500681, Int.ofNat 8592720468,
    Int.ofNat 27467647371, Int.ofNat 26179703263, Int.ofNat 9590651834, Int.negSucc 2458283770, Int.negSucc 5910583824, Int.negSucc 5381930109, Int.negSucc 3210904548, Int.negSucc 1522669459,
    Int.negSucc 624019621, Int.negSucc 205352971, Int.negSucc 64122816, Int.negSucc 15544993, Int.negSucc 3787417, Int.negSucc 638853, Int.negSucc 99463, Int.ofNat 3104,
    Int.ofNat 7102, Int.ofNat 3468, Int.ofNat 1294, Int.ofNat 342, Int.ofNat 95, Int.ofNat 16, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 234037718567632, Int.negSucc 470322512771791, Int.ofNat 473666509101361, Int.negSucc 476597804809258, Int.ofNat 470727226082305, Int.negSucc 449662984408684, Int.ofNat 401206425559614, Int.negSucc 317691703652889,
    Int.ofNat 191230658509600, Int.negSucc 26091096318376, Int.negSucc 162837838805027, Int.ofNat 341684704770174, Int.negSucc 464490751302904, Int.ofNat 481226699647483, Int.negSucc 354088474407459, Int.ofNat 86620779144166,
    Int.ofNat 246424957408185, Int.negSucc 481068302893303, Int.ofNat 447603735759497, Int.negSucc 121852506491136, Int.negSucc 273344545010740, Int.ofNat 416767057064365, Int.negSucc 199409325405129, Int.negSucc 143697153607049,
    Int.ofNat 271616755485967, Int.negSucc 111533937442355, Int.negSucc 102000107186482, Int.ofNat 137438810460691, Int.negSucc 18493927083947, Int.negSucc 68873452596050, Int.ofNat 42459441080527, Int.ofNat 18419086397336,
    Int.negSucc 28603822084774, Int.negSucc 950750591601, Int.ofNat 14372091659294, Int.negSucc 1361337988038, Int.negSucc 6683886110512, Int.ofNat 519826051329, Int.ofNat 3074243658427, Int.ofNat 32961374598,
    Int.negSucc 1362700620560, Int.negSucc 117348193588, Int.ofNat 577911865106, Int.ofNat 41743984488, Int.negSucc 265372901147, Int.ofNat 27948398584, Int.ofNat 165474488727, Int.negSucc 52759048318,
    Int.negSucc 134060892222, Int.ofNat 35088920412, Int.ofNat 103586148128, Int.ofNat 10783775975, Int.negSucc 47612865232, Int.negSucc 45568201692, Int.negSucc 22886942443, Int.ofNat 17008329714,
    Int.ofNat 34055695942, Int.ofNat 19607890482, Int.ofNat 4048127014, Int.negSucc 4280299888, Int.negSucc 6549218156, Int.negSucc 4634687860, Int.negSucc 2518585065, Int.negSucc 1131009123,
    Int.negSucc 404776575, Int.negSucc 135519752, Int.negSucc 35122364, Int.negSucc 9142993, Int.negSucc 1689871, Int.negSucc 314830, Int.negSucc 17344, Int.ofNat 8803,
    Int.ofNat 6397, Int.ofNat 2679, Int.ofNat 786, Int.ofNat 236, Int.ofNat 44, Int.ofNat 10, Int.ofNat 0, Int.negSucc 0
]
]

private def c2_LL_3_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 57591238557582, Int.ofNat 104049786606487, Int.negSucc 71081674193794, Int.ofNat 15166437328656, Int.ofNat 62970939848332, Int.negSucc 161844758941263, Int.ofNat 275257683806364, Int.negSucc 392159084008463,
    Int.ofNat 493906078676846, Int.negSucc 555355265252636, Int.ofNat 548302847575111, Int.negSucc 448912431926744, Int.ofNat 251401648539428, Int.ofNat 20803220907830, Int.negSucc 303571561773542, Int.ofNat 500459659356089,
    Int.negSucc 508901721280658, Int.ofNat 286017740984713, Int.ofNat 85730854367458, Int.negSucc 393447273762148, Int.ofNat 422582245030243, Int.negSucc 151291606998850, Int.negSucc 189497272640621, Int.ofNat 307226588362217,
    Int.negSucc 136953484161282, Int.negSucc 105471961471955, Int.ofNat 173508068637097, Int.negSucc 52107170928710, Int.negSucc 73973068469206, Int.ofNat 73481828627928, Int.ofNat 3665959382977, Int.negSucc 41711625389751,
    Int.ofNat 14826013321781, Int.ofNat 15345301849532, Int.negSucc 11197156026609, Int.negSucc 3954271009645, Int.ofNat 5313567204624, Int.ofNat 740714970168, Int.negSucc 2105533261617, Int.negSucc 179518559230,
    Int.ofNat 870978433307, Int.ofNat 157631770944, Int.negSucc 440796185218, Int.negSucc 176414225062, Int.ofNat 251579695908, Int.ofNat 166849807819, Int.negSucc 131469429839, Int.negSucc 126742634192,
    Int.ofNat 39993368236, Int.ofNat 63657583707, Int.ofNat 25015081479, Int.ofNat 8420230709, Int.negSucc 41152746891, Int.negSucc 57929718746, Int.negSucc 3665457798, Int.ofNat 32766346514,
    Int.ofNat 27979665841, Int.ofNat 14110368051, Int.ofNat 215366324, Int.negSucc 6613058559, Int.negSucc 5994169353, Int.negSucc 3861272076, Int.negSucc 1917248274, Int.negSucc 751742039,
    Int.negSucc 270504960, Int.negSucc 75013608, Int.negSucc 20785233, Int.negSucc 4134386, Int.negSucc 861015, Int.negSucc 85788, Int.ofNat 4085, Int.ofNat 10611,
    Int.ofNat 5127, Int.ofNat 1691, Int.ofNat 549, Int.ofNat 114, Int.ofNat 28, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 291026225682978, Int.ofNat 584634208113041, Int.negSucc 592395216212111, Int.ofNat 600131171311981, Int.negSucc 602478122039897, Int.ofNat 588967607956311, Int.negSucc 549470916121912, Int.ofNat 471255823500228,
    Int.negSucc 346066759870229, Int.ofNat 171236123026945, Int.ofNat 42145603139074, Int.negSucc 265970020422191, Int.ofNat 454146064053018, Int.negSucc 548523608010188, Int.ofNat 500117964744570, Int.negSucc 292493044554788,
    Int.negSucc 23639315178428, Int.ofNat 328768554800291, Int.negSucc 467135747184100, Int.ofNat 346497257221523, Int.negSucc 30720571288122, Int.negSucc 264470883561946, Int.ofNat 322607908413136, Int.negSucc 126024432005876,
    Int.negSucc 124010270986609, Int.ofNat 199655635510998, Int.negSucc 74714787368852, Int.negSucc 76043043166458, Int.ofNat 99029639799323, Int.negSucc 14134990004074, Int.negSucc 50595213984544, Int.ofNat 32737059385565,
    Int.ofNat 12399677261901, Int.negSucc 22200591945191, Int.ofNat 2331066862926, Int.ofNat 10734146181675, Int.negSucc 4442178665632, Int.negSucc 4551512431894, Int.ofNat 2909085395176, Int.ofNat 1977514302858,
    Int.negSucc 1340424797917, Int.negSucc 949155012030, Int.ofNat 463949951428, Int.ofNat 466930883178, Int.negSucc 112960950556, Int.negSucc 198814041019, Int.ofNat 30399040002, Int.ofNat 46016139418,
    Int.negSucc 49454210520, Int.ofNat 24258587055, Int.ofNat 82754476067, Int.negSucc 21120632609, Int.negSucc 80260546682, Int.negSucc 26866779531, Int.ofNat 17575076199, Int.ofNat 29995906130,
    Int.ofNat 26236371675, Int.ofNat 7918032635, Int.negSucc 4570136672, Int.negSucc 6708236722, Int.negSucc 5448997182, Int.negSucc 3030805648, Int.negSucc 1315157740, Int.negSucc 510311628,
    Int.negSucc 151744722, Int.negSucc 44699334, Int.negSucc 9486171, Int.negSucc 2141357, Int.negSucc 271649, Int.negSucc 21182, Int.ofNat 15249, Int.ofNat 9019,
    Int.ofNat 3402, Int.ofNat 1196, Int.ofNat 272, Int.ofNat 73, Int.ofNat 9, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 107893456680672, Int.negSucc 205500353086863, Int.ofNat 174282056010825, Int.negSucc 121211014977098, Int.ofNat 45798747606646, Int.ofNat 51681141674216, Int.negSucc 167020953246070, Int.ofNat 292810695204822,
    Int.negSucc 413049550558491, Int.ofNat 507833862391152, Int.negSucc 548598050687195, Int.ofNat 511768148351246, Int.negSucc 379146271990886, Int.ofNat 160621650164116, Int.ofNat 105714337228024, Int.negSucc 343112046722397,
    Int.ofNat 462452392599105, Int.negSucc 397604880958339, Int.ofNat 157873166409624, Int.ofNat 143170149816746, Int.negSucc 335821294933092, Int.ofNat 297027836760930, Int.negSucc 68536041287871, Int.negSucc 162775069298459,
    Int.ofNat 215990838530160, Int.negSucc 79769602888333, Int.negSucc 82268615146658, Int.ofNat 117866866140201, Int.negSucc 30848193494452, Int.negSucc 53827273887508, Int.ofNat 49028075838849, Int.ofNat 5084866557505,
    Int.negSucc 29804661277898, Int.ofNat 10524938191414, Int.ofNat 12973663344387, Int.negSucc 10231405162906, Int.negSucc 4968208196286, Int.ofNat 6365933314403, Int.ofNat 1969870368143, Int.negSucc 3201699591007,
    Int.negSucc 859771004162, Int.ofNat 1397802668823, Int.ofNat 366860380060, Int.negSucc 580090383885, Int.negSucc 114793510883, Int.ofNat 280661799919, Int.negSucc 4807926219, Int.negSucc 185784633798,
    Int.ofNat 34834783413, Int.ofNat 137608840654, Int.negSucc 3159623064, Int.negSucc 72621451764, Int.negSucc 40725231930, Int.negSucc 12368238189, Int.ofNat 21880659266, Int.ofNat 37106616025,
    Int.ofNat 17886271974, Int.ofNat 544995970, Int.negSucc 5940884045, Int.negSucc 6993082638, Int.negSucc 4445985378, Int.negSucc 2165990184, Int.negSucc 910158899, Int.negSucc 291108823,
    Int.negSucc 91182538, Int.negSucc 20568241, Int.negSucc 4955828, Int.negSucc 720580, Int.negSucc 99203, Int.ofNat 17036, Int.ofNat 14385, Int.ofNat 6395,
    Int.ofNat 2448, Int.ofNat 615, Int.ofNat 177, Int.ofNat 25, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 235601212025587, Int.negSucc 474673156965327, Int.ofNat 486110676452358, Int.negSucc 500504398642165, Int.ofNat 514734747464150, Int.negSucc 519350088857515, Int.ofNat 507043573993914, Int.negSucc 465295723912338,
    Int.ofNat 386532957199123, Int.negSucc 263365536978146, Int.ofNat 100374329215705, Int.ofNat 88186589003000, Int.negSucc 270492811513700, Int.ofNat 403547352387975, Int.negSucc 441744812328874, Int.ofNat 355195513314845,
    Int.negSucc 155057687798725, Int.negSucc 97464910036193, Int.ofNat 295522756831338, Int.negSucc 340424705028416, Int.ofNat 202229077109698, Int.ofNat 34666118452139, Int.negSucc 211624396860424, Int.ofNat 211950679980580,
    Int.negSucc 57893376449784, Int.negSucc 100843268770541, Int.ofNat 131808680088421, Int.negSucc 40157167767008, Int.negSucc 56593396062963, Int.ofNat 63714208414338, Int.negSucc 5438764528191, Int.negSucc 33949965214513,
    Int.ofNat 20417173804625, Int.ofNat 10297593386452, Int.negSucc 15074680611656, Int.negSucc 1474103216024, Int.ofNat 8097161517547, Int.negSucc 345421081562, Int.negSucc 3840777361217, Int.ofNat 425629650366,
    Int.ofNat 1738987076005, Int.negSucc 325324901169, Int.negSucc 806017350472, Int.ofNat 246176420998, Int.ofNat 418467501280, Int.negSucc 170176020689, Int.negSucc 242308754483, Int.ofNat 87055482590,
    Int.ofNat 126734427499, Int.negSucc 5873088194, Int.negSucc 24377202732, Int.negSucc 36679577299, Int.negSucc 52054807019, Int.ofNat 3768230694, Int.ofNat 42038690980, Int.ofNat 27474229974,
    Int.ofNat 9239895803, Int.negSucc 2774304280, Int.negSucc 7975241250, Int.negSucc 6001609052, Int.negSucc 3354017125, Int.negSucc 1534620957, Int.negSucc 530091417, Int.negSucc 176750016,
    Int.negSucc 42328225, Int.negSucc 10801217, Int.negSucc 1720450, Int.negSucc 297291, Int.ofNat 7713, Int.ofNat 20230, Int.ofNat 11200, Int.ofNat 4691,
    Int.ofNat 1307, Int.ofNat 403, Int.ofNat 65, Int.ofNat 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 120206825090383, Int.ofNat 233616645461682, Int.negSucc 212244493757313, Int.ofNat 175888314385613, Int.negSucc 122757974334130, Int.ofNat 52829762791130, Int.ofNat 33424732759782, Int.negSucc 131353786391845,
    Int.ofNat 233053784099110, Int.negSucc 324359376131900, Int.ofNat 387354890883619, Int.negSucc 401296231348096, Int.ofNat 349779180250921, Int.negSucc 227875525030360, Int.ofNat 51348977429291, Int.ofNat 138912120149381,
    Int.negSucc 283430029138574, Int.ofNat 322850454166658, Int.negSucc 231646364850542, Int.ofNat 43008713868064, Int.ofNat 148678318222094, Int.negSucc 235717066683294, Int.ofNat 168827858136217, Int.negSucc 4331026200190,
    Int.negSucc 128588302039091, Int.ofNat 134936151039178, Int.negSucc 33402753611151, Int.negSucc 65787438553086, Int.ofNat 75347879238727, Int.negSucc 13426940709156, Int.negSucc 38188151966920, Int.ofNat 31550853912429,
    Int.ofNat 5144511919214, Int.negSucc 19679726173522, Int.ofNat 5423055268165, Int.ofNat 7698695409103, Int.negSucc 5103754998974, Int.negSucc 2186383022271, Int.ofNat 2993380436608, Int.ofNat 542297111090,
    Int.negSucc 1590162151765, Int.negSucc 216133279495, Int.ofNat 840511270128, Int.ofNat 157971719585, Int.negSucc 422109775723, Int.negSucc 98022788071, Int.ofNat 170972069328, Int.ofNat 14118083378,
    Int.negSucc 27128086286, Int.ofNat 62006111648, Int.negSucc 18394724371, Int.negSucc 90672568676, Int.negSucc 18183491531, Int.ofNat 36237604867, Int.ofNat 32614069210, Int.ofNat 21115093140,
    Int.ofNat 3436328908, Int.negSucc 7669732692, Int.negSucc 7342960481, Int.negSucc 4873155354, Int.negSucc 2445082468, Int.negSucc 916837470, Int.negSucc 325992635, Int.negSucc 82896175,
    Int.negSucc 22316522, Int.negSucc 3809658, Int.negSucc 747284, Int.negSucc 30254, Int.ofNat 23360, Int.ofNat 18194, Int.ofNat 8418, Int.ofNat 2618,
    Int.ofNat 868, Int.ofNat 154, Int.ofNat 39, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 143338577089834, Int.ofNat 290729943197055, Int.negSucc 300229716181395, Int.ofNat 315507908521426, Int.negSucc 331380016054845, Int.ofNat 345366889125034, Int.negSucc 349387018300564, Int.ofNat 338292536566611,
    Int.negSucc 302942532730050, Int.ofNat 239339675898447, Int.negSucc 144659964931093, Int.ofNat 25592671673905, Int.ofNat 102963430513132, Int.negSucc 216188388034606, Int.ofNat 282598682777795, Int.negSucc 277143717069217,
    Int.ofNat 188639776399832, Int.negSucc 40460373117980, Int.negSucc 116755775156108, Int.ofNat 212567264412046, Int.negSucc 198804847320236, Int.ofNat 82846561624286, Int.ofNat 65538693431373, Int.negSucc 147713455048442,
    Int.ofNat 116106825469989, Int.negSucc 7843647721909, Int.negSucc 80255084219540, Int.ofNat 78879150730371, Int.negSucc 12106961003678, Int.negSucc 44359382869519, Int.ofNat 40613714266772, Int.ofNat 1806681280600,
    Int.negSucc 25008571232096, Int.ofNat 12783759033094, Int.ofNat 6826224941970, Int.negSucc 10913049570541, Int.ofNat 1084887792074, Int.ofNat 6164476789815, Int.negSucc 2254312616587, Int.negSucc 3006799351604,
    Int.ofNat 1431395731935, Int.ofNat 1393962611698, Int.negSucc 667571113165, Int.negSucc 603034616986, Int.ofNat 311033670530, Int.ofNat 208935030782, Int.negSucc 201999524873, Int.negSucc 30927698018,
    Int.ofNat 167293338438, Int.negSucc 5283316137, Int.negSucc 113715110348, Int.negSucc 32618498801, Int.ofNat 16404184130, Int.ofNat 29116353856, Int.ofNat 34597931800, Int.ofNat 12576241161,
    Int.negSucc 5260551127, Int.negSucc 7896294140, Int.negSucc 6621598974, Int.negSucc 3677633121, Int.negSucc 1507004881, Int.negSucc 572697056, Int.negSucc 154758617, Int.negSucc 43876151,
    Int.negSucc 7941465, Int.negSucc 1693492, Int.negSucc 130437, Int.ofNat 16575, Int.ofNat 27217, Int.ofNat 14107, Int.ofNat 4943, Int.ofNat 1762,
    Int.ofNat 346, Int.ofNat 93, Int.ofNat 8, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90858939631229, Int.negSucc 177796091319292, Int.ofNat 166432909215071, Int.negSucc 146248316703814, Int.ofNat 116653920449167, Int.negSucc 76542610358612, Int.ofNat 25657590938749, Int.ofNat 34103517883104,
    Int.negSucc 99937818850012, Int.ofNat 163447290674882, Int.negSucc 216581336726936, Int.ofNat 244402929275902, Int.negSucc 237933121832285, Int.ofNat 186586530142676, Int.negSucc 96236907047758, Int.negSucc 19268674044642,
    Int.ofNat 127049715225591, Int.negSucc 190842765745752, Int.ofNat 182582285905725, Int.negSucc 99073030412538, Int.negSucc 21148615273945, Int.ofNat 119642671107872, Int.negSucc 138761477934581, Int.ofNat 72150832151665,
    Int.ofNat 28924329593590, Int.negSucc 90897369334715, Int.ofNat 70282050488242, Int.negSucc 352987294074, Int.negSucc 50689361756650, Int.ofNat 43479320076807, Int.ofNat 2405448547662, Int.negSucc 29969877745279,
    Int.ofNat 17635465401377, Int.ofNat 7002731078129, Int.negSucc 15645111325996, Int.ofNat 4095813429058, Int.ofNat 8725981869932, Int.negSucc 5495020231463, Int.negSucc 3894766430175, Int.ofNat 3636664589204,
    Int.ofNat 1506060151135, Int.negSucc 1870562815824, Int.negSucc 483865488258, Int.ofNat 897121717404, Int.ofNat 81852185170, Int.negSucc 463306862782, Int.ofNat 40052441134, Int.ofNat 254017895853,
    Int.negSucc 24722242647, Int.negSucc 105817388814, Int.negSucc 27904413729, Int.negSucc 18081056565, Int.ofNat 14869445497, Int.ofNat 47065832085, Int.ofNat 23304621031, Int.negSucc 51526700,
    Int.negSucc 6909051955, Int.negSucc 8370062991, Int.negSucc 5212681746, Int.negSucc 2355088419, Int.negSucc 959283630, Int.negSucc 275764429, Int.negSucc 82276369, Int.negSucc 15710204,
    Int.negSucc 3565536, Int.negSucc 352765, Int.negSucc 13874, Int.ofNat 37026, Int.ofNat 22004, Int.ofNat 8786, Int.ofNat 3377, Int.ofNat 734,
    Int.ofNat 210, Int.ofNat 20, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 74130943305332, Int.negSucc 151163127539405, Int.ofNat 156974901927321, Int.negSucc 167474476455670, Int.ofNat 178440177562430, Int.negSucc 190277193265848, Int.ofNat 197038140830035, Int.negSucc 197595068776513,
    Int.ofNat 184921177448639, Int.negSucc 157804452665431, Int.ofNat 111747130513902, Int.negSucc 49965604025318, Int.negSucc 22839104484354, Int.ofNat 94147227694734, Int.negSucc 147548328657725, Int.ofNat 167106137917531,
    Int.negSucc 140068918720570, Int.ofNat 71493684883711, Int.ofNat 20661998874869, Int.negSucc 98668462737108, Int.ofNat 128422439629575, Int.negSucc 93674109568530, Int.ofNat 12767689753133, Int.ofNat 63377196619468,
    Int.negSucc 88828291201645, Int.ofNat 49348107709078, Int.ofNat 17410657831976, Int.negSucc 54776275697069, Int.ofNat 39220372409570, Int.ofNat 6393598655080, Int.negSucc 32789064123854, Int.ofNat 19285688051110,
    Int.ofNat 7922633116848, Int.negSucc 18150928087487, Int.ofNat 5728947770750, Int.ofNat 9682588091695, Int.negSucc 7721102004225, Int.negSucc 3627988940070, Int.ofNat 5325584183904, Int.ofNat 837947472314,
    Int.negSucc 2852394435551, Int.ofNat 110373453294, Int.ofNat 1368288933957, Int.negSucc 297110618997, Int.negSucc 634704105096, Int.ofNat 226203071351, Int.ofNat 266331214436, Int.negSucc 93546979099,
    Int.negSucc 52546903784, Int.negSucc 49282400, Int.negSucc 65116597288, Int.negSucc 7772170099, Int.ofNat 55430659073, Int.ofNat 32833699775, Int.ofNat 8282171131, Int.negSucc 3578255080,
    Int.negSucc 9756341931, Int.negSucc 6941961441, Int.negSucc 3500382533, Int.negSucc 1533598766, Int.negSucc 469516161, Int.negSucc 147374679, Int.negSucc 29625426, Int.negSucc 7079326,
    Int.negSucc 798777, Int.negSucc 91766, Int.ofNat 44720, Int.ofNat 31780, Int.ofNat 14681, Int.ofNat 6106, Int.ofNat 1481, Int.ofNat 450,
    Int.ofNat 47, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 50802760551150, Int.ofNat 99649338175894, Int.negSucc 94310559629444, Int.ofNat 84500116977384, Int.negSucc 70221636646818, Int.ofNat 50349725784509, Int.negSucc 25006617747094, Int.negSucc 5724549927877,
    Int.ofNat 40232111785819, Int.negSucc 75434305243724, Int.ofNat 106867235419383, Int.negSucc 127853457570266, Int.ofNat 132447333180048, Int.negSucc 114634081340250, Int.ofNat 74258976223279, Int.negSucc 15874984770315,
    Int.negSucc 46444536929905, Int.ofNat 94487524063021, Int.negSucc 109494732525420, Int.ofNat 82696274101887, Int.negSucc 23247169949439, Int.negSucc 42490229756670, Int.ofNat 79844910665745, Int.negSucc 68860818309111,
    Int.ofNat 18137417588663, Int.ofNat 35871686235128, Int.negSucc 54544968094743, Int.ofNat 29218732147481, Int.ofNat 13289479580970, Int.negSucc 33637539732086, Int.ofNat 18558897732703, Int.ofNat 8823528402284,
    Int.negSucc 19225928339952, Int.ofNat 6563640739043, Int.ofNat 9168986607306, Int.negSucc 8603821093672, Int.negSucc 2025601699644, Int.ofNat 5689128128613, Int.negSucc 744957309729, Int.negSucc 2902219285088,
    Int.ofNat 1215051234760, Int.ofNat 1299709861649, Int.negSucc 919169317517, Int.negSucc 517871227568, Int.ofNat 511535625927, Int.ofNat 133223711050, Int.negSucc 198486637609, Int.ofNat 59561312833,
    Int.ofNat 40049312887, Int.negSucc 121143527724, Int.negSucc 30558502211, Int.ofNat 57032499460, Int.ofNat 37163116840, Int.ofNat 19496947982, Int.ofNat 2739160215, Int.negSucc 10323011087,
    Int.negSucc 8643192509, Int.negSucc 4949212586, Int.negSucc 2342486667, Int.negSucc 764609735, Int.negSucc 252446243, Int.negSucc 53386576, Int.negSucc 13360789, Int.negSucc 1632950,
    Int.negSucc 255604, Int.ofNat 45356, Int.ofNat 42141, Int.ofNat 23005, Int.ofNat 10414, Int.ofNat 2835, Int.ofNat 918, Int.ofNat 106,
    Int.ofNat 26, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36356547800654, Int.ofNat 73515631069309, Int.negSucc 76914012747529, Int.ofNat 81407999023121, Int.negSucc 87445368759142, Int.ofNat 92837374934830, Int.negSucc 97295544455572, Int.ofNat 97857166626512,
    Int.negSucc 93586683448506, Int.ofNat 81492440127120, Int.negSucc 61168098389668, Int.ofNat 31977707925784, Int.ofNat 3415804435988, Int.negSucc 40131584266534, Int.ofNat 71085609034931, Int.negSucc 86876460419491,
    Int.ofNat 81774658465275, Int.negSucc 52585365324404, Int.ofNat 7518146342568, Int.ofNat 39508695256286, Int.negSucc 68545207308687, Int.ofNat 65239561010672, Int.negSucc 31233709601311, Int.negSucc 16664487710497,
    Int.ofNat 48429453413625, Int.negSucc 45874958122516, Int.ofNat 13650023065852, Int.ofNat 22793790440128, Int.negSucc 33299923980236, Int.ofNat 15014172360679, Int.ofNat 10656751034941, Int.negSucc 20331858198922,
    Int.ofNat 7356690075526, Int.ofNat 8688817793311, Int.negSucc 9247525312675, Int.ofNat 298710975034, Int.ofNat 5040204159309, Int.negSucc 3091546745791, Int.negSucc 1759392628137, Int.ofNat 2744547330824,
    Int.ofNat 359525512617, Int.negSucc 1689381593444, Int.ofNat 84433284336, Int.ofNat 818428185557, Int.negSucc 219261553016, Int.negSucc 290320282719, Int.ofNat 243492887644, Int.ofNat 64853068170,
    Int.negSucc 183116976766, Int.negSucc 39971076213, Int.ofNat 50499936518, Int.ofNat 31844295826, Int.ofNat 32742812681, Int.ofNat 12280976199, Int.negSucc 9604540183, Int.negSucc 9975371271,
    Int.negSucc 6657484240, Int.negSucc 3422424569, Int.negSucc 1192253917, Int.negSucc 413953293, Int.negSucc 92068767, Int.negSucc 24071516, Int.negSucc 3109874, Int.negSucc 564983,
    Int.ofNat 32086, Int.ofNat 50581, Int.ofNat 33685, Int.ofNat 16724, Int.ofNat 5156, Int.ofNat 1776, Int.ofNat 229, Int.ofNat 58,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21113623804964, Int.negSucc 41716797745812, Int.ofNat 38935681683315, Int.negSucc 34818855812556, Int.ofNat 28148073179494, Int.negSucc 19412919973598, Int.ofNat 8055462610718, Int.ofNat 5752056063464,
    Int.negSucc 20935416788363, Int.ofNat 37259993590499, Int.negSucc 51066997373868, Int.ofNat 61915569265264, Int.negSucc 63967181690987, Int.ofNat 57870445290572, Int.negSucc 39217375435989, Int.ofNat 12882198425569,
    Int.ofNat 18407823825900, Int.negSucc 44920336060213, Int.ofNat 57297415059565, Int.negSucc 50874546222416, Int.ofNat 23423867790514, Int.ofNat 11188738765151, Int.negSucc 39891230963694, Int.ofNat 45772833721649,
    Int.negSucc 25222341740655, Int.negSucc 6331431453671, Int.ofNat 31080892610335, Int.negSucc 29589494049716, Int.ofNat 6772224436212, Int.ofNat 14910124949203, Int.negSucc 21069314988124, Int.ofNat 7036826882238,
    Int.ofNat 9985216769354, Int.negSucc 10709467560963, Int.ofNat 1926196495567, Int.ofNat 4744357866758, Int.negSucc 5681000546991, Int.negSucc 22619867983, Int.ofNat 4553057101790, Int.negSucc 1403601665013,
    Int.negSucc 2509213210315, Int.ofNat 1257660691751, Int.ofNat 1053270111159, Int.negSucc 842102386152, Int.negSucc 301941126705, Int.ofNat 510257305405, Int.ofNat 37229071476, Int.negSucc 250117903044,
    Int.negSucc 20336259261, Int.ofNat 36209547386, Int.ofNat 13128553824, Int.ofNat 46742072362, Int.ofNat 24682598556, Int.negSucc 7251321890, Int.negSucc 10506249677, Int.negSucc 8519586396,
    Int.negSucc 4788694103, Int.negSucc 1782087842, Int.negSucc 650430597, Int.negSucc 152093373, Int.negSucc 41495330, Int.negSucc 5603650, Int.negSucc 1108849, Int.negSucc 3048,
    Int.ofNat 53481, Int.ofNat 45847, Int.ofNat 25236, Int.ofNat 8903, Int.ofNat 3270, Int.ofNat 471, Int.ofNat 126, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17671818670253, Int.negSucc 34752389119547, Int.ofNat 36831617032698, Int.negSucc 37462924855405, Int.ofNat 40421867299090, Int.negSucc 41089377745640, Int.ofNat 43210291091794, Int.negSucc 41619043185077,
    Int.ofNat 39969165808880, Int.negSucc 33114147441536, Int.ofNat 24613506220987, Int.negSucc 10956915335031, Int.negSucc 4259404798675, Int.ofNat 20569809571189, Int.negSucc 34754087675064, Int.ofNat 41628460113766,
    Int.negSucc 40938556288008, Int.ofNat 27112336284222, Int.negSucc 7128857747693, Int.negSucc 17425825011881, Int.ofNat 34563888886620, Int.negSucc 37108956547399, Int.ofNat 24389421319037, Int.ofNat 1859788053711,
    Int.negSucc 23143467853755, Int.ofNat 30635016812523, Int.negSucc 18769385210646, Int.negSucc 5553601568941, Int.ofNat 19950862822372, Int.negSucc 18631432988406, Int.ofNat 3397016747401, Int.ofNat 13109896895655,
    Int.negSucc 12243788588797, Int.ofNat 1313423002256, Int.ofNat 6007043380988, Int.negSucc 7593598082141, Int.ofNat 1047478901589, Int.ofNat 6420334237538, Int.negSucc 3414758419770, Int.negSucc 3353405684625,
    Int.ofNat 2865251380446, Int.ofNat 1179105745883, Int.negSucc 1727096496685, Int.negSucc 186425030755, Int.ofNat 863593340971, Int.negSucc 74485009575, Int.negSucc 323692062034, Int.ofNat 41206704536,
    Int.ofNat 16166265066, Int.negSucc 20854565953, Int.ofNat 60147486071, Int.ofNat 38922244550, Int.negSucc 3157342629, Int.negSucc 9776885622, Int.negSucc 10370100230, Int.negSucc 6425700776,
    Int.negSucc 2556505078, Int.negSucc 980310838, Int.negSucc 240846413, Int.negSucc 68526280, Int.negSucc 9630392, Int.negSucc 2014910, Int.negSucc 67780, Int.ofNat 46770,
    Int.ofNat 57523, Int.ofNat 35669, Int.ofNat 14584, Int.ofNat 5725, Int.ofNat 926, Int.ofNat 261, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5603629486238, Int.ofNat 11496815783638, Int.negSucc 9783549443619, Int.ofNat 8471377720638, Int.negSucc 5258268219459, Int.ofNat 1979254260420, Int.ofNat 2779002630583, Int.negSucc 8111667032744,
    Int.ofNat 13751007099200, Int.negSucc 20038519339271, Int.ofNat 24280833325618, Int.negSucc 28343523762356, Int.ofNat 27164111331935, Int.negSucc 24451331403695, Int.ofNat 14729412201699, Int.negSucc 3690008402593,
    Int.negSucc 10757967414219, Int.ofNat 22470530458351, Int.negSucc 28047955406418, Int.ofNat 26223753990837, Int.negSucc 12710444939239, Int.negSucc 3399843263533, Int.ofNat 20128817170704, Int.negSucc 26104079688657,
    Int.ofNat 17870058048876, Int.negSucc 2222458039324, Int.negSucc 16126865551711, Int.ofNat 20674300901672, Int.negSucc 10846937514124, Int.negSucc 3675623484540, Int.ofNat 15619387286627, Int.negSucc 11510394151254,
    Int.negSucc 1986203840946, Int.ofNat 8516905468797, Int.negSucc 7760034548787, Int.ofNat 362900533568, Int.ofNat 7955927440227, Int.negSucc 4748464125884, Int.negSucc 4250183330256, Int.ofNat 4515516286546,
    Int.ofNat 1259862653643, Int.negSucc 2775767476067, Int.ofNat 44531093853, Int.ofNat 1291654627977, Int.negSucc 278938961968, Int.negSucc 406681478144, Int.ofNat 149468800051, Int.negSucc 6572733852,
    Int.negSucc 69315331791, Int.ofNat 71943298106, Int.ofNat 53471774318, Int.ofNat 2454508795, Int.negSucc 7397067221, Int.negSucc 12002729226, Int.negSucc 8281616931, Int.negSucc 3524370355,
    Int.negSucc 1418753802, Int.negSucc 365843544, Int.negSucc 108492212, Int.negSucc 15848513, Int.negSucc 3457534, Int.negSucc 168322, Int.ofNat 27126, Int.ofNat 65639,
    Int.ofNat 47011, Int.ofNat 22637, Int.ofNat 9532, Int.ofNat 1745, Int.ofNat 515, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8099541548838, Int.ofNat 15302559453190, Int.negSucc 16498863515456, Int.ofNat 15748146395159, Int.negSucc 17048782875967, Int.ofNat 15955534101043, Int.negSucc 16742034392726, Int.ofNat 14496952156810,
    Int.negSucc 13733143086320, Int.ofNat 9463381531467, Int.negSucc 6128251681800, Int.negSucc 243066710575, Int.ofNat 5935949185232, Int.negSucc 12254804935770, Int.ofNat 17310772507844, Int.negSucc 18686331633341,
    Int.ofNat 17876717930265, Int.negSucc 10290283489675, Int.ofNat 1803834197982, Int.ofNat 9951731240774, Int.negSucc 17566776914592, Int.ofNat 18866330279861, Int.negSucc 13590600964990, Int.negSucc 162964596093,
    Int.ofNat 11346539807750, Int.negSucc 17840651136065, Int.ofNat 13698644330134, Int.ofNat 176891276460, Int.negSucc 10486884889850, Int.ofNat 14313737896331, Int.negSucc 6981062147694, Int.negSucc 6510438624109,
    Int.ofNat 10350443695451, Int.negSucc 5582751518941, Int.negSucc 2087222617981, Int.ofNat 8584013573734, Int.negSucc 4607415572592, Int.negSucc 5160366570347, Int.ofNat 5663748272970, Int.ofNat 1429836225653,
    Int.negSucc 3795627247997, Int.ofNat 307482803098, Int.ofNat 1759418031190, Int.negSucc 550064314304, Int.negSucc 501055987547, Int.ofNat 297640073808, Int.negSucc 28593924988, Int.negSucc 128717821182,
    Int.ofNat 81708045634, Int.ofNat 66646059658, Int.ofNat 9030792629, Int.negSucc 3153158798, Int.negSucc 13206296709, Int.negSucc 10270046168, Int.negSucc 4675481810, Int.negSucc 1973859163,
    Int.negSucc 533431989, Int.negSucc 164764375, Int.negSucc 25017709, Int.negSucc 5658806, Int.negSucc 308961, Int.negSucc 6611, Int.ofNat 66464, Int.ofNat 57385,
    Int.ofNat 33235, Int.ofNat 15083, Int.ofNat 3150, Int.ofNat 974, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 186580875523, Int.negSucc 119955154776, Int.negSucc 932083100553, Int.ofNat 1089608852143, Int.negSucc 2623515115407, Int.ofNat 3526526836661, Int.negSucc 5370065075162, Int.ofNat 6966341346087,
    Int.negSucc 8636123317035, Int.ofNat 10442817387326, Int.negSucc 10929427572156, Int.ofNat 11793024264855, Int.negSucc 9716185985661, Int.ofNat 8144730541802, Int.negSucc 2889141514720, Int.negSucc 1412040689164,
    Int.ofNat 7593551467031, Int.negSucc 11651506329733, Int.ofNat 13050429503134, Int.negSucc 11641715731638, Int.ofNat 4516663841089, Int.ofNat 2551958477439, Int.negSucc 10880318734615, Int.ofNat 13681924269852,
    Int.negSucc 9782255062307, Int.ofNat 2232715742464, Int.ofNat 8560996238694, Int.negSucc 12250733760169, Int.ofNat 8339125128013, Int.negSucc 84841533821, Int.negSucc 9520389855334, Int.ofNat 9477732741881,
    Int.negSucc 1573948728375, Int.negSucc 5032841061062, Int.ofNat 7773846179259, Int.negSucc 2834958626870, Int.negSucc 5866517212145, Int.ofNat 5834678551311, Int.ofNat 1794126310768, Int.negSucc 4539639991944,
    Int.ofNat 474632238374, Int.ofNat 2206955857363, Int.negSucc 828340977350, Int.negSucc 605623871397, Int.ofNat 466869526413, Int.negSucc 46632560462, Int.negSucc 193407466547, Int.ofNat 89607755038,
    Int.ofNat 77057233275, Int.ofNat 15785796979, Int.ofNat 2898909215, Int.negSucc 13811633909, Int.negSucc 12279748731, Int.negSucc 5977271957, Int.negSucc 2642945228, Int.negSucc 747155556,
    Int.negSucc 240147599, Int.negSucc 37900565, Int.negSucc 8875438, Int.negSucc 493171, Int.negSucc 52464, Int.ofNat 56645, Int.ofNat 64179, Int.ofNat 46028,
    Int.ofNat 22667, Int.ofNat 5453, Int.ofNat 1764, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3160005482157, Int.negSucc 5670697279281, Int.ofNat 6256733231845, Int.negSucc 5457733255567, Int.ofNat 5942903721987, Int.negSucc 4806239081960, Int.ofNat 5014335958890, Int.negSucc 3303368279509,
    Int.ofNat 2950740216913, Int.negSucc 536041349236, Int.negSucc 595397633016, Int.ofNat 3404717360982, Int.negSucc 5075922772676, Int.ofNat 7129777271097, Int.negSucc 8231319427185, Int.ofNat 7648971419591,
    Int.negSucc 6542390126623, Int.ofNat 2313778536400, Int.ofNat 1210691711867, Int.negSucc 6401686451088, Int.ofNat 8930057283138, Int.negSucc 8863566045247, Int.ofNat 6010082684405, Int.ofNat 945011925342,
    Int.negSucc 6122640748027, Int.ofNat 9706677623941, Int.negSucc 7767025296879, Int.ofNat 534073151784, Int.ofNat 5448348008830, Int.negSucc 8942956662422, Int.ofNat 5601049728152, Int.ofNat 2625480105485,
    Int.negSucc 6702925246141, Int.ofNat 5446025741651, Int.negSucc 99898691034, Int.negSucc 6009587798135, Int.ofNat 4862755878729, Int.ofNat 2324787937156, Int.negSucc 4784538276764, Int.ofNat 433767181625,
    Int.ofNat 2557416040048, Int.negSucc 1037053344051, Int.negSucc 714431460658, Int.ofNat 629450114658, Int.negSucc 57818587326, Int.negSucc 256679254393, Int.ofNat 96119039109, Int.ofNat 84016460895,
    Int.ofNat 21878050272, Int.ofNat 10384055755, Int.negSucc 13737775649, Int.negSucc 14190994057, Int.negSucc 7374919606, Int.negSucc 3409754889, Int.negSucc 1006055887, Int.negSucc 336112125,
    Int.negSucc 55103246, Int.negSucc 13364752, Int.negSucc 726055, Int.negSucc 105488, Int.ofNat 34666, Int.ofNat 64560, Int.ofNat 59892, Int.ofNat 32309,
    Int.ofNat 9061, Int.ofNat 3063, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1386022945814, Int.negSucc 2357897652876, Int.ofNat 2948534754422, Int.negSucc 2749899811762, Int.ofNat 3441231379497, Int.negSucc 3464711787302, Int.ofNat 4104892731017, Int.negSucc 4288764593078,
    Int.ofNat 4595329721830, Int.negSucc 4746401002707, Int.ofNat 4296518666796, Int.negSucc 4066674978166, Int.ofNat 2463646693215, Int.negSucc 1517945569334, Int.negSucc 1120818837265, Int.ofNat 2613777081052,
    Int.negSucc 5004086977870, Int.ofNat 5863711695689, Int.negSucc 5704002864643, Int.ofNat 4344612136812, Int.negSucc 645632258164, Int.negSucc 2408018495090, Int.ofNat 6071354577025, Int.negSucc 6759990574274,
    Int.ofNat 4638838511413, Int.negSucc 797616370223, Int.negSucc 4696096075973, Int.ofNat 6666369591662, Int.negSucc 5058364206144, Int.ofNat 596198348689, Int.ofNat 5115922232729, Int.negSucc 6049820738497,
    Int.ofNat 2227251298772, Int.ofNat 2422911187035, Int.negSucc 5298856910229, Int.ofNat 3010435239529, Int.ofNat 2834189253321, Int.negSucc 4419339628406, Int.ofNat 150554536247, Int.ofNat 2734810898080,
    Int.negSucc 1108630414738, Int.negSucc 816408215244, Int.ofNat 754905856980, Int.negSucc 59852170765, Int.negSucc 311879152385, Int.ofNat 101625797024, Int.ofNat 87721314682, Int.ofNat 26608671685,
    Int.ofNat 18622465015, Int.negSucc 13023444569, Int.negSucc 15894661213, Int.negSucc 8795290853, Int.negSucc 4243415086, Int.negSucc 1303293832, Int.negSucc 452000457, Int.negSucc 76873177,
    Int.negSucc 19327600, Int.negSucc 1016722, Int.negSucc 159435, Int.ofNat 2306, Int.ofNat 56327, Int.ofNat 72767, Int.ofNat 43609, Int.ofNat 14449,
    Int.ofNat 5106, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 860264793975, Int.ofNat 1398734759483, Int.negSucc 1613612429735, Int.ofNat 1140122159476, Int.negSucc 1259470872938, Int.ofNat 569907624936, Int.negSucc 573467604573, Int.negSucc 378079707745,
    Int.ofNat 518703497498, Int.negSucc 1680655354060, Int.ofNat 1940415927484, Int.negSucc 3045374870895, Int.ofNat 3248426410649, Int.negSucc 3735866588616, Int.ofNat 3509644060262, Int.negSucc 2712491706857,
    Int.ofNat 1712122670707, Int.ofNat 440946305388, Int.negSucc 1894362111384, Int.ofNat 3966148131721, Int.negSucc 4428110641910, Int.ofNat 3926764522089, Int.negSucc 2109994825605, Int.negSucc 1212057974989,
    Int.ofNat 3514625632954, Int.negSucc 5071747500941, Int.ofNat 3854084498378, Int.negSucc 333726782270, Int.negSucc 2904311010644, Int.ofNat 4960431362930, Int.negSucc 3464801873050, Int.negSucc 749758585601,
    Int.ofNat 3700960449248, Int.negSucc 3756860672353, Int.ofNat 877956505522, Int.ofNat 3060325945653, Int.negSucc 3502242021302, Int.negSucc 302983107687, Int.ofNat 2686964626067, Int.negSucc 1010743168695,
    Int.negSucc 896600397390, Int.ofNat 817402975229, Int.negSucc 51346646070, Int.negSucc 353226148702, Int.ofNat 106104651823, Int.ofNat 89134587104, Int.ofNat 29571454445, Int.ofNat 26713195053,
    Int.negSucc 11831934837, Int.negSucc 17308816175, Int.negSucc 10154157030, Int.negSucc 5099697489, Int.negSucc 1625503901, Int.negSucc 584396767, Int.negSucc 102895622, Int.negSucc 26834730,
    Int.negSucc 1378337, Int.negSucc 209507, Int.negSucc 34607, Int.ofNat 38926, Int.ofNat 81721, Int.ofNat 55604, Int.ofNat 22131, Int.ofNat 8170,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1113381420133, Int.ofNat 1946256602297, Int.negSucc 2256026282423, Int.ofNat 2015282694313, Int.negSucc 2313063399761, Int.ofNat 2098127501927, Int.negSucc 2299558271838, Int.ofNat 2071408110690,
    Int.negSucc 2042133198847, Int.ofNat 1738023103571, Int.negSucc 1320185368699, Int.ofNat 879274828554, Int.ofNat 5947076570, Int.negSucc 561764356160, Int.ofNat 1718141132353, Int.negSucc 2154316848824,
    Int.ofNat 2940890630120, Int.negSucc 2779284334006, Int.ofNat 2335139509151, Int.negSucc 1241169005439, Int.negSucc 537799645552, Int.ofNat 1912286692678, Int.negSucc 3333906820484, Int.ofNat 3239076399998,
    Int.negSucc 2064026458400, Int.negSucc 11398307752, Int.ofNat 2532498847910, Int.negSucc 3502166343009, Int.ofNat 2780650656991, Int.negSucc 436273990627, Int.negSucc 2452316907355, Int.ofNat 3399735730401,
    Int.negSucc 1797313851236, Int.negSucc 861608028882, Int.ofNat 2818443069788, Int.negSucc 2253179582777, Int.negSucc 773596182476, Int.ofNat 2405321287345, Int.negSucc 760791841040, Int.negSucc 939087573999,
    Int.ofNat 802500838329, Int.negSucc 32362774709, Int.negSucc 376291754525, Int.ofNat 109064537857, Int.ofNat 89579236822, Int.ofNat 30701376098, Int.ofNat 33673978599, Int.negSucc 10424179216,
    Int.negSucc 18387904156, Int.negSucc 11365292130, Int.negSucc 5924660236, Int.negSucc 1953214276, Int.negSucc 726859366, Int.negSucc 132147836, Int.negSucc 35753110, Int.negSucc 1823891,
    Int.negSucc 254989, Int.negSucc 66790, Int.ofNat 14225, Int.ofNat 83323, Int.ofNat 66746, Int.ofNat 32563, Int.ofNat 12554, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12430902698, Int.ofNat 112938820146, Int.negSucc 97242414685, Int.ofNat 279295062177, Int.negSucc 316739757232, Int.ofNat 611238582762, Int.negSucc 680421123460, Int.ofNat 1084050762988,
    Int.negSucc 1148656226665, Int.ofNat 1602948750305, Int.negSucc 1594375686929, Int.ofNat 1949049365400, Int.negSucc 1759236777001, Int.ofNat 1775109919996, Int.negSucc 1296798903231, Int.ofNat 767427077806,
    Int.negSucc 28860023093, Int.negSucc 934098222879, Int.ofNat 1574663969356, Int.negSucc 2284193087780, Int.ofNat 2165219277168, Int.negSucc 1703444278532, Int.ofNat 545223732432, Int.ofNat 944947829520,
    Int.negSucc 2039092458538, Int.ofNat 2591192148121, Int.negSucc 1858441070475, Int.ofNat 217576094237, Int.ofNat 1528091874806, Int.negSucc 2539414910275, Int.ofNat 1988131269134, Int.negSucc 44617496273,
    Int.negSucc 1759532685722, Int.ofNat 2120306720991, Int.negSucc 979052653825, Int.negSucc 1095077201192, Int.ofNat 1932853838986, Int.negSucc 421729088940, Int.negSucc 931162246070, Int.ofNat 711334387349,
    Int.negSucc 4856347295, Int.negSucc 378299329694, Int.ofNat 109760715032, Int.ofNat 90194457642, Int.ofNat 30210205267, Int.ofNat 38608919170, Int.negSucc 9104134701, Int.negSucc 19121965317,
    Int.negSucc 12349655342, Int.negSucc 6660221659, Int.negSucc 2262476103, Int.negSucc 870174798, Int.negSucc 162869511, Int.negSucc 45695589, Int.negSucc 2357578, Int.negSucc 300187,
    Int.negSucc 83729, Int.negSucc 13378, Int.ofNat 74356, Int.ofNat 75054, Int.ofNat 46041, Int.ofNat 18533, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 657964832577, Int.negSucc 1152495395468, Int.ofNat 1302475913552, Int.negSucc 1122691836027, Int.ofNat 1244743488998, Int.negSucc 1032857429742, Int.ofNat 1092102061922, Int.negSucc 826139009808,
    Int.ofNat 770567294071, Int.negSucc 435780469190, Int.ofNat 216581024567, Int.ofNat 168263527974, Int.negSucc 547718250035, Int.ofNat 892430114691, Int.negSucc 1306322850982, Int.ofNat 1427233708814,
    Int.negSucc 1598800433740, Int.ofNat 1285128412381, Int.negSucc 930633548504, Int.ofNat 177273698317, Int.ofNat 611101996859, Int.negSucc 1310847275299, Int.ofNat 1780312383041, Int.negSucc 1598138863524,
    Int.ofNat 954911924786, Int.ofNat 181909988525, Int.negSucc 1276536960791, Int.ofNat 1842148327325, Int.negSucc 1494824290991, Int.ofNat 363229634722, Int.ofNat 996332776403, Int.negSucc 1758375962566,
    Int.ofNat 1180103390890, Int.ofNat 36592916121, Int.negSucc 1163704426328, Int.ofNat 1355088602377, Int.negSucc 80196136814, Int.negSucc 867601102851, Int.ofNat 560862126928, Int.ofNat 27359469961,
    Int.negSucc 358447381239, Int.ofNat 107550614005, Int.ofNat 91463895279, Int.ofNat 28445983037, Int.ofNat 40867925994, Int.negSucc 8149545872, Int.negSucc 19526664544, Int.negSucc 13043063551,
    Int.negSucc 7250785913, Int.negSucc 2527582826, Int.negSucc 1003196086, Int.negSucc 192687441, Int.negSucc 56016656, Int.negSucc 2964457, Int.negSucc 352644, Int.negSucc 77119,
    Int.negSucc 37798, Int.ofNat 52758, Int.ofNat 78464, Int.ofNat 62577, Int.ofNat 26290, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 234437228035, Int.negSucc 433713594353, Int.ofNat 508316559439, Int.negSucc 521679571440, Int.ofNat 621497390848, Int.negSucc 686472805570, Int.ofNat 787991953863, Int.negSucc 894821957639,
    Int.ofNat 958624504806, Int.negSucc 1073203172351, Int.ofNat 1040678490448, Int.negSucc 1096087801308, Int.ofNat 901265190876, Int.negSucc 810993500411, Int.ofNat 423628106071, Int.negSucc 141327363718,
    Int.negSucc 355344019746, Int.ofNat 731813590645, Int.negSucc 1079421109586, Int.ofNat 1254281180538, Int.negSucc 1112382056457, Int.ofNat 785149427507, Int.negSucc 100616058908, Int.negSucc 551936934881,
    Int.ofNat 1160488313420, Int.negSucc 1315229810251, Int.ofNat 989781314489, Int.negSucc 222610655991, Int.negSucc 708753297090, Int.ofNat 1192933967634, Int.negSucc 1150210430954, Int.ofNat 302777795015,
    Int.ofNat 628688092967, Int.negSucc 980657570532, Int.ofNat 776217817286, Int.ofNat 184024491541, Int.negSucc 753335540584, Int.ofNat 379813471421, Int.ofNat 59338832823, Int.negSucc 318294198126,
    Int.ofNat 102191506426, Int.ofNat 93004941619, Int.ofNat 25743890813, Int.ofNat 40163244371, Int.negSucc 7746470649, Int.negSucc 19628133367, Int.negSucc 13401435992, Int.negSucc 7649832652,
    Int.negSucc 2724484705, Int.negSucc 1114194836, Int.negSucc 218895044, Int.negSucc 65867295, Int.negSucc 3603354, Int.negSucc 418937, Int.negSucc 44393, Int.negSucc 52963,
    Int.ofNat 18553, Int.ofNat 75343, Int.ofNat 81774, Int.ofNat 35851, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 351768750839, Int.ofNat 629982454991, Int.negSucc 685524005570, Int.ofNat 586224127259, Int.negSucc 622895984008, Int.ofNat 483887665480, Int.negSucc 492172505079, Int.ofNat 298891185931,
    Int.negSucc 264228266171, Int.ofNat 12935203561, Int.ofNat 73646741798, Int.negSucc 357315722432, Int.ofNat 479571537925, Int.negSucc 720797521956, Int.ofNat 816192770795, Int.negSucc 891295439407,
    Int.ofNat 856055822548, Int.negSucc 649981640407, Int.ofNat 412104665456, Int.ofNat 48190213923, Int.negSucc 389759794762, Int.ofNat 810905804045, Int.negSucc 931098323960, Int.ofNat 877814658362,
    Int.negSucc 518392665042, Int.negSucc 63861014328, Int.ofNat 554114872102, Int.negSucc 959107416196, Int.ofNat 796361913221, Int.negSucc 375576976283, Int.negSucc 271199677637, Int.ofNat 788792246898,
    Int.negSucc 641066295034, Int.ofNat 289152091836, Int.ofNat 324280672102, Int.negSucc 603115890726, Int.ofNat 201288680243, Int.ofNat 86221918346, Int.negSucc 261998114286, Int.ofNat 93934571707,
    Int.ofNat 93704255592, Int.ofNat 22334015182, Int.ofNat 36618405092, Int.negSucc 7945671286, Int.negSucc 19448378069, Int.negSucc 13403511088, Int.negSucc 7825437759, Int.negSucc 2834291101,
    Int.negSucc 1192518827, Int.negSucc 238844609, Int.negSucc 74305776, Int.negSucc 4208017, Int.negSucc 499875, Int.ofNat 9167, Int.negSucc 54897, Int.negSucc 25544,
    Int.ofNat 65042, Int.ofNat 102764, Int.ofNat 47005, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 222986679157, Int.ofNat 365895420494, Int.negSucc 467255719031, Int.ofNat 410562330405, Int.negSucc 526042137483, Int.ofNat 490734955682, Int.negSucc 604766350780, Int.ofNat 583178056641,
    Int.negSucc 667668012289, Int.ofNat 643692348545, Int.negSucc 657258946360, Int.ofNat 606244197893, Int.negSucc 504315875264, Int.ofNat 402631537274, Int.negSucc 166608380403, Int.ofNat 17121110931,
    Int.ofNat 299796633026, Int.negSucc 434552611643, Int.ofNat 677987960280, Int.negSucc 676525403097, Int.ofNat 648771515279, Int.negSucc 428280174703, Int.ofNat 79563566631, Int.ofNat 228012080258,
    Int.negSucc 609692227281, Int.ofNat 646411044317, Int.negSucc 610152753034, Int.ofNat 232352051348, Int.ofNat 203985288533, Int.negSucc 468242478617, Int.ofNat 635938086228, Int.negSucc 280267703647,
    Int.negSucc 48712326482, Int.ofNat 338377657557, Int.negSucc 437960941415, Int.ofNat 54201231399, Int.ofNat 104446090722, Int.negSucc 196085412290, Int.ofNat 83403212139, Int.ofNat 92144264816,
    Int.ofNat 18338269399, Int.ofNat 30740319455, Int.negSucc 8652998593, Int.negSucc 18996606257, Int.negSucc 13051509569, Int.negSucc 7763952163, Int.negSucc 2846172106, Int.negSucc 1230242411,
    Int.negSucc 250375770, Int.negSucc 80444105, Int.negSucc 4698722, Int.negSucc 587665, Int.ofNat 70930, Int.negSucc 43350, Int.negSucc 74152, Int.ofNat 48312,
    Int.ofNat 124213, Int.ofNat 59267, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 195045038738, Int.negSucc 380572549370, Int.ofNat 377491736802, Int.negSucc 347180146395, Int.ofNat 335429852623, Int.negSucc 272561233046, Int.ofNat 252657010614, Int.negSucc 145078685720,
    Int.ofNat 116647601521, Int.ofNat 40929740805, Int.negSucc 74296111493, Int.ofNat 268341663661, Int.negSucc 292354786624, Int.ofNat 477724765935, Int.negSucc 463349796286, Int.ofNat 562341284180,
    Int.negSucc 475410938261, Int.ofNat 409054070057, Int.negSucc 245135545792, Int.ofNat 6034162304, Int.ofNat 160985259418, Int.negSucc 436722467509, Int.ofNat 457491445158, Int.negSucc 533113637495,
    Int.ofNat 322943917482, Int.negSucc 95872511480, Int.negSucc 159832589088, Int.ofNat 437031463340, Int.negSucc 379579088197, Int.ofNat 343994735507, Int.negSucc 10034720097, Int.negSucc 225169273568,
    Int.ofNat 261683198165, Int.negSucc 279680711877, Int.negSucc 43673735988, Int.ofNat 112447309671, Int.negSucc 128536214639, Int.ofNat 71365020278, Int.ofNat 87150503827, Int.ofNat 13841990635,
    Int.ofNat 23322132096, Int.negSucc 9656097680, Int.negSucc 18269427532, Int.negSucc 12370326914, Int.negSucc 7471416299, Int.negSucc 2759058690, Int.negSucc 1223463220, Int.negSucc 252188233,
    Int.negSucc 83598369, Int.negSucc 5001757, Int.negSucc 666983, Int.ofNat 124290, Int.negSucc 22228, Int.negSucc 120004, Int.ofNat 27412, Int.ofNat 144430,
    Int.ofNat 71877, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 150953233735, Int.negSucc 219856861212, Int.ofNat 315181339441, Int.negSucc 244435920471, Int.ofNat 351698905089, Int.negSucc 288252759794, Int.ofNat 400242044042, Int.negSucc 338271710990,
    Int.ofNat 438714910939, Int.negSucc 370682733698, Int.ofNat 432740835922, Int.negSucc 351185352839, Int.ofNat 342076251202, Int.negSucc 245445420602, Int.ofNat 142414885406, Int.negSucc 45606635255,
    Int.negSucc 136740651814, Int.ofNat 193487871104, Int.negSucc 380256488849, Int.ofNat 342260279327, Int.negSucc 415763256637, Int.ofNat 264359404632, Int.negSucc 151468184354, Int.negSucc 26215944584,
    Int.ofNat 243603170253, Int.negSucc 268666778792, Int.ofNat 375547826989, Int.negSucc 175536033527, Int.ofNat 66135288445, Int.ofNat 121754869275, Int.negSucc 266633431182, Int.ofNat 147250559084,
    Int.negSucc 145629752860, Int.negSucc 88787298136, Int.ofNat 110645156458, Int.negSucc 67291625444, Int.ofNat 58542713661, Int.ofNat 78249236861, Int.ofNat 8989770194, Int.ofNat 15298959198,
    Int.negSucc 10679302458, Int.negSucc 17259439618, Int.negSucc 11405542522, Int.negSucc 6972623989, Int.negSucc 2581784263, Int.negSucc 1172955137, Int.negSucc 244074885, Int.negSucc 83408914,
    Int.negSucc 5069989, Int.negSucc 719975, Int.ofNat 153937, Int.ofNat 1535, Int.negSucc 155407, Int.ofNat 5794, Int.ofNat 161570, Int.ofNat 83857,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 120538960087, Int.ofNat 276801319127, Int.negSucc 234700333221, Int.ofNat 257474679792, Int.negSucc 213249449642, Int.ofNat 213793157082, Int.negSucc 170562690112, Int.ofNat 137971241546,
    Int.negSucc 99504707794, Int.ofNat 24965016102, Int.ofNat 2027047939, Int.negSucc 118045782620, Int.ofNat 121919955141, Int.negSucc 260339333411, Int.ofNat 225406625394, Int.negSucc 343241005225,
    Int.ofNat 258015487466, Int.negSucc 298565730672, Int.ofNat 174035833713, Int.negSucc 101575759306, Int.negSucc 9710235463, Int.ofNat 163521017151, Int.negSucc 177801915230, Int.ofNat 305020210374,
    Int.negSucc 179193512873, Int.ofNat 175474792748, Int.negSucc 3109166041, Int.negSucc 110588317905, Int.ofNat 132978730892, Int.negSucc 220825049652, Int.ofNat 43339332774, Int.negSucc 45560888735,
    Int.negSucc 90272202379, Int.ofNat 100877260807, Int.negSucc 18609226585, Int.ofNat 45549919760, Int.ofNat 65872037804, Int.ofNat 4047360170, Int.ofNat 7587727973, Int.negSucc 11450834617,
    Int.negSucc 15968548340, Int.negSucc 10220126552, Int.negSucc 6308026281, Int.negSucc 2331647765, Int.negSucc 1084026852, Int.negSucc 226960970, Int.negSucc 79903428, Int.negSucc 4896353,
    Int.negSucc 733081, Int.ofNat 151081, Int.ofNat 20353, Int.negSucc 174003, Int.negSucc 12600, Int.ofNat 173908, Int.ofNat 94125, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72906605550, Int.ofNat 85220059471, Int.negSucc 155353315783, Int.ofNat 99855324549, Int.negSucc 182363279074, Int.ofNat 126811931228, Int.negSucc 221176146853, Int.ofNat 160200463064,
    Int.negSucc 260013603201, Int.ofNat 188766873410, Int.negSucc 279349968874, Int.ofNat 195441929871, Int.negSucc 253986352474, Int.ofNat 161393649877, Int.negSucc 163178933830, Int.ofNat 77548066089,
    Int.negSucc 10481120830, Int.negSucc 38405417521, Int.ofNat 155436805779, Int.negSucc 133044240213, Int.ofNat 243966918942, Int.negSucc 140003708529, Int.ofNat 177863452941, Int.negSucc 42938768915,
    Int.negSucc 14445080262, Int.ofNat 72531725447, Int.negSucc 170365706466, Int.ofNat 79071928960, Int.negSucc 137569315805, Int.negSucc 21856650605, Int.ofNat 18734693196, Int.negSucc 64809817148,
    Int.ofNat 85654662688, Int.ofNat 14170105322, Int.ofNat 32936467519, Int.ofNat 51252256742, Int.negSucc 606348461, Int.ofNat 944164867, Int.negSucc 11763802951, Int.negSucc 14420666300,
    Int.negSucc 8889547819, Int.negSucc 5528896067, Int.negSucc 2031715956, Int.negSucc 965620175, Int.negSucc 202738904, Int.negSucc 73489640, Int.negSucc 4514803, Int.negSucc 702439,
    Int.ofNat 116559, Int.ofNat 28688, Int.negSucc 172336, Int.negSucc 24271, Int.ofNat 180117, Int.ofNat 101655, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 72327376015, Int.negSucc 211859284401, Int.ofNat 142848550298, Int.negSucc 204624830466, Int.ofNat 136149968169, Int.negSucc 186595115455, Int.ofNat 121010466473, Int.negSucc 151601874862,
    Int.ofNat 92742342751, Int.negSucc 93421811459, Int.ofNat 48075232591, Int.negSucc 10703928449, Int.negSucc 10591986885, Int.ofNat 86116412408, Int.negSucc 70581860784, Int.ofNat 169478994602,
    Int.negSucc 108274836938, Int.ofNat 198782213824, Int.negSucc 98808026636, Int.ofNat 142150259962, Int.negSucc 38047926344, Int.ofNat 11985437900, Int.ofNat 37449962375, Int.negSucc 116006183166,
    Int.ofNat 64552247776, Int.negSucc 144913294206, Int.ofNat 16765835130, Int.negSucc 55058529869, Int.negSucc 43669736034, Int.ofNat 51596055066, Int.negSucc 30216150782, Int.ofNat 67559913014,
    Int.ofNat 31019172576, Int.ofNat 21257422958, Int.ofNat 36076878896, Int.negSucc 4555233166, Int.negSucc 4135738892, Int.negSucc 11515643922, Int.negSucc 12668771650, Int.negSucc 7495216106,
    Int.negSucc 4691384296, Int.negSucc 1707430158, Int.negSucc 828857445, Int.negSucc 173935795, Int.negSucc 64880375, Int.negSucc 3988666, Int.negSucc 635233, Int.ofNat 60532,
    Int.ofNat 25014, Int.negSucc 150731, Int.negSucc 27035, Int.ofNat 179506, Int.ofNat 105642, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9049829175, Int.ofNat 1146736954, Int.ofNat 24692456866, Int.negSucc 6552837639, Int.ofNat 44088610526, Int.negSucc 21407192002, Int.ofNat 74595420414, Int.negSucc 41666902621,
    Int.ofNat 111722330969, Int.negSucc 63310201489, Int.ofNat 146381908730, Int.negSucc 79280089051, Int.ofNat 164280928363, Int.negSucc 80376894746, Int.ofNat 148947957125, Int.negSucc 59361072811,
    Int.ofNat 90521480960, Int.negSucc 18245286932, Int.negSucc 1354594382, Int.ofNat 25692423340, Int.negSucc 90030839430, Int.ofNat 44684956535, Int.negSucc 125129739933, Int.ofNat 22478688370,
    Int.negSucc 81463847867, Int.negSucc 20228634817, Int.ofNat 5502087955, Int.negSucc 34356590138, Int.ofNat 60731437671, Int.negSucc 200497791, Int.ofNat 48904381555, Int.ofNat 34697465380,
    Int.ofNat 11080917438, Int.ofNat 22036872764, Int.negSucc 7454438070, Int.negSucc 7454291525, Int.negSucc 10718192982, Int.negSucc 10793465115, Int.negSucc 6116747645, Int.negSucc 3850277468,
    Int.negSucc 1383182691, Int.negSucc 685360357, Int.negSucc 143289652, Int.negSucc 54968487, Int.negSucc 3391642, Int.negSucc 546443, Int.negSucc 1093, Int.ofNat 12192,
    Int.negSucc 113214, Int.negSucc 20588, Int.ofNat 172144, Int.ofNat 105642, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30148445859, Int.ofNat 136108869564, Int.negSucc 60607161064, Int.ofNat 137038201410, Int.negSucc 60956838935, Int.ofNat 136674637278, Int.negSucc 59655951333, Int.ofNat 130719613692,
    Int.negSucc 54187954573, Int.ofNat 113499105769, Int.negSucc 42032834501, Int.ofNat 79883442006, Int.negSucc 22308444707, Int.ofNat 28851263516, Int.ofNat 2030253717, Int.negSucc 32103299610,
    Int.ofNat 22892349880, Int.negSucc 84819136953, Int.ofNat 29339301738, Int.negSucc 105520725573, Int.ofNat 15309375397, Int.negSucc 79605527281, Int.negSucc 10770988176, Int.negSucc 18807347970,
    Int.negSucc 25948072747, Int.ofNat 38209205637, Int.negSucc 12191059530, Int.ofNat 54672609791, Int.ofNat 18165682578, Int.ofNat 31576861480, Int.ofNat 29569053078, Int.ofNat 2908579808,
    Int.ofNat 10433574259, Int.negSucc 9123471003, Int.negSucc 9090107691, Int.negSucc 9479721254, Int.negSucc 8893236658, Int.negSucc 4824138873, Int.negSucc 3053354547, Int.negSucc 1079470000,
    Int.negSucc 545684241, Int.negSucc 113329441, Int.negSucc 44679618, Int.negSucc 2789270, Int.negSucc 452775, Int.negSucc 52045, Int.negSucc 3823, Int.negSucc 66479,
    Int.negSucc 6559, Int.ofNat 158848, Int.ofNat 101655, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29893477780, Int.negSucc 9191660883, Int.ofNat 55341378415, Int.negSucc 3339129506, Int.ofNat 41791091221, Int.ofNat 8095101289, Int.ofNat 18847281072, Int.ofNat 24107640844,
    Int.negSucc 12820027429, Int.ofNat 42182553296, Int.negSucc 50043160148, Int.ofNat 57612457215, Int.negSucc 85735842895, Int.ofNat 63748835420, Int.negSucc 108901498919, Int.ofNat 54232547637,
    Int.negSucc 107764047271, Int.ofNat 27547117011, Int.negSucc 76624348960, Int.negSucc 8126289082, Int.negSucc 23525932092, Int.negSucc 34975317265, Int.ofNat 28593713517, Int.negSucc 35713169515,
    Int.ofNat 53962342497, Int.negSucc 10344280249, Int.ofNat 44293106461, Int.ofNat 17851958644, Int.ofNat 16990127179, Int.ofNat 23012042489, Int.negSucc 3263798035, Int.ofNat 6717121211,
    Int.negSucc 9044783417, Int.negSucc 6534416335, Int.negSucc 7441666636, Int.negSucc 6127672861, Int.negSucc 3524489424, Int.negSucc 2153705933, Int.negSucc 791298846, Int.negSucc 400952713,
    Int.negSucc 85075864, Int.negSucc 34642369, Int.negSucc 2204480, Int.negSucc 349563, Int.negSucc 54345, Int.negSucc 48629, Int.ofNat 1282, Int.negSucc 59921,
    Int.ofNat 141034, Int.ofNat 94125, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r1_e0_M : List (List Int) := c2_LL_3_r1_e0_p0 ++ c2_LL_3_r1_e0_p1 ++ c2_LL_3_r1_e0_p2 ++ c2_LL_3_r1_e0_p3 ++ c2_LL_3_r1_e0_p4 ++ c2_LL_3_r1_e0_p5 ++ c2_LL_3_r1_e0_p6
private def c2_LL_3_r1_e0 : List (List Int) × Nat := (c2_LL_3_r1_e0_M, 5271334452579034)
private def c2_LL_3_r1 : List (List (List Int) × Nat) := [c2_LL_3_r1_e0]

private def c2_LL_3_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 2427885538652501582, Int.ofNat 2357108687603936370, Int.ofNat 3169279541250425755, Int.negSucc 7583948408271444257, Int.ofNat 8098161579365282034, Int.negSucc 5172279307433248249, Int.ofNat 1402174926135610338, Int.ofNat 964812392498396039,
    Int.negSucc 1437636189912941252, Int.ofNat 855552874753932418, Int.negSucc 197516428040689530, Int.negSucc 114132217114217709, Int.ofNat 142809223680583957, Int.negSucc 78659034700491000, Int.ofNat 27969801468831746, Int.negSucc 6864220722585259,
    Int.ofNat 1179871640934730, Int.negSucc 129158859012606, Int.ofNat 803957744433, Int.negSucc 642951512214, Int.ofNat 1451386144785, Int.ofNat 1174887506776, Int.negSucc 1224627408944, Int.negSucc 129607188008,
    Int.negSucc 31259210851, Int.ofNat 398344923252, Int.ofNat 1208344191899, Int.negSucc 1635967857048, Int.negSucc 469876623795, Int.ofNat 1941467151970, Int.negSucc 635484436636, Int.negSucc 1168301606320,
    Int.ofNat 616294626237, Int.ofNat 290523565708, Int.ofNat 29702752481, Int.ofNat 138352544339, Int.negSucc 417196194980, Int.negSucc 183272139613, Int.ofNat 401991128986, Int.ofNat 93842553648,
    Int.negSucc 242908773848, Int.negSucc 25392063468, Int.ofNat 117075663432, Int.ofNat 7499726326, Int.negSucc 50730506738, Int.negSucc 14738421764, Int.ofNat 18691136489, Int.ofNat 23264773240,
    Int.negSucc 984117513, Int.negSucc 24698691140, Int.negSucc 10971534498, Int.ofNat 18827104266, Int.ofNat 19120006141, Int.negSucc 6736016855, Int.negSucc 20754025698, Int.negSucc 8308813464,
    Int.ofNat 11021058325, Int.ofNat 15745242058, Int.ofNat 6171013991, Int.negSucc 4398309859, Int.negSucc 8147058518, Int.negSucc 5974356492, Int.negSucc 2026122430, Int.ofNat 658193827,
    Int.ofNat 1554680399, Int.ofNat 1378992759, Int.ofNat 878008478, Int.ofNat 456295136, Int.ofNat 202117710, Int.ofNat 78466778, Int.ofNat 27022692, Int.ofNat 8357430,
    Int.ofNat 2326689, Int.ofNat 588114, Int.ofNat 134205, Int.ofNat 27817, Int.ofNat 5134, Int.ofNat 833, Int.ofNat 109, Int.ofNat 8
],
  [
    Int.negSucc 2708527011880929598, Int.ofNat 8444779862915154529, Int.negSucc 14646641666230934969, Int.ofNat 18155479425914872135, Int.negSucc 15532289431092459920, Int.ofNat 8397519290480084481, Int.negSucc 1255525787081375170, Int.negSucc 2564605511281399335,
    Int.ofNat 2869400510050965139, Int.negSucc 1507499565103478059, Int.ofNat 247973961556551318, Int.ofNat 276419676047404475, Int.negSucc 281907221903358433, Int.ofNat 144146216295688795, Int.negSucc 48160098029780131, Int.ofNat 10986664961354791,
    Int.negSucc 1704661281826232, Int.ofNat 148487718747788, Int.ofNat 9480840473355, Int.ofNat 2148959192682, Int.negSucc 4510524272416, Int.negSucc 1334461975767, Int.ofNat 1223677549154, Int.ofNat 348022502645,
    Int.ofNat 1100672730974, Int.negSucc 1962594853804, Int.negSucc 773760248005, Int.ofNat 2865717733419, Int.ofNat 524965813109, Int.negSucc 2591335775783, Int.negSucc 693583871062, Int.ofNat 2185601305583,
    Int.ofNat 57919769775, Int.negSucc 1833283431459, Int.ofNat 884493151543, Int.ofNat 1348760223322, Int.negSucc 1190944007670, Int.negSucc 784476563420, Int.ofNat 892146595181, Int.ofNat 332783306810,
    Int.negSucc 479078150017, Int.negSucc 92621883057, Int.ofNat 211542728277, Int.ofNat 21718295656, Int.negSucc 84940455290, Int.negSucc 26467313069, Int.ofNat 27981216717, Int.ofNat 42384253120,
    Int.ofNat 3416646423, Int.negSucc 46729126437, Int.negSucc 25336552840, Int.ofNat 36761524568, Int.ofNat 40515603448, Int.negSucc 13879618356, Int.negSucc 42942461525, Int.negSucc 15657043659,
    Int.ofNat 22626225270, Int.ofNat 30904862757, Int.ofNat 12356284506, Int.negSucc 8827694663, Int.negSucc 16439845507, Int.negSucc 11831509847, Int.negSucc 4008232951, Int.ofNat 1333557640,
    Int.ofNat 3125641124, Int.ofNat 2747082209, Int.ofNat 1751266941, Int.ofNat 906801962, Int.ofNat 401714729, Int.ofNat 155573362, Int.ofNat 53587495, Int.ofNat 16524444,
    Int.ofNat 4606313, Int.ofNat 1159085, Int.ofNat 265291, Int.ofNat 54620, Int.ofNat 10125, Int.ofNat 1629, Int.ofNat 214, Int.ofNat 16
],
  [
    Int.ofNat 15453389254337240133, Int.negSucc 29795059146841136643, Int.ofNat 25990315741375949746, Int.negSucc 19044250018527142668, Int.ofNat 10111508540594072237, Int.negSucc 1955458495970193920, Int.negSucc 2895388981626488691, Int.ofNat 3919549760191332623,
    Int.negSucc 2583681013845286280, Int.ofNat 852984347204161381, Int.ofNat 155688010522427470, Int.negSucc 386483858806832371, Int.ofNat 257660673666927516, Int.negSucc 103689370003238845, Int.ofNat 26660407893057815, Int.negSucc 3962392568390397,
    Int.ofNat 163088393597004, Int.ofNat 82059906150068, Int.negSucc 28931491961742, Int.negSucc 2826828618757, Int.ofNat 2372646270826, Int.ofNat 3150747906439, Int.negSucc 2177711256687, Int.negSucc 373681594823,
    Int.negSucc 299065877346, Int.ofNat 547566935966, Int.ofNat 2944582642840, Int.negSucc 3051421130628, Int.negSucc 1585073856034, Int.ofNat 3810317623159, Int.negSucc 745188483962, Int.negSucc 2368879046320,
    Int.ofNat 890232383158, Int.ofNat 666693510540, Int.ofNat 255535780030, Int.ofNat 183645762293, Int.negSucc 935037506782, Int.negSucc 298225183070, Int.ofNat 848200425182, Int.ofNat 150437679483,
    Int.negSucc 501126076333, Int.negSucc 34655520058, Int.ofNat 238029821575, Int.ofNat 9014475286, Int.negSucc 102640443505, Int.negSucc 27543508916, Int.ofNat 38723506508, Int.ofNat 46321490469,
    Int.negSucc 3682814827, Int.negSucc 50163332577, Int.negSucc 20344474772, Int.ofNat 39056585618, Int.ofNat 37275472983, Int.negSucc 15116714206, Int.negSucc 41515630238, Int.negSucc 15388768646,
    Int.ofNat 22845968469, Int.ofNat 31300312312, Int.ofNat 11666545033, Int.negSucc 9287401328, Int.negSucc 16341709321, Int.negSucc 11741805559, Int.negSucc 3841518499, Int.ofNat 1429183567,
    Int.ofNat 3131008475, Int.ofNat 2736517757, Int.ofNat 1728211422, Int.ofNat 892480975, Int.ofNat 393253060, Int.ofNat 151918130, Int.ofNat 52075683, Int.ofNat 16030772,
    Int.ofNat 4442377, Int.ofNat 1117365, Int.ofNat 253702, Int.ofNat 52271, Int.ofNat 9585, Int.ofNat 1540, Int.ofNat 199, Int.ofNat 13
],
  [
    Int.negSucc 16052561889497876537, Int.ofNat 28204668083068572349, Int.negSucc 18172184632635042242, Int.ofNat 6153025427117248781, Int.ofNat 3369118828961743472, Int.negSucc 7795719341748554655, Int.ofNat 7381717174897097469, Int.negSucc 4420941357426853130,
    Int.ofNat 1427847114200179700, Int.ofNat 263744845322796644, Int.negSucc 674587366850553340, Int.ofNat 462449826937937804, Int.negSucc 183250826008219653, Int.ofNat 37209763257821862, Int.ofNat 2489163608007356, Int.negSucc 4078847815317492,
    Int.ofNat 1250328445422562, Int.negSucc 225775767584917, Int.ofNat 25872458795828, Int.ofNat 8632643455311, Int.negSucc 3083761774892, Int.negSucc 2785485944012, Int.ofNat 471529965055, Int.ofNat 707530423104,
    Int.ofNat 1452376252965, Int.negSucc 1324234120843, Int.negSucc 1716922360883, Int.ofNat 2141907983411, Int.ofNat 1905472716602, Int.negSucc 2431834401339, Int.negSucc 1837283927321, Int.ofNat 2376143674791,
    Int.ofNat 684861566298, Int.negSucc 1976629501775, Int.ofNat 645741016336, Int.ofNat 1339770410839, Int.negSucc 1130454802961, Int.negSucc 708208800227, Int.ofNat 883349180279, Int.ofNat 266236388352,
    Int.negSucc 477651611345, Int.negSucc 54665912040, Int.ofNat 210783518948, Int.ofNat 3935580111, Int.negSucc 86253615092, Int.negSucc 18976384347, Int.ofNat 31457265756, Int.ofNat 39885522664,
    Int.negSucc 899075217, Int.negSucc 46983277769, Int.negSucc 21581951972, Int.ofNat 38748556175, Int.ofNat 38354760065, Int.negSucc 16694811627, Int.negSucc 42949996820, Int.negSucc 13375269285,
    Int.ofNat 24323574218, Int.ofNat 30506643855, Int.ofNat 10932402956, Int.negSucc 9761061579, Int.negSucc 16514973433, Int.negSucc 11423653789, Int.negSucc 3581653385, Int.ofNat 1552786821,
    Int.ofNat 3165274738, Int.ofNat 2703805492, Int.ofNat 1695252621, Int.ofNat 867137004, Int.ofNat 380025199, Int.ofNat 145754990, Int.ofNat 49733453, Int.ofNat 15195860,
    Int.ofNat 4195922, Int.ofNat 1045812, Int.ofNat 236819, Int.ofNat 48218, Int.ofNat 8807, Int.ofNat 1391, Int.ofNat 175, Int.ofNat 11
],
  [
    Int.ofNat 1089874495938056609, Int.ofNat 1260346451149758343, Int.negSucc 9212022039965593129, Int.ofNat 16387006195472235802, Int.negSucc 18466446607686697403, Int.ofNat 14846479308562616227, Int.negSucc 8303611911363572557, Int.ofNat 2418203852764433752,
    Int.ofNat 816894806756927641, Int.negSucc 1548301052092693146, Int.ofNat 1033784510974489217, Int.negSucc 384575934559744355, Int.ofNat 40823797278716217, Int.ofNat 42628597857015652, Int.negSucc 28662244234566028, Int.ofNat 9006276198295220,
    Int.negSucc 1575855042059867, Int.ofNat 156920814125970, Int.ofNat 2051718015344, Int.negSucc 13758973094562, Int.negSucc 1038863280302, Int.ofNat 5062286609554, Int.negSucc 950671128623, Int.negSucc 480927318283,
    Int.negSucc 951011467879, Int.negSucc 468135634402, Int.ofNat 4282574769196, Int.negSucc 1958725313543, Int.negSucc 3373910430428, Int.ofNat 3163535517556, Int.ofNat 833602093463, Int.negSucc 2181227775476,
    Int.negSucc 185944418033, Int.ofNat 786064465614, Int.ofNat 870245324126, Int.negSucc 44374612765, Int.negSucc 1236465261202, Int.negSucc 108588787751, Int.ofNat 971377935265, Int.ofNat 42796657735,
    Int.negSucc 539270175033, Int.ofNat 12581104512, Int.ofNat 245409887188, Int.negSucc 8756734778, Int.negSucc 104241052839, Int.negSucc 21429827118, Int.ofNat 41971645022, Int.ofNat 45164227621,
    Int.negSucc 8616260368, Int.negSucc 51937613223, Int.negSucc 15456130561, Int.ofNat 42900275499, Int.ofNat 34129647691, Int.negSucc 19924353591, Int.negSucc 41267240962, Int.negSucc 11607708786,
    Int.ofNat 25116775476, Int.ofNat 30562669662, Int.ofNat 9613555284, Int.negSucc 10689589664, Int.negSucc 16418327612, Int.negSucc 11096653896, Int.negSucc 3218473039, Int.ofNat 1749005806,
    Int.ofNat 3183740625, Int.ofNat 2667750082, Int.ofNat 1644972549, Int.ofNat 833700141, Int.ofNat 361617724, Int.ofNat 137644555, Int.ofNat 46527956, Int.ofNat 14122971,
    Int.ofNat 3859524, Int.ofNat 956322, Int.ofNat 213858, Int.ofNat 43258, Int.ofNat 7771, Int.ofNat 1208, Int.ofNat 146, Int.ofNat 7
],
  [
    Int.ofNat 15549746136021914295, Int.negSucc 31943714381409432716, Int.ofNat 32795159853561370714, Int.negSucc 30341402758686113004, Int.ofNat 23047042984172586928, Int.negSucc 12829783111584098357, Int.ofNat 3557969886242929781, Int.ofNat 1893946474172712234,
    Int.negSucc 3280622721250326089, Int.ofNat 2318316862284800261, Int.negSucc 931080312213112459, Int.ofNat 98530040255013640, Int.ofNat 140714594940288992, Int.negSucc 107258222166583189, Int.ofNat 39905470704211137, Int.negSucc 8183898206179029,
    Int.ofNat 705482329493114, Int.ofNat 19399902505215, Int.negSucc 26476424182491, Int.ofNat 15703453845868, Int.ofNat 3891249762332, Int.negSucc 4337427302447, Int.negSucc 1697784567778, Int.ofNat 899993141327,
    Int.ofNat 1937673065645, Int.ofNat 484641807832, Int.negSucc 3074940032900, Int.negSucc 100329901940, Int.ofNat 4282302840496, Int.negSucc 1317740249818, Int.negSucc 3986336515178, Int.ofNat 2186768482326,
    Int.ofNat 1952629456625, Int.negSucc 1938342650459, Int.ofNat 103990426162, Int.ofNat 1165335226891, Int.negSucc 951722306793, Int.negSucc 490633737469, Int.ofNat 831377396633, Int.ofNat 110409663056,
    Int.negSucc 459329571818, Int.ofNat 27372355381, Int.ofNat 203653781617, Int.negSucc 32765976526, Int.negSucc 87134582818, Int.negSucc 3612616123, Int.ofNat 38006824801, Int.ofNat 34284227875,
    Int.negSucc 9699938115, Int.negSucc 46751142111, Int.negSucc 13557233954, Int.ofNat 42116676399, Int.ofNat 33327318413, Int.negSucc 22068190300, Int.negSucc 42305380378, Int.negSucc 8675106885,
    Int.ofNat 27385190755, Int.ofNat 29414489250, Int.ofNat 8040621885, Int.negSucc 11495384552, Int.negSucc 16527696901, Int.negSucc 10562806880, Int.negSucc 2750163688, Int.ofNat 1955264973,
    Int.ofNat 3220288819, Int.ofNat 2608974943, Int.ofNat 1583891696, Int.ofNat 790884570, Int.ofNat 339262859, Int.ofNat 127622299, Int.ofNat 42727950, Int.ofNat 12816094,
    Int.ofNat 3471368, Int.ofNat 848683, Int.ofNat 188008, Int.ofNat 37411, Int.ofNat 6622, Int.ofNat 1003, Int.ofNat 115, Int.ofNat 4
],
  [
    Int.negSucc 19405269185935764315, Int.ofNat 37407421309207897097, Int.negSucc 32682442041508330759, Int.ofNat 24130776074776925741, Int.negSucc 13032336457426733569, Int.ofNat 2591356178676446262, Int.ofNat 4029727235148314484, Int.negSucc 5849546191777707987,
    Int.ofNat 4356203093970076865, Int.negSucc 1964214894957367150, Int.ofNat 307522898379061001, Int.ofNat 293151788653460690, Int.negSucc 279234621776400842, Int.ofNat 124534054823242715, Int.negSucc 30822909988893833, Int.ofNat 2848609077770780,
    Int.ofNat 385973730094437, Int.negSucc 68139105483456, Int.ofNat 24721820237128, Int.negSucc 11727978233434, Int.negSucc 11202950206405, Int.ofNat 5029959895340, Int.ofNat 1891137989625, Int.ofNat 274945823614,
    Int.negSucc 1538547153447, Int.negSucc 2852008358281, Int.ofNat 5333607852904, Int.ofNat 1067734854826, Int.negSucc 5462800539821, Int.ofNat 773948312160, Int.ofNat 3149080098446, Int.negSucc 941041089581,
    Int.negSucc 1948986998155, Int.ofNat 507678676229, Int.ofNat 1886429738682, Int.negSucc 231493947496, Int.negSucc 1696543766013, Int.ofNat 142001765977, Int.ofNat 1130202791007, Int.negSucc 116150620599,
    Int.negSucc 572313977204, Int.ofNat 84980405560, Int.ofNat 242424302869, Int.negSucc 37024550389, Int.negSucc 100248701354, Int.negSucc 10360561135, Int.ofNat 44708243112, Int.ofNat 41446282120,
    Int.negSucc 16013683772, Int.negSucc 53060838383, Int.negSucc 7126437034, Int.ofNat 47964795451, Int.ofNat 28126645353, Int.negSucc 27380915648, Int.negSucc 39961701202, Int.negSucc 5084317074,
    Int.ofNat 28395314513, Int.ofNat 28802594902, Int.ofNat 6139542892, Int.negSucc 12777394851, Int.negSucc 16332699588, Int.negSucc 9953160428, Int.negSucc 2216972248, Int.ofNat 2220009496,
    Int.ofNat 3233077992, Int.ofNat 2540508524, Int.ofNat 1507686624, Int.ofNat 741029629, Int.ofNat 313148588, Int.ofNat 116292046, Int.ofNat 38399145, Int.ofNat 11382388,
    Int.ofNat 3038183, Int.ofNat 733764, Int.ofNat 159874, Int.ofNat 31310, Int.ofNat 5421, Int.ofNat 791, Int.ofNat 84, Int.ofNat 0
],
  [
    Int.ofNat 10152804061037239526, Int.negSucc 18411444600855017887, Int.ofNat 13001944780042348022, Int.negSucc 5232415434318787882, Int.negSucc 2569432337161201346, Int.ofNat 7720970709563413166, Int.negSucc 8807268968627596824, Int.ofNat 6580405173254755857,
    Int.negSucc 3208080929689633066, Int.ofNat 629498290373001319, Int.ofNat 487423250097980596, Int.negSucc 562845229546793869, Int.ofNat 293816581787246622, Int.negSucc 86421718704484279, Int.ofNat 9530363288775592, Int.ofNat 2084584416615130,
    Int.negSucc 481599245663857, Int.negSucc 76516553397332, Int.negSucc 28030298842454, Int.ofNat 6830211757088, Int.ofNat 15912438803843, Int.negSucc 1004982490529, Int.negSucc 5100294446345, Int.negSucc 267443716562,
    Int.ofNat 1543955225910, Int.ofNat 3990699837722, Int.negSucc 3160653283813, Int.negSucc 4835897005697, Int.ofNat 6123830550239, Int.ofNat 2010074784721, Int.negSucc 6234710882948, Int.ofNat 561723545173,
    Int.ofNat 3516940593920, Int.negSucc 1070461072104, Int.negSucc 699238013589, Int.ofNat 515206976916, Int.negSucc 603016187069, Int.negSucc 13666866526, Int.ofNat 688265880262, Int.negSucc 168603193257,
    Int.negSucc 399391570837, Int.ofNat 158756014681, Int.ofNat 180577746430, Int.negSucc 87332218759, Int.negSucc 84234630520, Int.ofNat 18990656599, Int.ofNat 46449254511, Int.ofNat 24898332103,
    Int.negSucc 22837750618, Int.negSucc 44673191568, Int.negSucc 633913262, Int.ofNat 45568034607, Int.ofNat 24250331434, Int.negSucc 29312556942, Int.negSucc 39728540070, Int.negSucc 1430109605,
    Int.ofNat 31063201154, Int.ofNat 27083885470, Int.ofNat 3674989045, Int.negSucc 13739426357, Int.negSucc 16221659065, Int.negSucc 9183017983, Int.negSucc 1569656787, Int.ofNat 2468898770,
    Int.ofNat 3246862906, Int.ofNat 2449703761, Int.ofNat 1420136502, Int.ofNat 684446402, Int.ofNat 284405346, Int.ofNat 103911246, Int.ofNat 33805440, Int.ofNat 9858747,
    Int.ofNat 2592570, Int.ofNat 615329, Int.ofNat 131692, Int.ofNat 25271, Int.ofNat 4245, Int.ofNat 596, Int.ofNat 55, Int.negSucc 2
]
]

private def c2_LL_3_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1429383221607011289, Int.negSucc 3913673555787576626, Int.ofNat 6635276612078183560, Int.negSucc 9751707588663869050, Int.ofNat 11566636281545857456, Int.negSucc 10877872560242249971, Int.ofNat 7840126732895502803, Int.negSucc 3903735804343677043,
    Int.ofNat 761086480040342327, Int.ofNat 760229505881746235, Int.negSucc 936172138062454284, Int.ofNat 547014245067706290, Int.negSucc 184978323824409569, Int.ofNat 24295152203433559, Int.ofNat 6668140015215683, Int.negSucc 2356625657061662,
    Int.negSucc 418978987021771, Int.ofNat 134970998965248, Int.ofNat 78988459201840, Int.ofNat 6193582221279, Int.negSucc 22168732414769, Int.negSucc 3189695631880, Int.ofNat 4481158769697, Int.ofNat 3007842319012,
    Int.negSucc 376896916846, Int.negSucc 6489110110013, Int.ofNat 3457241923746, Int.ofNat 6554925244095, Int.negSucc 5400798192063, Int.negSucc 4478312524937, Int.ofNat 4725395902046, Int.ofNat 2378290180859,
    Int.negSucc 3694981826361, Int.negSucc 801183058971, Int.ofNat 2954054686479, Int.negSucc 71225494986, Int.negSucc 2110903001853, Int.ofNat 326223795675, Int.ofNat 1206728714043, Int.negSucc 278518365564,
    Int.negSucc 541638758327, Int.ofNat 166119817932, Int.ofNat 204101989312, Int.negSucc 71571425289, Int.negSucc 80787222989, Int.ofNat 6375183977, Int.ofNat 42924413844, Int.ofNat 32578865648,
    Int.negSucc 24315616934, Int.negSucc 50606810712, Int.ofNat 4491401845, Int.ofNat 51873032724, Int.ofNat 18438761411, Int.negSucc 36217166078, Int.negSucc 36343308703, Int.ofNat 4181940342,
    Int.ofNat 31816349123, Int.ofNat 25336978419, Int.ofNat 1289892225, Int.negSucc 15135630966, Int.negSucc 15795863440, Int.negSucc 8254348425, Int.negSucc 912298768, Int.ofNat 2750540918,
    Int.ofNat 3229143515, Int.ofNat 2342229428, Int.ofNat 1321147070, Int.ofNat 622713476, Int.ofNat 253771260, Int.ofNat 91038658, Int.ofNat 29079250, Int.ofNat 8332583,
    Int.ofNat 2150447, Int.ofNat 500288, Int.ofNat 104937, Int.ofNat 19560, Int.ofNat 3194, Int.ofNat 416, Int.ofNat 31, Int.negSucc 4
],
  [
    Int.negSucc 6500154300085442212, Int.ofNat 13076261731725118477, Int.negSucc 13049839521878792190, Int.ofNat 12301393003117929855, Int.negSucc 10272197046361847871, Int.ofNat 6997078303151796453, Int.negSucc 3297028868835583061, Int.ofNat 332275636953773236,
    Int.ofNat 1170816496082386756, Int.negSucc 1328535275377166235, Int.ofNat 823818439854982819, Int.negSucc 307698202481221416, Int.ofNat 45732719608205595, Int.ofNat 15286481112694191, Int.negSucc 7162699716609676, Int.negSucc 967237263670679,
    Int.ofNat 914463726712814, Int.ofNat 144086324326955, Int.negSucc 118903391127677, Int.negSucc 45131259154031, Int.ofNat 20305187704000, Int.ofNat 12632416901407, Int.negSucc 4953811853606, Int.negSucc 3168036000888,
    Int.negSucc 2114516283003, Int.ofNat 7878985529733, Int.ofNat 1194048688668, Int.negSucc 11212548803781, Int.ofNat 3982424303240, Int.ofNat 7848007975194, Int.negSucc 6043716122718, Int.negSucc 3314817102508,
    Int.ofNat 4062673957684, Int.ofNat 1285196328869, Int.negSucc 1293815126975, Int.negSucc 930983996617, Int.negSucc 177440269138, Int.ofNat 818499694235, Int.ofNat 444047920080, Int.negSucc 577036780547,
    Int.negSucc 280919317237, Int.ofNat 326189349441, Int.ofNat 132810760234, Int.negSucc 149363882753, Int.negSucc 73253910350, Int.ofNat 44421756858, Int.ofNat 54130457433, Int.ofNat 12044848409,
    Int.negSucc 38829572232, Int.negSucc 39117296930, Int.ofNat 17023566816, Int.ofNat 47048654282, Int.ofNat 10051766558, Int.negSucc 37021813306, Int.negSucc 33515698462, Int.ofNat 8179766936,
    Int.ofNat 34097154278, Int.ofNat 22846565378, Int.negSucc 1978694002, Int.negSucc 16010879898, Int.negSucc 15270661995, Int.negSucc 7244713663, Int.negSucc 149241483, Int.ofNat 2988718122,
    Int.ofNat 3191579047, Int.ofNat 2215177835, Int.ofNat 1211718668, Int.ofNat 557676446, Int.ofNat 222190257, Int.ofNat 78065685, Int.ofNat 24430054, Int.ofNat 6857334,
    Int.ofNat 1730984, Int.ofNat 394355, Int.ofNat 80319, Int.ofNat 14616, Int.ofNat 2257, Int.ofNat 275, Int.ofNat 12, Int.negSucc 5
],
  [
    Int.ofNat 4903752862477999711, Int.negSucc 9461117923397663775, Int.ofNat 8379598155896357181, Int.negSucc 6520201878952866636, Int.ofNat 4037825540569003860, Int.negSucc 1420757166888600152, Int.negSucc 641624928678214571, Int.ofNat 1647989714699244841,
    Int.negSucc 1612854939698106467, Int.ofNat 1012619639521512051, Int.negSucc 400980937493339648, Int.ofNat 62548990474728452, Int.ofNat 27339970512068703, Int.negSucc 14907581949958446, Int.negSucc 1574484749907279, Int.ofNat 2772649451061662,
    Int.negSucc 30391179888147, Int.negSucc 488449470220196, Int.ofNat 14660565263859, Int.ofNat 94154287185056, Int.negSucc 963790535812, Int.negSucc 19971892989761, Int.negSucc 875403976074, Int.ofNat 5664372251174,
    Int.ofNat 5114555771360, Int.negSucc 7980410937988, Int.negSucc 4728502197058, Int.ofNat 11667779832365, Int.ofNat 789640319454, Int.negSucc 11329281770609, Int.ofNat 2413333413935, Int.ofNat 7613581044837,
    Int.negSucc 3498720764033, Int.negSucc 3369617285905, Int.ofNat 3047099437895, Int.ofNat 680938185977, Int.negSucc 1973229421363, Int.ofNat 289687070142, Int.ofNat 972300361686, Int.negSucc 369783359806,
    Int.negSucc 356492797318, Int.ofNat 226917849225, Int.ofNat 99026808258, Int.negSucc 103839091341, Int.negSucc 35325155410, Int.ofNat 28495753401, Int.ofNat 32192269340, Int.ofNat 15639146957,
    Int.negSucc 31113820068, Int.negSucc 40648817147, Int.ofNat 18414290089, Int.ofNat 50939736861, Int.ofNat 4611632681, Int.negSucc 43963553885, Int.negSucc 28948566101, Int.ofNat 15540175294,
    Int.ofNat 34045846909, Int.ofNat 19496339194, Int.negSucc 4640609527, Int.negSucc 17144176911, Int.negSucc 14483016508, Int.negSucc 6005781305, Int.ofNat 560326948, Int.ofNat 3221170793,
    Int.ofNat 3118902635, Int.ofNat 2066684910, Int.ofNat 1096055427, Int.ofNat 490275749, Int.ofNat 190724123, Int.ofNat 65428478, Int.ofNat 20011408, Int.ofNat 5481991,
    Int.ofNat 1352924, Int.ofNat 298999, Int.ofNat 59520, Int.ofNat 10311, Int.ofNat 1531, Int.ofNat 158, Int.ofNat 0, Int.negSucc 6
],
  [
    Int.negSucc 1401723552302209927, Int.ofNat 2520475466015878861, Int.negSucc 1718597735679336034, Int.ofNat 557100971918483450, Int.ofNat 671457252859471747, Int.negSucc 1594559038503710223, Int.ofNat 1924355187385152513, Int.negSucc 1639559482357013263,
    Int.ofNat 1010313150120513493, Int.negSucc 408188789635464995, Int.ofNat 60219183651162080, Int.ofNat 39207436301326793, Int.negSucc 22264310388291929, Int.negSucc 2527889540087494, Int.ofNat 5683696362820589, Int.negSucc 656356584007978,
    Int.negSucc 1160467794803269, Int.ofNat 310367514332880, Int.ofNat 217363428566407, Int.negSucc 83523505335859, Int.negSucc 40563682848930, Int.ofNat 19838435959110, Int.ofNat 7475264275434, Int.negSucc 1972221507546,
    Int.negSucc 10177487422703, Int.ofNat 6098081642540, Int.ofNat 11818170648157, Int.negSucc 13251085888413, Int.negSucc 5796700758310, Int.ofNat 12549028966784, Int.ofNat 237309377002, Int.negSucc 8039832976629,
    Int.ofNat 1240941827007, Int.ofNat 4737027814711, Int.negSucc 597840243484, Int.negSucc 3005793922986, Int.negSucc 45888648165, Int.ofNat 1865110288074, Int.ofNat 193779784866, Int.negSucc 1009270828550,
    Int.negSucc 121327219763, Int.ofNat 468331715247, Int.ofNat 60677555483, Int.negSucc 189802936818, Int.negSucc 50398514087, Int.ofNat 61451556646, Int.ofNat 56157429362, Int.negSucc 1654735469,
    Int.negSucc 53457718429, Int.negSucc 28837855309, Int.ofNat 37036712648, Int.ofNat 43911290663, Int.negSucc 9130718921, Int.negSucc 42816970910, Int.negSucc 22092780639, Int.ofNat 19255011348,
    Int.ofNat 34740017036, Int.ofNat 16158120269, Int.negSucc 8356903272, Int.negSucc 17639659728, Int.negSucc 13372647567, Int.negSucc 4797409601, Int.ofNat 1335615499, Int.ofNat 3389054863,
    Int.ofNat 3006700131, Int.ofNat 1904719241, Int.ofNat 973166191, Int.ofNat 423325045, Int.ofNat 160087305, Int.ofNat 53532075, Int.ofNat 15939637, Int.ofNat 4259533,
    Int.ofNat 1018553, Int.ofNat 219852, Int.ofNat 41770, Int.ofNat 7033, Int.ofNat 940, Int.ofNat 81, Int.negSucc 7, Int.negSucc 6
],
  [
    Int.negSucc 584432726164671154, Int.ofNat 1261692647875801513, Int.negSucc 1497768394885884315, Int.ofNat 1758992260419750933, Int.negSucc 1887058187774297192, Int.ofNat 1754824372983547182, Int.negSucc 1349889550223788736, Int.ofNat 804171327387932011,
    Int.negSucc 320086889228860189, Int.ofNat 37355200692109079, Int.ofNat 44430205692525997, Int.negSucc 23894262528253662, Int.negSucc 4490754651363233, Int.ofNat 8687248984020652, Int.negSucc 1450846680613604, Int.negSucc 2087106412688645,
    Int.ofNat 935215272162534, Int.ofNat 341707009585890, Int.negSucc 292898388840092, Int.negSucc 37755810800540, Int.ofNat 70565463715431, Int.ofNat 310794834917, Int.negSucc 14713639306544, Int.negSucc 2397676270461,
    Int.ofNat 12095884790167, Int.ofNat 814907954587, Int.negSucc 17481712365710, Int.ofNat 7716866019627, Int.ofNat 14234044803705, Int.negSucc 13029566228611, Int.negSucc 6420378018517, Int.ofNat 11010696976969,
    Int.ofNat 1025309632874, Int.negSucc 5704873105946, Int.ofNat 690569801304, Int.ofNat 1654046952645, Int.negSucc 578959084274, Int.ofNat 37286996407, Int.ofNat 158678831924, Int.negSucc 341149888383,
    Int.ofNat 61453640379, Int.ofNat 238037282276, Int.negSucc 87754946273, Int.negSucc 122518188621, Int.ofNat 37411892059, Int.ofNat 53384356816, Int.ofNat 11187363425, Int.negSucc 10770558061,
    Int.negSucc 33835447101, Int.negSucc 19669357454, Int.ofNat 32346879013, Int.ofNat 40778412332, Int.negSucc 12645665600, Int.negSucc 46802104388, Int.negSucc 16660421891, Int.ofNat 27172990686,
    Int.ofNat 33375176689, Int.ofNat 11003360589, Int.negSucc 10940641721, Int.negSucc 18036932577, Int.negSucc 12141821569, Int.negSucc 3340146877, Int.ofNat 1999343231, Int.ofNat 3504646699,
    Int.ofNat 2863119045, Int.ofNat 1721635317, Int.ofNat 850298619, Int.ofNat 357389413, Int.ofNat 131339707, Int.ofNat 42626052, Int.ofNat 12347698, Int.ofNat 3192759,
    Int.ofNat 744201, Int.ofNat 153474, Int.ofNat 28446, Int.ofNat 4402, Int.ofNat 547, Int.ofNat 26, Int.negSucc 11, Int.negSucc 5
],
  [
    Int.ofNat 821520312495114006, Int.negSucc 1629579669241794310, Int.ofNat 1574343826151599633, Int.negSucc 1442165641507897315, Int.ofNat 1203645320979626425, Int.negSucc 867706251693174041, Int.ofNat 497870803718055407, Int.negSucc 189024777861746019,
    Int.ofNat 10682259672490287, Int.ofNat 37940379114438677, Int.negSucc 17420035784383341, Int.negSucc 7149985683427465, Int.ofNat 10083614045591941, Int.negSucc 1584345771691950, Int.negSucc 3107891034789208, Int.ofNat 1708543533732411,
    Int.ofNat 451539220207145, Int.negSucc 648445751316582, Int.ofNat 32037557019748, Int.ofNat 161321275232287, Int.negSucc 35668672789642, Int.negSucc 30360388438999, Int.ofNat 9799104195155, Int.ofNat 13567926852171,
    Int.negSucc 12056040340407, Int.negSucc 9279324542748, Int.ofNat 20580372337425, Int.negSucc 553648774277, Int.negSucc 19659050623816, Int.ofNat 7071127378725, Int.ofNat 12625514217402, Int.negSucc 7990811361401,
    Int.negSucc 6081019918791, Int.ofNat 6383209740347, Int.ofNat 2295093610303, Int.negSucc 4292741534206, Int.negSucc 670960021934, Int.ofNat 2441455692645, Int.ofNat 121519981245, Int.negSucc 1151109365010,
    Int.ofNat 18362808951, Int.ofNat 454293651122, Int.negSucc 20839919563, Int.negSucc 159114346453, Int.negSucc 14061060981, Int.ofNat 52666076837, Int.ofNat 45312839308, Int.negSucc 11020520127,
    Int.negSucc 58809332865, Int.negSucc 13790487445, Int.ofNat 53370373064, Int.ofNat 33551489786, Int.negSucc 30447061661, Int.negSucc 43408843973, Int.negSucc 5077294135, Int.ofNat 29782027927,
    Int.ofNat 31104006862, Int.ofNat 6983119182, Int.negSucc 14393105754, Int.negSucc 17861696959, Int.negSucc 10389163916, Int.negSucc 2038162503, Int.ofNat 2652195363, Int.ofNat 3549069939,
    Int.ofNat 2668382092, Int.ofNat 1534353373, Int.ofNat 725754231, Int.ofNat 295356833, Int.ofNat 104915054, Int.ofNat 33024750, Int.ofNat 9241086, Int.ofNat 2322620,
    Int.ofNat 517448, Int.ofNat 104108, Int.ofNat 17896, Int.ofNat 2663, Int.ofNat 261, Int.negSucc 3, Int.negSucc 12, Int.negSucc 5
],
  [
    Int.negSucc 430821941878064037, Int.ofNat 832060231270715306, Int.negSucc 743663893587819215, Int.ofNat 600936609119409510, Int.negSucc 420100081992480723, Int.ofNat 233573940451730752, Int.negSucc 82678977875320725, Int.negSucc 2479140777863471,
    Int.ofNat 22360851720729704, Int.negSucc 6967756086792674, Int.negSucc 8431495131340197, Int.ofNat 8546844350761725, Int.negSucc 479046968637549, Int.negSucc 3890301203381828, Int.ofNat 2168065067863249, Int.ofNat 619907139603398,
    Int.negSucc 1069348139452006, Int.ofNat 160386536667561, Int.ofNat 290352335341758, Int.negSucc 122062951327672, Int.negSucc 47570077814255, Int.ofNat 36151464211381, Int.ofNat 9562667679062, Int.negSucc 18419009779484,
    Int.ofNat 2119308830648, Int.ofNat 21454562490874, Int.negSucc 18625414075207, Int.negSucc 12924222672056, Int.ofNat 23758398648190, Int.ofNat 199551108848, Int.negSucc 17022724428929, Int.ofNat 5155581370083,
    Int.ofNat 8889928394686, Int.negSucc 3909132266125, Int.negSucc 4217516911285, Int.ofNat 1355578318360, Int.ofNat 2170956779976, Int.negSucc 19903350792, Int.negSucc 1202185483923, Int.negSucc 263764621645,
    Int.ofNat 642931139242, Int.ofNat 198657476830, Int.negSucc 305137998511, Int.negSucc 118980284991, Int.ofNat 112434755451, Int.ofNat 74231276382, Int.negSucc 12692316546, Int.negSucc 42957142046,
    Int.negSucc 31331047993, Int.ofNat 12191876114, Int.ofNat 42567481575, Int.ofNat 18425231308, Int.negSucc 30576060486, Int.negSucc 40342034605, Int.ofNat 368503685, Int.ofNat 35862879533,
    Int.ofNat 28135282336, Int.ofNat 451456779, Int.negSucc 16409105633, Int.negSucc 17088756238, Int.negSucc 8738736468, Int.negSucc 556249011, Int.ofNat 3158795359, Int.ofNat 3499046672,
    Int.ofNat 2454262753, Int.ofNat 1332957880, Int.ofNat 607518814, Int.ofNat 237592006, Int.ofNat 81584809, Int.ofNat 24751528, Int.ofNat 6709162, Int.ofNat 1611793,
    Int.ofNat 349593, Int.ofNat 65559, Int.ofNat 10968, Int.ofNat 1389, Int.ofNat 102, Int.negSucc 18, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.ofNat 135015108920105862, Int.negSucc 254608986175615769, Int.ofNat 211296325122123030, Int.negSucc 149084952918756267, Int.ofNat 82455377138184437, Int.negSucc 28051348237648062, Int.negSucc 2109524041542119, Int.ofNat 7530678217474466,
    Int.ofNat 266100482935181, Int.negSucc 6526969469274242, Int.ofNat 4605127938375082, Int.ofNat 1257136564851975, Int.negSucc 3908885668077670, Int.ofNat 1870790537475006, Int.ofNat 928039846010418, Int.negSucc 1388339021877803,
    Int.ofNat 257560102782594, Int.ofNat 436491613581611, Int.negSucc 246743056125549, Int.negSucc 63914266085469, Int.ofNat 86118682191563, Int.ofNat 589632956790, Int.negSucc 27723444898130, Int.ofNat 13332211789326,
    Int.ofNat 11417892590627, Int.negSucc 26700334737190, Int.ofNat 5917394499909, Int.ofNat 25749814558742, Int.negSucc 18885050162957, Int.negSucc 13892544029843, Int.ofNat 19681100262381, Int.ofNat 3161445623546,
    Int.negSucc 12804465284420, Int.ofNat 1675398681120, Int.ofNat 5757863954442, Int.negSucc 2273288277576, Int.negSucc 1749260839381, Int.ofNat 1388176474430, Int.ofNat 251629040393, Int.negSucc 550575060467,
    Int.ofNat 91914501856, Int.ofNat 135344924654, Int.negSucc 92158352998, Int.negSucc 15095561423, Int.ofNat 34541950628, Int.ofNat 5943173348, Int.ofNat 14365009714, Int.negSucc 11366851839,
    Int.negSucc 44772155626, Int.ofNat 4442858876, Int.ofNat 56381851595, Int.ofNat 14670114973, Int.negSucc 47228839732, Int.negSucc 35366919928, Int.ofNat 15326450192, Int.ofNat 36558998930,
    Int.ofNat 21973218246, Int.negSucc 3765523866, Int.negSucc 18601210617, Int.negSucc 16045418391, Int.negSucc 6494415320, Int.ofNat 669075512, Int.ofNat 3555262987, Int.ofNat 3390007294,
    Int.ofNat 2191801968, Int.ofNat 1138220141, Int.ofNat 494315149, Int.ofNat 186212745, Int.ofNat 61425949, Int.ofNat 17983009, Int.ofNat 4657885, Int.ofNat 1085598,
    Int.ofNat 220173, Int.ofNat 40324, Int.ofNat 5915, Int.ofNat 681, Int.ofNat 7, Int.negSucc 23, Int.negSucc 9, Int.negSucc 2
]
]

private def c2_LL_3_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 27860386601430599, Int.ofNat 51087136903132793, Int.negSucc 38727670486954273, Int.ofNat 22814048195729433, Int.negSucc 8704392596561880, Int.ofNat 606223925695784, Int.ofNat 738411100482727, Int.ofNat 1469371305814958,
    Int.negSucc 2632284340222563, Int.ofNat 735584742490210, Int.ofNat 2166891369324047, Int.negSucc 2845949860073135, Int.ofNat 858083691540586, Int.ofNat 1254813618214277, Int.negSucc 1404534705139021, Int.ofNat 195853189430712,
    Int.ofNat 576101123546592, Int.negSucc 359418144125418, Int.negSucc 79663574769128, Int.ofNat 152267139571434, Int.negSucc 14914943461267, Int.negSucc 46167525852121, Int.ofNat 24106357655954, Int.ofNat 4838345926436,
    Int.negSucc 26444803471618, Int.ofNat 24567997996212, Int.ofNat 11125186132185, Int.negSucc 33518410049584, Int.ofNat 6424802534988, Int.ofNat 24159905510619, Int.negSucc 12835236212232, Int.negSucc 11896822777503,
    Int.ofNat 11187810374392, Int.ofNat 4635056939894, Int.negSucc 7525515306625, Int.negSucc 1722841758691, Int.ofNat 4379873551120, Int.ofNat 713467452440, Int.negSucc 2232037203057, Int.negSucc 314783965044,
    Int.ofNat 994034622389, Int.ofNat 145165606506, Int.negSucc 389446676527, Int.negSucc 89611845380, Int.ofNat 128567426891, Int.ofNat 77632335636, Int.negSucc 20883831356, Int.negSucc 67898005105,
    Int.negSucc 25162129241, Int.ofNat 46594142037, Int.ofNat 44449397345, Int.negSucc 13843141095, Int.negSucc 43882109632, Int.negSucc 21909166706, Int.ofNat 19621770200, Int.ofNat 37582570554,
    Int.ofNat 17524269871, Int.negSucc 10348459915, Int.negSucc 19519984936, Int.negSucc 13931754740, Int.negSucc 4594243458, Int.ofNat 1908033736, Int.ofNat 3808207613, Int.ofNat 3166453759,
    Int.ofNat 1927909304, Int.ofNat 941899415, Int.ofNat 392414340, Int.ofNat 141312673, Int.ofNat 44800355, Int.ofNat 12522653, Int.ofNat 3132719, Int.ofNat 684340,
    Int.ofNat 135404, Int.ofNat 22080, Int.ofNat 3104, Int.ofNat 227, Int.negSucc 32, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2
],
  [
    Int.ofNat 3975000785755625, Int.negSucc 7027643690857299, Int.ofNat 4707080806346047, Int.negSucc 2088241207899395, Int.ofNat 294050978501300, Int.ofNat 240177555104214, Int.negSucc 56600378388675, Int.ofNat 147440541037789,
    Int.negSucc 900943354987880, Int.ofNat 1584397639048538, Int.negSucc 1184118938870147, Int.negSucc 208789316372925, Int.ofNat 1279328234044896, Int.negSucc 1024136249222645, Int.negSucc 44370461005877, Int.ofNat 654654440459275,
    Int.negSucc 381138146092405, Int.negSucc 114776887747836, Int.ofNat 217326604402413, Int.negSucc 35044827054406, Int.negSucc 70053188441865, Int.ofNat 38602543960153, Int.ofNat 5255407120022, Int.negSucc 23463883669903,
    Int.ofNat 30604856301851, Int.negSucc 7346456242742, Int.negSucc 33570392116540, Int.ofNat 30523974290622, Int.ofNat 13646343960360, Int.negSucc 30525124388443, Int.ofNat 3019994520662, Int.ofNat 18716877974920,
    Int.negSucc 6969931701570, Int.negSucc 8634061047118, Int.ofNat 4260983076318, Int.ofNat 3584899327136, Int.negSucc 1383795301710, Int.negSucc 1626005801888, Int.ofNat 107196665163, Int.ofNat 849347295575,
    Int.ofNat 176361581410, Int.negSucc 447655937937, Int.negSucc 153025472296, Int.ofNat 201583534056, Int.ofNat 89720492009, Int.negSucc 60194520638, Int.negSucc 36494696023, Int.negSucc 5588784074,
    Int.negSucc 5780606640, Int.ofNat 23092675670, Int.ofNat 36814891268, Int.negSucc 10947498842, Int.negSucc 50031269894, Int.negSucc 16906579975, Int.ofNat 33449524371, Int.ofNat 35882894220,
    Int.ofNat 7952608619, Int.negSucc 13979542887, Int.negSucc 19504719855, Int.negSucc 12028983631, Int.negSucc 2250919684, Int.ofNat 2852943002, Int.ofNat 3865305335, Int.ofNat 2912226785,
    Int.ofNat 1634679729, Int.ofNat 762075070, Int.ofNat 301266922, Int.ofNat 103837055, Int.ofNat 31377365, Int.ofNat 8427786, Int.ofNat 1979827, Int.ofNat 420342,
    Int.ofNat 74747, Int.ofNat 11903, Int.ofNat 1259, Int.ofNat 29, Int.negSucc 42, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.negSucc 78977639520220, Int.ofNat 29761384004487, Int.ofNat 268030869918647, Int.negSucc 544453030233956, Int.ofNat 655476984011317, Int.negSucc 619235660726580, Int.ofNat 565144845427943, Int.negSucc 541477473371941,
    Int.ofNat 392063161990784, Int.ofNat 56492648980581, Int.negSucc 643900177034378, Int.ofNat 866333652580754, Int.negSucc 427196261997295, Int.negSucc 293786707480999, Int.ofNat 591720314914495, Int.negSucc 270625666324585,
    Int.negSucc 171377747020281, Int.ofNat 246903006272907, Int.negSucc 37596771522950, Int.negSucc 97739499542739, Int.ofNat 58713562017598, Int.ofNat 8242145852719, Int.negSucc 24877386210502, Int.ofNat 28504992183898,
    Int.negSucc 21212664068862, Int.negSucc 18450065597194, Int.ofNat 43319573860697, Int.negSucc 9426069950860, Int.negSucc 34453343117619, Int.ofNat 24234731692568, Int.ofNat 15342706803442, Int.negSucc 21628802651484,
    Int.negSucc 2282307790825, Int.ofNat 12564413055610, Int.negSucc 2364728362095, Int.negSucc 5381748733072, Int.ofNat 2424084286909, Int.ofNat 1772492812301, Int.negSucc 1320957867509, Int.negSucc 441987196108,
    Int.ofNat 498417177086, Int.ofNat 77405823964, Int.negSucc 134183159191, Int.negSucc 23973756935, Int.ofNat 23312924846, Int.ofNat 43466868327, Int.ofNat 3887790621, Int.negSucc 63278644347,
    Int.negSucc 17619334841, Int.ofNat 64901302001, Int.ofNat 33630709909, Int.negSucc 44856968565, Int.negSucc 45469176481, Int.ofNat 5955257384, Int.ofNat 35620669994, Int.ofNat 29342184564,
    Int.ofNat 2678998695, Int.negSucc 18553664310, Int.negSucc 18937843901, Int.negSucc 8889638225, Int.negSucc 413213985, Int.ofNat 3595130451, Int.ofNat 3819833143, Int.ofNat 2559222592,
    Int.ofNat 1358921447, Int.ofNat 594446717, Int.ofNat 223991575, Int.ofNat 73356693, Int.ofNat 21183981, Int.ofNat 5350771, Int.ofNat 1214938, Int.ofNat 233381,
    Int.ofNat 40749, Int.ofNat 5195, Int.ofNat 442, Int.negSucc 61, Int.negSucc 42, Int.negSucc 12, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.negSucc 117883487492795, Int.ofNat 236736415850381, Int.negSucc 228437622128868, Int.ofNat 187926325478922, Int.negSucc 107361044897419, Int.ofNat 290672861833, Int.ofNat 115601432445330, Int.negSucc 241430624188640,
    Int.ofNat 368802379407514, Int.negSucc 426967243396759, Int.ofNat 296271385654263, Int.ofNat 36429821186392, Int.negSucc 359378292981291, Int.ofNat 384482218050448, Int.negSucc 90574708424924, Int.negSucc 204676446328440,
    Int.ofNat 211474694976879, Int.negSucc 8317182712845, Int.negSucc 117656567699454, Int.ofNat 69268109520922, Int.ofNat 15918766016603, Int.negSucc 34059055713435, Int.ofNat 26599661814271, Int.negSucc 26468751336043,
    Int.negSucc 1055085559496, Int.ofNat 43643949189358, Int.negSucc 35865441159891, Int.negSucc 20317167488012, Int.ofNat 42480548625830, Int.negSucc 3837765830218, Int.negSucc 27942452319118, Int.ofNat 12490338595778,
    Int.ofNat 13126938778715, Int.negSucc 11165579417620, Int.negSucc 5178442338706, Int.ofNat 7262977338163, Int.ofNat 2031885831881, Int.negSucc 3963407633748, Int.negSucc 868868738815, Int.ofNat 1891288078109,
    Int.ofNat 399889417844, Int.negSucc 801593698044, Int.negSucc 206821858327, Int.ofNat 295860818299, Int.ofNat 128905062346, Int.negSucc 79107287969, Int.negSucc 86363556171, Int.negSucc 8446654484,
    Int.ofNat 46974980971, Int.ofNat 38566716048, Int.negSucc 4967419954, Int.negSucc 36648110979, Int.negSucc 31711760836, Int.ofNat 9500690108, Int.ofNat 41320683903, Int.ofNat 25326145543,
    Int.negSucc 7698908102, Int.negSucc 20687272965, Int.negSucc 16382973930, Int.negSucc 6426544702, Int.ofNat 1490074692, Int.ofNat 4088592120, Int.ofNat 3551523212, Int.ofNat 2210770145,
    Int.ofNat 1082836819, Int.ofNat 449554345, Int.ofNat 160106071, Int.ofNat 49829196, Int.ofNat 13542844, Int.ofNat 3284126, Int.ofNat 678330, Int.ofNat 127767,
    Int.ofNat 18422, Int.ofNat 2190, Int.ofNat 3, Int.negSucc 82, Int.negSucc 30, Int.negSucc 10, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 75149079225808, Int.ofNat 153732866735750, Int.negSucc 165374126347801, Int.ofNat 182084597789187, Int.negSucc 199115435269061, Int.ofNat 205371859703323, Int.negSucc 192479758069498, Int.ofNat 150483737684769,
    Int.negSucc 70837610425796, Int.negSucc 50142095073317, Int.ofNat 179233333727807, Int.negSucc 236069759258626, Int.ofNat 148093749714835, Int.ofNat 43568171294196, Int.negSucc 175606551089225, Int.ofNat 126593288139454,
    Int.ofNat 31332706064764, Int.negSucc 112988973472204, Int.ofNat 58096580901660, Int.ofNat 24725582014061, Int.negSucc 40501159089088, Int.ofNat 23407164387055, Int.negSucc 23663710214848, Int.ofNat 10170961107972,
    Int.ofNat 35614695635379, Int.negSucc 53406833717512, Int.ofNat 2314068767135, Int.ofNat 50481005423442, Int.negSucc 31079631315440, Int.negSucc 21829425839481, Int.ofNat 31201220465591, Int.ofNat 1428787497145,
    Int.negSucc 18998981185090, Int.ofNat 3959301969746, Int.ofNat 8941943661990, Int.negSucc 2613644502817, Int.negSucc 3850085545763, Int.ofNat 821224156619, Int.ofNat 1745837907369, Int.negSucc 40221853223,
    Int.negSucc 850809513892, Int.negSucc 126910836419, Int.ofNat 401176023305, Int.ofNat 100166908638, Int.negSucc 160255088580, Int.negSucc 40633689946, Int.ofNat 45029236730, Int.negSucc 11460143936,
    Int.negSucc 5388953731, Int.ofNat 46006909423, Int.ofNat 8009278328, Int.negSucc 56010962040, Int.negSucc 29427457407, Int.ofNat 33117351165, Int.ofNat 40973341402, Int.ofNat 11891655928,
    Int.negSucc 12642659600, Int.negSucc 21340103367, Int.negSucc 14309537952, Int.negSucc 3095811373, Int.ofNat 2888188370, Int.ofNat 4215067752, Int.ofNat 3243826991, Int.ofNat 1812913731,
    Int.ofNat 838490829, Int.ofNat 326222476, Int.ofNat 109803435, Int.ofNat 32155693, Int.ofNat 8327296, Int.ofNat 1845678, Int.ofNat 371824, Int.ofNat 58923,
    Int.ofNat 8315, Int.ofNat 475, Int.negSucc 124, Int.negSucc 67, Int.negSucc 24, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 37239287514571, Int.negSucc 71902041279747, Int.ofNat 63369736855554, Int.negSucc 48341001604342, Int.ofNat 25129062655268, Int.ofNat 6217915103989, Int.negSucc 44046282273587, Int.ofNat 82622757017088,
    Int.negSucc 112397052384149, Int.ofNat 118104382842379, Int.negSucc 83195503647399, Int.ofNat 6503643961010, Int.ofNat 76776669070102, Int.negSucc 103583568022493, Int.ofNat 43800121502397, Int.ofNat 50278843305269,
    Int.negSucc 84783304905922, Int.ofNat 36144128997020, Int.ofNat 24902353510346, Int.negSucc 35628368505177, Int.ofNat 20754699904012, Int.negSucc 23231571832672, Int.ofNat 18961677179178, Int.ofNat 24346195832359,
    Int.negSucc 60928490341986, Int.ofNat 25564734708065, Int.ofNat 44768699386260, Int.negSucc 53966460847169, Int.negSucc 4532085557816, Int.ofNat 43615490680885, Int.negSucc 17723353990031, Int.negSucc 20727096549732,
    Int.ofNat 18197808413088, Int.ofNat 5235366870518, Int.negSucc 10788580666314, Int.ofNat 527824356701, Int.ofNat 4696536563270, Int.negSucc 1247252214736, Int.negSucc 1638449866148, Int.ofNat 676908657618,
    Int.ofNat 491807593376, Int.negSucc 222377200828, Int.negSucc 158304518434, Int.ofNat 38069716040, Int.ofNat 91876746612, Int.ofNat 14685174708, Int.negSucc 86536831216, Int.negSucc 31726608749,
    Int.ofNat 77516449657, Int.ofNat 44122326107, Int.negSucc 49270832119, Int.negSucc 50348423118, Int.ofNat 4215231568, Int.ofNat 35036724258, Int.ofNat 32988727270, Int.ofNat 6262334594,
    Int.negSucc 19629186920, Int.negSucc 21257283562, Int.negSucc 9979844696, Int.negSucc 646352435, Int.ofNat 3902021077, Int.ofNat 4199384071, Int.ofNat 2768722429, Int.ofNat 1449961317,
    Int.ofNat 620104926, Int.ofNat 226831068, Int.ofNat 71711557, Int.ofNat 19849047, Int.ofNat 4718330, Int.ofNat 1012028, Int.ofNat 173782, Int.ofNat 27408,
    Int.ofNat 2415, Int.negSucc 59, Int.negSucc 137, Int.negSucc 57, Int.negSucc 13, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 33531265740731, Int.negSucc 68466505980582, Int.ofNat 71331396104888, Int.negSucc 75774642430952, Int.ofNat 79082993166218, Int.negSucc 79711326867461, Int.ofNat 73506657272027, Int.negSucc 58214805978387,
    Int.ofNat 31449939584964, Int.ofNat 4095391034985, Int.negSucc 40083964461628, Int.ofNat 60014209197536, Int.negSucc 47127710931011, Int.ofNat 2727052615853, Int.ofNat 44479352502786, Int.negSucc 54827967831405,
    Int.ofNat 23651538109879, Int.ofNat 14408426997869, Int.negSucc 26818917575324, Int.ofNat 26221773768392, Int.negSucc 32953113382396, Int.ofNat 25935158061731, Int.ofNat 20120775616977, Int.negSucc 68091550160920,
    Int.ofNat 46272673483759, Int.ofNat 32377431304771, Int.negSucc 69697662491980, Int.ofNat 20460018399687, Int.ofNat 43536743568982, Int.negSucc 38485155511589, Int.negSucc 11472240052752, Int.ofNat 29370794949290,
    Int.negSucc 4718164249933, Int.negSucc 15678704550281, Int.ofNat 7832907922460, Int.ofNat 6910766310174, Int.negSucc 5786657944993, Int.negSucc 2788097636384, Int.ofNat 3198683903248, Int.ofNat 1110807903308,
    Int.negSucc 1478512178588, Int.negSucc 474779559319, Int.ofNat 591808905489, Int.ofNat 237883515668, Int.negSucc 195719301991, Int.negSucc 134974964431, Int.ofNat 35055514778, Int.ofNat 68228886082,
    Int.ofNat 21581048013, Int.negSucc 11278369817, Int.negSucc 28021230323, Int.negSucc 33185249467, Int.ofNat 3336150057, Int.ofNat 44763054427, Int.ofNat 30114098366, Int.negSucc 8613590053,
    Int.negSucc 22798720534, Int.negSucc 17601411362, Int.negSucc 6918149381, Int.ofNat 1838536141, Int.ofNat 4568123761, Int.ofNat 3806317827, Int.ofNat 2314882177, Int.ofNat 1097992842,
    Int.ofNat 439410233, Int.ofNat 150334760, Int.ofNat 44548354, Int.ofNat 11361250, Int.ofNat 2588506, Int.ofNat 478152, Int.ofNat 81944, Int.ofNat 8906,
    Int.ofNat 506, Int.negSucc 239, Int.negSucc 122, Int.negSucc 32, Int.negSucc 10, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 13909777649693, Int.ofNat 26304454303573, Int.negSucc 21768958022340, Int.ofNat 14009321417427, Int.negSucc 2910717748284, Int.negSucc 11051423153930, Int.ofNat 27053438836666, Int.negSucc 42152972035995,
    Int.ofNat 53161278581765, Int.negSucc 54049638636660, Int.ofNat 41533598553168, Int.negSucc 13449662172040, Int.negSucc 21280940371448, Int.ofNat 48598435857638, Int.negSucc 51037013784736, Int.ofNat 28319548662577,
    Int.ofNat 4756787730732, Int.negSucc 30494878086834, Int.ofNat 45165464525003, Int.negSucc 48916116874739, Int.ofNat 25273842807164, Int.ofNat 30661338896886, Int.negSucc 79870942099027, Int.ofNat 59290894080064,
    Int.ofNat 25711754777345, Int.negSucc 82354487629301, Int.ofNat 45060261109928, Int.ofNat 35994364714384, Int.negSucc 57866316492175, Int.ofNat 7545979251470, Int.ofNat 34077943727908, Int.negSucc 20483072017128,
    Int.negSucc 12235796649728, Int.ofNat 16053581826213, Int.ofNat 2832425058925, Int.negSucc 9097948466567, Int.negSucc 549541098599, Int.ofNat 4523235359922, Int.ofNat 281284265866, Int.negSucc 2140027783317,
    Int.negSucc 241845462163, Int.ofNat 969763295182, Int.ofNat 165352815147, Int.negSucc 404519529853, Int.negSucc 78191673361, Int.ofNat 147683098729, Int.ofNat 4859779705, Int.negSucc 48199620004,
    Int.ofNat 44052943983, Int.ofNat 26374992342, Int.negSucc 61105787797, Int.negSucc 38057645054, Int.ofNat 38769199818, Int.ofNat 45869562979, Int.ofNat 10456292226, Int.negSucc 14493385214,
    Int.negSucc 22992987651, Int.negSucc 15202291690, Int.negSucc 2555070937, Int.ofNat 3602716959, Int.ofNat 4591647501, Int.ofNat 3386977776, Int.ofNat 1806055473, Int.ofNat 798085304,
    Int.ofNat 296392697, Int.ofNat 94262005, Int.ofNat 25814652, Int.ofNat 6241384, Int.ofNat 1235774, Int.ofNat 226774, Int.ofNat 28161, Int.ofNat 2771,
    Int.negSucc 326, Int.negSucc 240, Int.negSucc 73, Int.negSucc 25, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 33990635431777, Int.ofNat 68187490177094, Int.negSucc 67806936379845, Int.ofNat 67002136169045, Int.negSucc 63909287150053, Int.ofNat 57965352242615, Int.negSucc 46761436254726, Int.ofNat 29903363425275,
    Int.negSucc 6234124022842, Int.negSucc 21670177004284, Int.ofNat 50056394994250, Int.negSucc 70529540128307, Int.ofNat 74773570551952, Int.negSucc 56408599711135, Int.ofNat 18220150498927, Int.ofNat 27242469085967,
    Int.negSucc 63237426437470, Int.ofNat 75749120768384, Int.negSucc 57861442408242, Int.ofNat 7603362497078, Int.ofNat 57719744148407, Int.negSucc 95049332132673, Int.ofNat 60432869973391, Int.ofNat 31014820297260,
    Int.negSucc 94102594562458, Int.ofNat 61456137501797, Int.ofNat 29630267524416, Int.negSucc 72919893649655, Int.ofNat 28277763673100, Int.ofNat 33842065891122, Int.negSucc 38197613462955, Int.negSucc 2153686912477,
    Int.ofNat 23554197148796, Int.negSucc 7551166880886, Int.negSucc 9589798948579, Int.ofNat 6045737104955, Int.ofNat 2882538299043, Int.negSucc 2919882844548, Int.negSucc 774768626245, Int.ofNat 1087328159851,
    Int.ofNat 288582106171, Int.negSucc 368151727988, Int.negSucc 160821362046, Int.ofNat 159934155020, Int.ofNat 97595368070, Int.negSucc 115983865656, Int.negSucc 65773800249, Int.ofNat 98694921605,
    Int.ofNat 57547435405, Int.negSucc 66295472947, Int.negSucc 56314830049, Int.ofNat 14435829149, Int.ofNat 38996939011, Int.ofNat 31719406881, Int.ofNat 5060972470, Int.negSucc 22656995953,
    Int.negSucc 23109169855, Int.negSucc 9200227877, Int.ofNat 477061431, Int.ofNat 4584940958, Int.ofNat 4480925253, Int.ofNat 2747047367, Int.ofNat 1358061327, Int.ofNat 549601911,
    Int.ofNat 188238417, Int.ofNat 55427321, Int.ofNat 14218916, Int.ofNat 3012943, Int.ofNat 587302, Int.ofNat 80502, Int.ofNat 9990, Int.negSucc 174,
    Int.negSucc 423, Int.negSucc 156, Int.negSucc 57, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 12574092753039, Int.ofNat 27121960333630, Int.negSucc 32694012385824, Int.ofNat 42006715075444, Int.negSucc 54232432114670, Int.ofNat 68853441186406, Int.negSucc 83642433609733, Int.ofNat 96522470015953,
    Int.negSucc 103037804804632, Int.ofNat 99655264380184, Int.negSucc 81435220490603, Int.ofNat 47640408299348, Int.negSucc 8749597558, Int.negSucc 51378920770600, Int.ofNat 92732274050280, Int.negSucc 107682607592771,
    Int.ofNat 86567558751418, Int.negSucc 31636131257074, Int.negSucc 40953744537443, Int.ofNat 98750398929406, Int.negSucc 106179681662040, Int.ofNat 44724061362165, Int.ofNat 51701237398114, Int.negSucc 106796662557073,
    Int.ofNat 67955128344702, Int.ofNat 29326353833219, Int.negSucc 83334054568977, Int.ofNat 44255858114497, Int.ofNat 30363538701397, Int.negSucc 52336783653295, Int.ofNat 10252218871472, Int.ofNat 27973441360309,
    Int.negSucc 19605989756479, Int.negSucc 7137562656636, Int.ofNat 13978335847753, Int.negSucc 1449914240633, Int.negSucc 7120805524714, Int.ofNat 2677871510951, Int.ofNat 3033381162695, Int.negSucc 1730011775917,
    Int.negSucc 1208229583647, Int.ofNat 807605595445, Int.ofNat 512457485646, Int.negSucc 300932041164, Int.negSucc 252176631789, Int.ofNat 78534283498, Int.ofNat 128679309286, Int.ofNat 5276482886,
    Int.negSucc 43665909911, Int.negSucc 23915021578, Int.negSucc 20796897476, Int.ofNat 4126059741, Int.ofNat 46925488172, Int.ofNat 31153151459, Int.negSucc 14257154677, Int.negSucc 26634301414,
    Int.negSucc 16953551555, Int.negSucc 5370318159, Int.ofNat 3124535684, Int.ofNat 5217742672, Int.ofNat 3833952646, Int.ofNat 2161746223, Int.ofNat 958170343, Int.ofNat 355076968,
    Int.ofNat 112588304, Int.ofNat 30658605, Int.ofNat 6949951, Int.ofNat 1432590, Int.ofNat 212970, Int.ofNat 30217, Int.ofNat 902, Int.negSucc 640,
    Int.negSucc 310, Int.negSucc 121, Int.negSucc 26, Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 62995443525527, Int.negSucc 124811821601050, Int.ofNat 122988358534651, Int.negSucc 117779584377233, Int.ofNat 109954639360614, Int.negSucc 95991405753549, Int.ofNat 76262603986575, Int.negSucc 47650860017248,
    Int.ofNat 11872612312318, Int.ofNat 30885934374187, Int.negSucc 74589946957404, Int.ofNat 112524324040879, Int.negSucc 133975364073912, Int.ofNat 128994753349738, Int.negSucc 92686371267739, Int.ofNat 27657500854142,
    Int.ofNat 48255638380825, Int.negSucc 110868817404794, Int.ofNat 129518730243562, Int.negSucc 89405630908992, Int.ofNat 888430955985, Int.ofNat 89331078237222, Int.negSucc 118414914797013, Int.ofNat 60940876077301,
    Int.ofNat 40293561947350, Int.negSucc 93731221071028, Int.ofNat 54082983004468, Int.ofNat 27153051337248, Int.negSucc 61947934967783, Int.ofNat 22972139495635, Int.ofNat 27633562589177, Int.negSucc 29836709330446,
    Int.negSucc 1482739235514, Int.ofNat 18999994434401, Int.negSucc 7188425899454, Int.negSucc 9079837663518, Int.ofNat 6706946355787, Int.ofNat 3787394371746, Int.negSucc 4117368479848, Int.negSucc 1523324067018,
    Int.ofNat 2067516583533, Int.ofNat 633068996935, Int.negSucc 904973728799, Int.negSucc 267767339729, Int.ofNat 351580552991, Int.ofNat 89715251720, Int.negSucc 123660519154, Int.ofNat 10227600010,
    Int.ofNat 50396326991, Int.negSucc 57316434171, Int.negSucc 44905959118, Int.ofNat 49761001124, Int.ofNat 51998855897, Int.ofNat 1694762844, Int.negSucc 21209488772, Int.negSucc 23570981432,
    Int.negSucc 13749155408, Int.negSucc 356524428, Int.ofNat 5010359376, Int.ofNat 4843367939, Int.ofNat 3209829105, Int.ofNat 1569062361, Int.ofNat 633129584, Int.ofNat 216561677,
    Int.ofNat 62653857, Int.ofNat 15199250, Int.ofNat 3304722, Int.ofNat 527877, Int.ofNat 82048, Int.ofNat 4710, Int.negSucc 719, Int.negSucc 578,
    Int.negSucc 246, Int.negSucc 57, Int.negSucc 19, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 19756687399526, Int.negSucc 42046842945046, Int.ofNat 50062952122982, Int.negSucc 62822394775369, Int.ofNat 80054203750298, Int.negSucc 100294799013546, Int.ofNat 121542097280509, Int.negSucc 140783118524737,
    Int.ofNat 153315523023995, Int.negSucc 154681633303379, Int.ofNat 138799118967111, Int.negSucc 103519906843716, Int.ofNat 47759992833341, Int.ofNat 20185985654281, Int.negSucc 88317939976851, Int.ofNat 135734433528288,
    Int.negSucc 144618953625290, Int.ofNat 104016642290296, Int.negSucc 22290430530237, Int.negSucc 69421690388465, Int.ofNat 127114583797083, Int.negSucc 112611028907121, Int.ofNat 30411166151263, Int.ofNat 66547814480970,
    Int.negSucc 104324121066682, Int.ofNat 54168671550599, Int.ofNat 31527978326898, Int.negSucc 70783477493214, Int.ofNat 33763950836903, Int.ofNat 25292755091149, Int.negSucc 38858741113252, Int.ofNat 7181071638357,
    Int.ofNat 20303662416711, Int.negSucc 13932048984795, Int.negSucc 6706916750186, Int.ofNat 9926965040762, Int.ofNat 1457067612713, Int.negSucc 5341730571947, Int.negSucc 181350476635, Int.ofNat 2552261958620,
    Int.negSucc 9028320023, Int.negSucc 1143877294598, Int.ofNat 44050700766, Int.ofNat 488996123118, Int.negSucc 79815867595, Int.negSucc 209186308591, Int.ofNat 101688771432, Int.ofNat 105727838209,
    Int.negSucc 89104072957, Int.negSucc 74206415997, Int.ofNat 39075765685, Int.ofNat 51972794845, Int.ofNat 21440143741, Int.negSucc 3822369305, Int.negSucc 26302877960, Int.negSucc 23234580013,
    Int.negSucc 6007745693, Int.ofNat 3125995811, Int.ofNat 5393143841, Int.ofNat 4423920602, Int.ofNat 2409212704, Int.ofNat 1067769552, Int.ofNat 394754012, Int.ofNat 121501114,
    Int.ofNat 31566204, Int.ofNat 7229029, Int.ofNat 1234578, Int.ofNat 205721, Int.ofNat 15540, Int.negSucc 141, Int.negSucc 1007, Int.negSucc 466,
    Int.negSucc 119, Int.negSucc 43, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 82658093895081, Int.ofNat 164681933837493, Int.negSucc 162723366300970, Int.ofNat 158353547544908, Int.negSucc 150462709773570, Int.ofNat 137028861345387, Int.negSucc 116448477387970, Int.ofNat 86784175517896,
    Int.negSucc 47698034768319, Int.negSucc 113089646227, Int.ofNat 52524521838668, Int.negSucc 103018175330444, Int.ofNat 141216370383971, Int.negSucc 156259176039070, Int.ofNat 138501359050986, Int.negSucc 85951416329729,
    Int.ofNat 7488643811455, Int.ofNat 74465229237829, Int.negSucc 129127564464214, Int.ofNat 129691875197066, Int.negSucc 69450021996487, Int.negSucc 24299514251009, Int.ofNat 98633909216589, Int.negSucc 103919954156107,
    Int.ofNat 37013710077127, Int.ofNat 47370233589520, Int.negSucc 79108025392171, Int.ofNat 37075138092139, Int.ofNat 26994928479634, Int.negSucc 47550431513647, Int.ofNat 15832910662893, Int.ofNat 20911781463171,
    Int.negSucc 21712697137678, Int.negSucc 1446076306277, Int.ofNat 12498491118122, Int.negSucc 4000263557991, Int.negSucc 4811001122591, Int.ofNat 3253386254843, Int.ofNat 1420095524923, Int.negSucc 1717209417718,
    Int.negSucc 371236492372, Int.ofNat 808306881461, Int.ofNat 115803229401, Int.negSucc 407797989346, Int.negSucc 61963013512, Int.ofNat 226349245792, Int.ofNat 51817079953, Int.negSucc 111304148700,
    Int.negSucc 44306342719, Int.ofNat 17596966967, Int.ofNat 19420453440, Int.ofNat 39734324078, Int.ofNat 24331881997, Int.negSucc 23084682888, Int.negSucc 30926460058, Int.negSucc 13247574878,
    Int.negSucc 1151076481, Int.ofNat 4975455926, Int.ofNat 5609668518, Int.ofNat 3458150542, Int.ofNat 1704071232, Int.ofNat 682345074, Int.ofNat 223835699, Int.ofNat 62341471,
    Int.ofNat 15024721, Int.ofNat 2736304, Int.ofNat 483171, Int.ofNat 42807, Int.ofNat 2370, Int.negSucc 1633, Int.negSucc 828, Int.negSucc 236,
    Int.negSucc 91, Int.negSucc 15, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7581330990776, Int.ofNat 17940235225061, Int.negSucc 26069098078092, Int.ofNat 39488333837444, Int.negSucc 57703049610195, Int.ofNat 79704528081094, Int.negSucc 104045520726312, Int.ofNat 127620689554475,
    Int.negSucc 147286589145903, Int.ofNat 157320461397439, Int.negSucc 153719609518064, Int.ofNat 130663167830860, Int.negSucc 88068059591393, Int.ofNat 27227485679893, Int.ofNat 40721806582644, Int.negSucc 101536322408224,
    Int.ofNat 135361800273540, Int.negSucc 127277900794861, Int.ofNat 74810091020319, Int.ofNat 7016545825180, Int.negSucc 81980618024406, Int.ofNat 113407427694821, Int.negSucc 79858695551313, Int.ofNat 1404155900856,
    Int.ofNat 68353969488273, Int.negSucc 80347812885012, Int.ofNat 28283846548030, Int.ofNat 35410026401616, Int.negSucc 53613179445312, Int.ofNat 19543308604242, Int.ofNat 23425257698203, Int.negSucc 29070649298407,
    Int.ofNat 3117401208999, Int.ofNat 15297336940091, Int.negSucc 10327276874681, Int.negSucc 3430085680343, Int.ofNat 7790841720031, Int.negSucc 1075210767074, Int.negSucc 4111011026395, Int.ofNat 1529012631636,
    Int.ofNat 1858233558195, Int.negSucc 940963801759, Int.negSucc 805591314404, Int.ofNat 434241846643, Int.ofNat 339126030602, Int.negSucc 167626006547, Int.negSucc 108662319490, Int.ofNat 62404412204,
    Int.negSucc 13988033559, Int.negSucc 43390166252, Int.ofNat 53202209890, Int.ofNat 55801535766, Int.negSucc 13824141396, Int.negSucc 32699725154, Int.negSucc 20649635306, Int.negSucc 8264176336,
    Int.ofNat 3069940821, Int.ofNat 6434098490, Int.ofNat 4617010361, Int.ofNat 2574484934, Int.ofNat 1118999146, Int.ofNat 392146569, Int.ofNat 117223963, Int.ofNat 29714949,
    Int.ofNat 5763715, Int.ofNat 1071557, Int.ofNat 105865, Int.ofNat 9623, Int.negSucc 2447, Int.negSucc 1378, Int.negSucc 441, Int.negSucc 182,
    Int.negSucc 31, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75997121846515, Int.negSucc 152492047020653, Int.ofNat 151196948135950, Int.negSucc 149950787642335, Int.ofNat 144974368567527, Int.negSucc 137348437563712, Int.ofNat 122618861762048, Int.negSucc 101758218540912,
    Int.ofNat 70999951883775, Int.negSucc 32890915766623, Int.negSucc 12772361723279, Int.ofNat 59546605315280, Int.negSucc 101337034163120, Int.ofNat 128267837722283, Int.negSucc 130867296829316, Int.ofNat 104776439557423,
    Int.negSucc 50054480167064, Int.negSucc 18074868914643, Int.ofNat 80435960624153, Int.negSucc 109505709685696, Int.ofNat 91343126874560, Int.negSucc 31178741474578, Int.negSucc 41543957774314, Int.ofNat 82207816355403,
    Int.negSucc 67652880246333, Int.ofNat 8391096189998, Int.ofNat 47011783316295, Int.negSucc 54012107479045, Int.ofNat 15768776144798, Int.ofNat 27501726464759, Int.negSucc 33449054372074, Int.ofNat 4809724809885,
    Int.ofNat 18204108675652, Int.negSucc 14906924643402, Int.negSucc 2433670357657, Int.ofNat 11533566230032, Int.negSucc 3742142109224, Int.negSucc 6116267953000, Int.ofNat 3873982885266, Int.ofNat 2657613577746,
    Int.negSucc 2386257193693, Int.negSucc 1023013286746, Int.ofNat 1165953290770, Int.ofNat 333975631117, Int.negSucc 502133553687, Int.negSucc 45468566901, Int.ofNat 214000147207, Int.negSucc 62770165978,
    Int.negSucc 113037116089, Int.ofNat 63032366197, Int.ofNat 76763203286, Int.negSucc 921514245, Int.negSucc 24079813936, Int.negSucc 26221290300, Int.negSucc 18085843808, Int.negSucc 663021456,
    Int.ofNat 6431416941, Int.ofNat 5684058532, Int.ofNat 3683118342, Int.ofNat 1741629207, Int.ofNat 654003146, Int.ofNat 210105518, Int.ofNat 55994040, Int.ofNat 11560907,
    Int.ofNat 2254691, Int.ofNat 242126, Int.ofNat 27302, Int.negSucc 3347, Int.negSucc 2141, Int.negSucc 777, Int.negSucc 345, Int.negSucc 66,
    Int.negSucc 24, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3686818066836, Int.ofNat 5017843110632, Int.ofNat 1073488422288, Int.negSucc 11757534148655, Int.ofNat 26041444863581, Int.negSucc 44040153454031, Int.ofNat 64378691950581, Int.negSucc 85399219526002,
    Int.ofNat 104825423902742, Int.negSucc 118464633842078, Int.ofNat 123493167411363, Int.negSucc 114379926241071, Int.ofNat 90665270321530, Int.negSucc 50324288833694, Int.ofNat 546178921665, Int.ofNat 51410297696286,
    Int.negSucc 90167248089183, Int.ofNat 103483127089233, Int.negSucc 83315187320349, Int.ofNat 32950041261114, Int.ofNat 27580268449274, Int.negSucc 73050763884872, Int.ofNat 77541520644061, Int.negSucc 39481091807355,
    Int.negSucc 17703333985427, Int.ofNat 55936969639097, Int.negSucc 47577493457156, Int.ofNat 5695421967985, Int.ofNat 31993714101361, Int.negSucc 33739073719150, Int.ofNat 3885793647329, Int.ofNat 20341990347841,
    Int.negSucc 17077920803518, Int.negSucc 2036424915987, Int.ofNat 13289807651223, Int.negSucc 5628352715413, Int.negSucc 6644916240625, Int.ofNat 5668713655074, Int.ofNat 2511643261077, Int.negSucc 3536287135089,
    Int.negSucc 708215063843, Int.ofNat 1756976575851, Int.ofNat 62649448252, Int.negSucc 764708669586, Int.ofNat 128954070143, Int.ofNat 318904493371, Int.negSucc 142486644272, Int.negSucc 145433297245,
    Int.ofNat 74276704407, Int.ofNat 69646612420, Int.ofNat 11755407299, Int.negSucc 1638142967, Int.negSucc 28149529375, Int.negSucc 29663131997, Int.negSucc 6147627463, Int.ofNat 5045510511,
    Int.ofNat 6350146947, Int.ofNat 4990771157, Int.ofNat 2573138319, Int.ofNat 1039364150, Int.ofNat 359355422, Int.ofNat 100648626, Int.ofNat 22114520, Int.ofNat 4514452,
    Int.ofNat 519726, Int.ofNat 66214, Int.negSucc 4080, Int.negSucc 3109, Int.negSucc 1293, Int.negSucc 613, Int.negSucc 132, Int.negSucc 50,
    Int.negSucc 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 53630974258681, Int.ofNat 107616759729225, Int.negSucc 107503413527412, Int.ofNat 107468346556135, Int.negSucc 105664042279245, Int.ofNat 102092685856427, Int.negSucc 94367644688489, Int.ofNat 82311267110890,
    Int.negSucc 63729745872380, Int.ofNat 39335368103036, Int.negSucc 8845263191962, Int.negSucc 24398319488245, Int.ofNat 56820980660550, Int.negSucc 81887198696082, Int.ofNat 93183775272977, Int.negSucc 85454045956542,
    Int.ofNat 56952230375933, Int.negSucc 13336559884150, Int.negSucc 34136157082972, Int.ofNat 67979868872569, Int.negSucc 74244943926578, Int.ofNat 47900146077298, Int.negSucc 651461081055, Int.negSucc 42341462016046,
    Int.ofNat 56433301622775, Int.negSucc 33121600725275, Int.negSucc 8566200981510, Int.ofNat 36451809321222, Int.negSucc 30481070173948, Int.ofNat 550641908209, Int.ofNat 21841276417212, Int.negSucc 17922177224846,
    Int.negSucc 1847198142700, Int.ofNat 13738101412243, Int.negSucc 6879209420387, Int.negSucc 5578362315886, Int.ofNat 6517530644423, Int.ofNat 1028389486872, Int.negSucc 3804394057301, Int.ofNat 425927993515,
    Int.ofNat 1746347920342, Int.negSucc 606764190297, Int.negSucc 686602929886, Int.ofNat 457280319703, Int.ofNat 246032485684, Int.negSucc 263515189828, Int.negSucc 86100651335, Int.ofNat 90862150325,
    Int.ofNat 18090448909, Int.ofNat 21496153941, Int.ofNat 35494511771, Int.negSucc 25862334983, Int.negSucc 41110063545, Int.negSucc 12693996760, Int.ofNat 1705969769, Int.ofNat 6226007021,
    Int.ofNat 6406811892, Int.ofNat 3608702786, Int.ofNat 1575689097, Int.ofNat 587167052, Int.ofNat 172762142, Int.ofNat 40390789, Int.ofNat 8618204, Int.ofNat 1055459,
    Int.ofNat 145738, Int.negSucc 4163, Int.negSucc 4221, Int.negSucc 2028, Int.negSucc 1024, Int.negSucc 249, Int.negSucc 102, Int.negSucc 10,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5436308401114, Int.negSucc 9645572292092, Int.ofNat 5694373840356, Int.ofNat 735979795647, Int.negSucc 9788989852568, Int.ofNat 21098429746811, Int.negSucc 34227935059185, Int.ofNat 48310240464546,
    Int.negSucc 61715765433784, Int.ofNat 72777997145197, Int.negSucc 78500977368162, Int.ofNat 77033101693178, Int.negSucc 65448068805248, Int.ofNat 44169169139606, Int.negSucc 13909776301757, Int.negSucc 19495469584943,
    Int.ofNat 49204911503905, Int.negSucc 65981944475312, Int.ofNat 62781906727230, Int.negSucc 39100079020849, Int.ofNat 1035588919236, Int.ofNat 34890467598770, Int.negSucc 52936562628964, Int.ofNat 42739992231124,
    Int.negSucc 9839629771659, Int.negSucc 24198668249361, Int.ofNat 38334187048383, Int.negSucc 23140882113573, Int.negSucc 6319775124302, Int.ofNat 23674073730066, Int.negSucc 17643574121329, Int.negSucc 2430336456217,
    Int.ofNat 14643284049495, Int.negSucc 8106436381373, Int.negSucc 4182333786372, Int.ofNat 7027881698599, Int.negSucc 1434177866336, Int.negSucc 3257747301171, Int.ofNat 2399724072443, Int.ofNat 915366026438,
    Int.negSucc 1722843446317, Int.negSucc 53454049735, Int.ofNat 950036894310, Int.negSucc 126010861182, Int.negSucc 420981444814, Int.ofNat 112426339540, Int.ofNat 109012382673, Int.negSucc 87550575921,
    Int.ofNat 29884960435, Int.ofNat 84625583068, Int.negSucc 21003357109, Int.negSucc 49738480772, Int.negSucc 18930712642, Int.negSucc 4077479183, Int.ofNat 4905362664, Int.ofNat 7793955168,
    Int.ofNat 4803087347, Int.ofNat 2281261795, Int.ofNat 917586712, Int.ofNat 283486026, Int.ofNat 70511720, Int.ofNat 15707994, Int.ofNat 2037273, Int.ofNat 298707,
    Int.negSucc 2800, Int.negSucc 5386, Int.negSucc 2999, Int.negSucc 1605, Int.negSucc 445, Int.negSucc 195, Int.negSucc 21, Int.negSucc 7,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30876891249145, Int.negSucc 61265500883280, Int.ofNat 62061682363221, Int.negSucc 61496453010266, Int.ofNat 61585846599049, Int.negSucc 59193059686730, Int.ofNat 56235246203167, Int.negSucc 49228388513507,
    Int.ofNat 40267800701479, Int.negSucc 26271512070451, Int.ofNat 10041805517723, Int.ofNat 9593420810866, Int.negSucc 28693093734701, Int.ofNat 45123080107844, Int.negSucc 54872411054239, Int.ofNat 53633154230297,
    Int.negSucc 41476059093928, Int.ofNat 17180148525511, Int.ofNat 10588566475561, Int.negSucc 35904073878286, Int.ofNat 46960094524142, Int.negSucc 38786570379087, Int.ofNat 14799076128625, Int.ofNat 16086295726652,
    Int.negSucc 34351184104434, Int.ofNat 31931044809126, Int.negSucc 10141710715580, Int.negSucc 16104318405991, Int.ofNat 24931430083158, Int.negSucc 14207899388348, Int.negSucc 5302933796076, Int.ofNat 16573067851816,
    Int.negSucc 8928364236511, Int.negSucc 4315019123212, Int.ofNat 8115180227416, Int.negSucc 3699275493033, Int.negSucc 2718265510605, Int.ofNat 4829796393525, Int.negSucc 450118372754, Int.negSucc 3207630150857,
    Int.ofNat 1137142795612, Int.ofNat 1580653148077, Int.negSucc 847360656400, Int.negSucc 593113433992, Int.ofNat 472381728576, Int.ofNat 114599917046, Int.negSucc 246589190911, Int.ofNat 44460104565,
    Int.ofNat 139641432835, Int.negSucc 17782344212, Int.negSucc 52476550365, Int.negSucc 22943799589, Int.negSucc 12623254529, Int.ofNat 2054757844, Int.ofNat 8989070108, Int.ofNat 6063903184,
    Int.ofNat 3158014244, Int.ofNat 1373092353, Int.ofNat 445172015, Int.ofNat 117769154, Int.ofNat 27363890, Int.ofNat 3747926, Int.ofNat 577531, Int.ofNat 1220,
    Int.negSucc 6539, Int.negSucc 4185, Int.negSucc 2352, Int.negSucc 756, Int.negSucc 356, Int.negSucc 42, Int.negSucc 15, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2210098583418, Int.ofNat 4309408813015, Int.negSucc 1807550868675, Int.negSucc 1006517277829, Int.ofNat 6015412459388, Int.negSucc 11479276803554, Int.ofNat 18426079720872, Int.negSucc 25645984560514,
    Int.ofNat 32594049153329, Int.negSucc 38841413051490, Int.ofNat 41755553560302, Int.negSucc 42233947680628, Int.ofNat 36057025063331, Int.negSucc 26460397823712, Int.ofNat 9902421104050, Int.ofNat 7320152121024,
    Int.negSucc 25080698786190, Int.ofNat 36249920178468, Int.negSucc 37372155141865, Int.ofNat 27790248563931, Int.negSucc 6828943816495, Int.negSucc 14267791820347, Int.ofNat 30328132067549, Int.negSucc 30520689716935,
    Int.ofNat 14800234393511, Int.ofNat 6304434490287, Int.negSucc 23451401532314, Int.ofNat 21957213703637, Int.negSucc 5858944930908, Int.negSucc 10552360962272, Int.ofNat 17567060340117, Int.negSucc 7690439724778,
    Int.negSucc 6797994910788, Int.ofNat 9768026138618, Int.negSucc 4298805621957, Int.negSucc 3172051163958, Int.ofNat 6950990178605, Int.negSucc 1597802535776, Int.negSucc 4843243784995, Int.ofNat 2590769819336,
    Int.ofNat 2301053504039, Int.negSucc 1848809191047, Int.negSucc 755958911050, Int.ofNat 978299093029, Int.ofNat 89031987510, Int.negSucc 448003871833, Int.ofNat 77019297648, Int.ofNat 192596029827,
    Int.negSucc 22267036397, Int.negSucc 46556236603, Int.negSucc 22638314594, Int.negSucc 24006232299, Int.negSucc 2492491639, Int.ofNat 9837648704, Int.ofNat 7255706512, Int.ofNat 4185881452,
    Int.ofNat 1970017729, Int.ofNat 669758222, Int.ofNat 188360059, Int.ofNat 45601142, Int.ofNat 6582638, Int.ofNat 1060614, Int.ofNat 9690, Int.negSucc 7767,
    Int.negSucc 5526, Int.negSucc 3207, Int.negSucc 1216, Int.negSucc 614, Int.negSucc 83, Int.negSucc 32, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14937396136628, Int.ofNat 28995480288021, Int.negSucc 29933772658224, Int.ofNat 28887410594086, Int.negSucc 29470396525258, Int.ofNat 27427488533510, Int.negSucc 26613323665927, Int.ofNat 22316579084798,
    Int.negSucc 18724326767420, Int.ofNat 11165266747024, Int.negSucc 4073571567288, Int.negSucc 5993957199054, Int.ofNat 14829025034154, Int.negSucc 23130677088750, Int.ofNat 28239123257915, Int.negSucc 27669980899560,
    Int.ofNat 22717205059297, Int.negSucc 10014056423044, Int.negSucc 3497789291381, Int.ofNat 18248547658854, Int.negSucc 25635964658149, Int.ofNat 23530790219721, Int.negSucc 12751970512786, Int.negSucc 5477496410344,
    Int.ofNat 18033168029630, Int.negSucc 21697908790423, Int.ofNat 12348995772103, Int.ofNat 5121366666018, Int.negSucc 15092359409897, Int.ofNat 14694472605445, Int.negSucc 3220198808346, Int.negSucc 10321060930169,
    Int.ofNat 10612849127094, Int.negSucc 2419548864188, Int.negSucc 4871972733963, Int.ofNat 7857484211396, Int.negSucc 1710869031354, Int.negSucc 6282677213504, Int.ofNat 3781100243091, Int.ofNat 3054769157817,
    Int.negSucc 2932041542468, Int.negSucc 905480999872, Int.ofNat 1573911363685, Int.ofNat 22836403712, Int.negSucc 673821843538, Int.ofNat 138174635573, Int.ofNat 236425256025, Int.negSucc 40552404205,
    Int.negSucc 30362453690, Int.negSucc 16258880882, Int.negSucc 38012150331, Int.negSucc 8668040434, Int.ofNat 10233372765, Int.ofNat 8217778002, Int.ofNat 5320914688, Int.ofNat 2713619812,
    Int.ofNat 966491118, Int.ofNat 288745581, Int.ofNat 72755213, Int.ofNat 11049711, Int.ofNat 1856980, Int.ofNat 25208, Int.negSucc 9449, Int.negSucc 6942,
    Int.negSucc 4037, Int.negSucc 1852, Int.negSucc 1006, Int.negSucc 154, Int.negSucc 63, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 538938440263, Int.ofNat 696127535307, Int.negSucc 2182128729417, Int.ofNat 2984842475786, Int.negSucc 5451079445292, Int.ofNat 7435051513360, Int.negSucc 10520635966527, Int.ofNat 13323882976644,
    Int.negSucc 16069214026621, Int.ofNat 18562818380140, Int.negSucc 19152815694248, Int.ofNat 19321258088962, Int.negSucc 15611588770826, Int.ofNat 11556213193156, Int.negSucc 3167366270884, Int.negSucc 4292516056919,
    Int.ofNat 13031119534598, Int.negSucc 18194951759332, Int.ofNat 18830173743743, Int.negSucc 14817283684149, Int.ofNat 4040595450124, Int.ofNat 6274293458745, Int.negSucc 16025600099967, Int.ofNat 17612737426677,
    Int.negSucc 10421660866275, Int.negSucc 501411710425, Int.ofNat 12692802947009, Int.negSucc 14719827564162, Int.ofNat 7339108173499, Int.ofNat 3157478129182, Int.negSucc 12124655272376, Int.ofNat 8991137285612,
    Int.ofNat 1346535031753, Int.negSucc 6914291788251, Int.ofNat 6932100148513, Int.negSucc 458699605083, Int.negSucc 7102559616290, Int.ofNat 4168695622390, Int.ofNat 3764931699496, Int.negSucc 3812145854428,
    Int.negSucc 1066635712569, Int.ofNat 2168589235307, Int.negSucc 70816036106, Int.negSucc 903614421795, Int.ofNat 230081327205, Int.ofNat 267770548051, Int.negSucc 76266971360, Int.negSucc 4239985167,
    Int.negSucc 2936414365, Int.negSucc 54113623084, Int.negSucc 16151489771, Int.ofNat 10150211192, Int.ofNat 8794481766, Int.ofNat 6498737758, Int.ofNat 3593974162, Int.ofNat 1339308628,
    Int.ofNat 424602705, Int.ofNat 111217463, Int.ofNat 17740863, Int.ofNat 3105892, Int.ofNat 51473, Int.negSucc 12374, Int.negSucc 8401, Int.negSucc 4637,
    Int.negSucc 2664, Int.negSucc 1561, Int.negSucc 275, Int.negSucc 120, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6065837418994, Int.negSucc 11417122165979, Int.ofNat 12035169427722, Int.negSucc 11104603342686, Int.ofNat 11498763206335, Int.negSucc 10015959329467, Int.ofNat 9815686171454, Int.negSucc 7329156286047,
    Int.ofNat 6036888101382, Int.negSucc 2283457058518, Int.negSucc 340415230497, Int.ofNat 4828791953220, Int.negSucc 8073769646686, Int.ofNat 11332242112025, Int.negSucc 13057328287238, Int.ofNat 12094375522165,
    Int.negSucc 9790563262342, Int.ofNat 3421360083800, Int.ofNat 2385577918755, Int.negSucc 9503926040137, Int.ofNat 12812417128247, Int.negSucc 11848230098221, Int.ofNat 7036799778780, Int.ofNat 2494708614083,
    Int.negSucc 9080440898608, Int.ofNat 12284081245945, Int.negSucc 8473099532857, Int.negSucc 1308548835200, Int.ofNat 7938027636660, Int.negSucc 10191138551147, Int.ofNat 4676029277406, Int.ofNat 5128391391614,
    Int.negSucc 7777099018494, Int.ofNat 4271336011160, Int.ofNat 1691493866327, Int.negSucc 6932394246655, Int.ofNat 3479774340553, Int.ofNat 4307137996043, Int.negSucc 4207637165686, Int.negSucc 1274610659520,
    Int.ofNat 2652127121410, Int.negSucc 153379440350, Int.negSucc 1117246507556, Int.ofNat 341108931399, Int.ofNat 288525793343, Int.negSucc 128323936773, Int.ofNat 29019206455, Int.ofNat 16900447508,
    Int.negSucc 71462344983, Int.negSucc 24413989255, Int.ofNat 9655127210, Int.ofNat 8872383264, Int.ofNat 7643469645, Int.ofNat 4583947030, Int.ofNat 1784427712, Int.ofNat 599448268,
    Int.ofNat 163012171, Int.ofNat 27259908, Int.ofNat 4967595, Int.ofNat 93522, Int.negSucc 17716, Int.negSucc 10004, Int.negSucc 4764, Int.negSucc 3604,
    Int.negSucc 2289, Int.negSucc 470, Int.negSucc 217, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1377407516773, Int.negSucc 2408047571111, Int.ofNat 3139915167459, Int.negSucc 3223833055990, Int.ofNat 4245921290161, Int.negSucc 4750308448628, Int.ofNat 5847562758024, Int.negSucc 6619229494816,
    Int.ofNat 7342564154518, Int.negSucc 7957845589632, Int.ofNat 7582182066495, Int.negSucc 7330277698603, Int.ofNat 5132284238714, Int.negSucc 3396458083286, Int.negSucc 501704011963, Int.ofNat 3313082519243,
    Int.negSucc 6882067605206, Int.ofNat 8583482180413, Int.negSucc 8302643917893, Int.ofNat 6315290572732, Int.negSucc 1014340392324, Int.negSucc 3472025101052, Int.ofNat 8165565636892, Int.negSucc 8917318641455,
    Int.ofNat 5428454883087, Int.negSucc 251121325091, Int.negSucc 6561084205691, Int.ofNat 8276789706122, Int.negSucc 5078350085971, Int.negSucc 505649337065, Int.ofNat 6894896555175, Int.negSucc 6481190926219,
    Int.ofNat 798339224318, Int.ofNat 3678322327654, Int.negSucc 5647371200623, Int.ofNat 1888184194737, Int.ofNat 4510352168866, Int.negSucc 3950291516212, Int.negSucc 1535764858371, Int.ofNat 2917089869638,
    Int.negSucc 174942356995, Int.negSucc 1294635816336, Int.ofNat 446192188527, Int.ofNat 305029906663, Int.negSucc 189948649317, Int.ofNat 64284772910, Int.ofNat 41386291058, Int.negSucc 88903059313,
    Int.negSucc 32809731381, Int.ofNat 8895336327, Int.ofNat 8414563931, Int.ofNat 8680382205, Int.ofNat 5640114563, Int.ofNat 2288777993, Int.ofNat 813148166, Int.ofNat 229251473,
    Int.ofNat 40106152, Int.ofNat 7602000, Int.ofNat 157693, Int.negSucc 26819, Int.negSucc 12081, Int.negSucc 4217, Int.negSucc 4567, Int.negSucc 3163,
    Int.negSucc 771, Int.negSucc 377, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1968862587273, Int.ofNat 3520358117030, Int.negSucc 3820985935796, Int.ofNat 3235143761321, Int.negSucc 3393034333225, Int.ofNat 2527762317309, Int.negSucc 2443367426592, Int.ofNat 1183174366427,
    Int.negSucc 731611626514, Int.negSucc 915627177684, Int.ofNat 1750179916304, Int.negSucc 3440583760141, Int.ofNat 4347394051147, Int.negSucc 5234409667500, Int.ofNat 5461335187869, Int.negSucc 4467505574567,
    Int.ofNat 3242274829165, Int.negSucc 198593197522, Int.negSucc 2090673913660, Int.ofNat 5012194006871, Int.negSucc 6044240884328, Int.ofNat 5207536044358, Int.negSucc 2932684560846, Int.negSucc 1663162935852,
    Int.ofNat 4605055020090, Int.negSucc 6250606460123, Int.ofNat 4557292552389, Int.ofNat 380799452327, Int.negSucc 3928563433069, Int.ofNat 5824951892807, Int.negSucc 3416824406276, Int.negSucc 2129217176640,
    Int.ofNat 4479518072632, Int.negSucc 3517959324722, Int.negSucc 27374339120, Int.ofNat 4220016591408, Int.negSucc 3068591207329, Int.negSucc 1797629103742, Int.ofNat 2887021370554, Int.negSucc 100149494417,
    Int.negSucc 1414153042407, Int.ofNat 514200673467, Int.ofNat 324857141018, Int.negSucc 249676289631, Int.ofNat 94946190944, Int.ofNat 67420813928, Int.negSucc 105029948800, Int.negSucc 40684527299,
    Int.ofNat 8063090060, Int.ofNat 7481506101, Int.ofNat 9549025874, Int.ofNat 6706735690, Int.ofNat 2829830902, Int.ofNat 1060638732, Int.ofNat 309558984, Int.ofNat 56522594,
    Int.ofNat 11134648, Int.ofNat 251025, Int.negSucc 40771, Int.negSucc 15249, Int.negSucc 2934, Int.negSucc 5377, Int.negSucc 4099, Int.negSucc 1213,
    Int.negSucc 628, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1125601630289, Int.ofNat 2074586023226, Int.negSucc 2350747973728, Int.ofNat 2294502629357, Int.negSucc 2614457201464, Int.ofNat 2665713694750, Int.negSucc 2917901267474, Int.ofNat 3010159976985,
    Int.negSucc 3003720481540, Int.ofNat 2991983852945, Int.negSucc 2475977082471, Int.ofNat 2156340021388, Int.negSucc 960689194091, Int.ofNat 214811625454, Int.ofNat 1437176134816, Int.negSucc 2354055800694,
    Int.ofNat 3541381464738, Int.negSucc 3833787969907, Int.ofNat 3254218708314, Int.negSucc 2155603780898, Int.negSucc 353130983091, Int.ofNat 2158410583654, Int.negSucc 4074941510933, Int.ofNat 4155210046473,
    Int.negSucc 2372444638664, Int.negSucc 18863480996, Int.ofNat 3329610693548, Int.negSucc 4211677057495, Int.ofNat 2841011212990, Int.negSucc 109164868535, Int.negSucc 3451966835646, Int.ofNat 3746768063412,
    Int.negSucc 1173181755064, Int.negSucc 1554187943420, Int.ofNat 3401842990427, Int.negSucc 1798409602067, Int.negSucc 1957547575398, Int.ofNat 2544412574334, Int.ofNat 68449148668, Int.negSucc 1453189138519,
    Int.ofNat 519907327228, Int.ofNat 352479929608, Int.negSucc 294284269881, Int.ofNat 114426737202, Int.ofNat 91191547701, Int.negSucc 118310955464, Int.negSucc 47465784441, Int.ofNat 7349271677,
    Int.ofNat 6230383653, Int.ofNat 10213036689, Int.ofNat 7721988398, Int.ofNat 3377087234, Int.ofNat 1331235319, Int.ofNat 401598146, Int.ofNat 76335979, Int.ofNat 15613613,
    Int.ofNat 379848, Int.negSucc 59883, Int.negSucc 20361, Int.negSucc 1100, Int.negSucc 5803, Int.negSucc 4945, Int.negSucc 1833, Int.negSucc 1005,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 403291054064, Int.negSucc 590323118406, Int.ofNat 726245997837, Int.negSucc 411750278889, Int.ofNat 468091265910, Int.negSucc 29788108819, Int.negSucc 6601106179, Int.ofNat 575794782089,
    Int.negSucc 712409169216, Int.ofNat 1351775927611, Int.negSucc 1548695698849, Int.ofNat 2066747844489, Int.negSucc 2184916100733, Int.ofNat 2243093558086, Int.negSucc 2047771549896, Int.ofNat 1321850736524,
    Int.negSucc 659997265919, Int.negSucc 725195796614, Int.ofNat 1558265510673, Int.negSucc 2606269476085, Int.ofNat 2734896845098, Int.negSucc 2087916095280, Int.ofNat 940018823806, Int.ofNat 1154600214994,
    Int.negSucc 2353269858170, Int.ofNat 3022079204285, Int.negSucc 2159300024825, Int.negSucc 148124955027, Int.ofNat 1888770164934, Int.negSucc 2997300023924, Int.ofNat 1987925298991, Int.ofNat 664318351854,
    Int.negSucc 2198995199928, Int.ofNat 2210982317636, Int.negSucc 502360557643, Int.negSucc 1913442801066, Int.ofNat 1946818239658, Int.ofNat 284984452959, Int.negSucc 1393444404279, Int.ofNat 455140831535,
    Int.ofNat 385941208590, Int.negSucc 312784582843, Int.ofNat 117966084144, Int.ofNat 108914258565, Int.negSucc 127289370919, Int.negSucc 52709622143, Int.ofNat 6900849136, Int.ofNat 4890111403,
    Int.ofNat 10663671549, Int.ofNat 8625007698, Int.ofNat 3895082945, Int.ofNat 1608849618, Int.ofNat 500857780, Int.ofNat 98830333, Int.ofNat 20965991, Int.ofNat 547607,
    Int.negSucc 83298, Int.negSucc 28322, Int.ofNat 802, Int.negSucc 5594, Int.negSucc 5487, Int.negSucc 2661, Int.negSucc 1544, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 666159309638, Int.negSucc 1250974009928, Int.ofNat 1339668264882, Int.negSucc 1274944191193, Int.ofNat 1342621181583, Int.negSucc 1286642807182, Int.ofNat 1281651678527, Int.negSucc 1208534049138,
    Int.ofNat 1057095098139, Int.negSucc 925484231397, Int.ofNat 554702449032, Int.negSucc 327897196501, Int.negSucc 268234888270, Int.ofNat 568987541584, Int.negSucc 1222869868352, Int.ofNat 1446088382077,
    Int.negSucc 1757114421021, Int.ofNat 1628037519567, Int.negSucc 1159098530289, Int.ofNat 531341792794, Int.ofNat 610219785319, Int.negSucc 1310526611431, Int.ofNat 2020545097803, Int.negSucc 1858706949341,
    Int.ofNat 974990882958, Int.ofNat 165367499488, Int.negSucc 1647309110407, Int.ofNat 2040322866059, Int.negSucc 1491109542304, Int.ofNat 180140455745, Int.ofNat 1532847040299, Int.negSucc 1914063537025,
    Int.ofNat 957466212974, Int.ofNat 473121306280, Int.negSucc 1626675098405, Int.ofNat 1219023094720, Int.ofNat 478300171483, Int.negSucc 1229861110115, Int.ofNat 333458496255, Int.ofNat 416441266190,
    Int.negSucc 300037676099, Int.ofNat 104084838709, Int.ofNat 117628750905, Int.negSucc 130837110165, Int.negSucc 56103221732, Int.ofNat 6794728977, Int.ofNat 3716409538, Int.ofNat 10916081647,
    Int.ofNat 9362117606, Int.ofNat 4347389782, Int.ofNat 1873275814, Int.ofNat 600820262, Int.ofNat 122700887, Int.ofNat 26966536, Int.ofNat 752332, Int.negSucc 108939,
    Int.negSucc 39790, Int.ofNat 2059, Int.negSucc 4546, Int.negSucc 5470, Int.negSucc 3710, Int.negSucc 2280, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 63229745832, Int.negSucc 235159200579, Int.ofNat 169228981501, Int.negSucc 327108683063, Int.ofNat 297440350204, Int.negSucc 506440684920, Int.ofNat 504793261350, Int.negSucc 751028352014,
    Int.ofNat 760452619477, Int.negSucc 996647574231, Int.ofNat 981392582389, Int.negSucc 1112131239309, Int.ofNat 1013721487881, Int.negSucc 909621784140, Int.ofNat 670951688819, Int.negSucc 252161091203,
    Int.negSucc 106697993230, Int.ofNat 710712421703, Int.negSucc 993896852740, Int.ofNat 1343200244861, Int.negSucc 1217939981957, Int.ofNat 831702760585, Int.negSucc 208957155239, Int.negSucc 702318502852,
    Int.ofNat 1200374383098, Int.negSucc 1459289237838, Int.ofNat 991453071333, Int.ofNat 1492113146, Int.negSucc 874259218291, Int.ofNat 1441651552857, Int.negSucc 1064175986122, Int.negSucc 29059623771,
    Int.ofNat 934399197736, Int.negSucc 1153908670458, Int.ofNat 517870731910, Int.ofNat 584417146843, Int.negSucc 978345829380, Int.ofNat 185641864127, Int.ofNat 431380881794, Int.negSucc 258567046402,
    Int.ofNat 75170591950, Int.ofNat 115862768687, Int.negSucc 128397252185, Int.negSucc 57442369734, Int.ofNat 7033166999, Int.ofNat 2937200041, Int.ofNat 10999711523, Int.ofNat 9891107262,
    Int.ofNat 4700860639, Int.ofNat 2102467430, Int.ofNat 693564725, Int.ofNat 146125834, Int.ofNat 33231545, Int.ofNat 984589, Int.negSucc 133930, Int.negSucc 54827,
    Int.ofNat 1892, Int.negSucc 2565, Int.negSucc 4659, Int.negSucc 4972, Int.negSucc 3235, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 344345222040, Int.ofNat 627174230303, Int.negSucc 675551881236, Int.ofNat 604925577340, Int.negSucc 627048391475, Int.ofNat 544042143558, Int.negSucc 517388885905, Int.ofNat 414474047739,
    Int.negSucc 311363272383, Int.ofNat 183140055838, Int.ofNat 14803221505, Int.negSucc 158887878116, Int.ofNat 431634563296, Int.negSucc 549013279359, Int.ofNat 802975927424, Int.negSucc 808733583817,
    Int.ofNat 875284547252, Int.negSucc 678887243879, Int.ofNat 415326695215, Int.negSucc 37631694429, Int.negSucc 455736376120, Int.ofNat 752611214927, Int.negSucc 1014775788922, Int.ofNat 846326646841,
    Int.negSucc 455843200957, Int.negSucc 134786408419, Int.ofNat 758987262291, Int.negSucc 975837578884, Int.ofNat 796188182129, Int.negSucc 173986227349, Int.negSucc 553004029412, Int.ofNat 900923745890,
    Int.negSucc 624567049755, Int.negSucc 18888191688, Int.ofNat 575227050072, Int.negSucc 676573536698, Int.ofNat 47963564817, Int.ofNat 419599090697, Int.negSucc 197806294264, Int.ofNat 36910624082,
    Int.ofNat 103992233661, Int.negSucc 120137221404, Int.negSucc 56613938520, Int.ofNat 7557332376, Int.ofNat 2701919529, Int.ofNat 10946107170, Int.ofNat 10183256652, Int.ofNat 4929371939,
    Int.ofNat 2275473291, Int.ofNat 770753083, Int.ofNat 166968201, Int.ofNat 39247182, Int.ofNat 1226881, Int.negSucc 155374, Int.negSucc 72629, Int.negSucc 271,
    Int.ofNat 264, Int.negSucc 2899, Int.negSucc 6405, Int.negSucc 4411, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 142122944257, Int.ofNat 330154512970, Int.negSucc 304183763938, Int.ofNat 374438009476, Int.negSucc 360868585183, Int.ofNat 454976851441, Int.negSucc 442399856343, Int.ofNat 550325068456,
    Int.negSucc 521462782842, Int.ofNat 617403374545, Int.negSucc 548616446113, Int.ofNat 588348956722, Int.negSucc 455969787428, Int.ofNat 388579143741, Int.negSucc 188917264726, Int.negSucc 4855113045,
    Int.ofNat 221933831755, Int.negSucc 471045882648, Int.ofNat 581385236782, Int.negSucc 703760785693, Int.ofNat 565855279807, Int.negSucc 389985134343, Int.ofNat 23999892403, Int.ofNat 345350300742,
    Int.negSucc 605497455752, Int.ofNat 716808066211, Int.negSucc 486949291711, Int.ofNat 109712330634, Int.ofNat 367443702923, Int.negSucc 625920479484, Int.ofNat 561851022722, Int.negSucc 178020004425,
    Int.negSucc 317313106289, Int.ofNat 467791874830, Int.negSucc 375370114405, Int.negSucc 51170006230, Int.ofNat 376340880157, Int.negSucc 131039010666, Int.negSucc 3266238662, Int.ofNat 84186411637,
    Int.negSucc 106952288898, Int.negSucc 53605444813, Int.ofNat 8269925855, Int.ofNat 3047780635, Int.ofNat 10778142575, Int.ofNat 10223664564, Int.ofNat 5016520710, Int.ofNat 2375505850,
    Int.ofNat 824838701, Int.ofNat 183084568, Int.ofNat 44433138, Int.ofNat 1455238, Int.negSucc 171202, Int.negSucc 91479, Int.negSucc 4526, Int.ofNat 3658,
    Int.negSucc 192, Int.negSucc 7930, Int.negSucc 5784, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 180679714225, Int.negSucc 297122862994, Int.ofNat 349052666920, Int.negSucc 273298798226, Int.ofNat 307874165402, Int.negSucc 218765692679, Int.ofNat 226532562393, Int.negSucc 122712308526,
    Int.ofNat 92300222759, Int.ofNat 21878391214, Int.negSucc 96666423168, Int.ofNat 203811198309, Int.negSucc 311565733457, Int.ofNat 375131068806, Int.negSucc 474233937967, Int.ofNat 443399158495,
    Int.negSucc 465705228614, Int.ofNat 306169327924, Int.negSucc 200086298045, Int.negSucc 46285564748, Int.ofNat 236375543371, Int.negSucc 409745526870, Int.ofNat 510641911310, Int.negSucc 418443960794,
    Int.ofNat 278759493958, Int.ofNat 50088451244, Int.negSucc 283370031298, Int.ofNat 463842619211, Int.negSucc 420274832231, Int.ofNat 161609485084, Int.ofNat 99214333421, Int.negSucc 384615452767,
    Int.ofNat 310940037757, Int.negSucc 123550524522, Int.negSucc 100042797445, Int.ofNat 305608570467, Int.negSucc 71230022583, Int.negSucc 38190531377, Int.ofNat 59927729276, Int.negSucc 90307170685,
    Int.negSucc 48542946856, Int.ofNat 9057151057, Int.ofNat 3891787307, Int.ofNat 10504017820, Int.ofNat 10010867490, Int.ofNat 4957033886, Int.ofNat 2392538558, Int.ofNat 850260109,
    Int.ofNat 192682106, Int.ofNat 48232160, Int.ofNat 1643026, Int.negSucc 180692, Int.negSucc 108991, Int.negSucc 10338, Int.ofNat 7153, Int.ofNat 3261,
    Int.negSucc 9443, Int.negSucc 7293, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 115037594165, Int.negSucc 233477341259, Int.ofNat 239367913717, Int.negSucc 256465957938, Int.ofNat 264668096619, Int.negSucc 296876141639, Int.ofNat 297217396191, Int.negSucc 341200574552,
    Int.ofNat 319733392211, Int.negSucc 364925388803, Int.ofNat 305385792408, Int.negSucc 333083506340, Int.ofNat 223373192635, Int.negSucc 211773688648, Int.ofNat 57744511357, Int.ofNat 2857304013,
    Int.negSucc 159927423602, Int.ofNat 245369421639, Int.negSucc 324868741360, Int.ofNat 370752049053, Int.negSucc 292565333239, Int.ofNat 238147475449, Int.negSucc 16301000985, Int.negSucc 105432861185,
    Int.ofNat 293447983663, Int.negSucc 333968786671, Int.ofNat 268519231165, Int.negSucc 149365855837, Int.negSucc 116474243195, Int.ofNat 199994475056, Int.negSucc 292476528085, Int.ofNat 159146549153,
    Int.ofNat 46950153768, Int.negSucc 104507654604, Int.ofNat 218910083459, Int.negSucc 27351886291, Int.negSucc 62700590446, Int.ofNat 35216874715, Int.negSucc 71959595968, Int.negSucc 41735914492,
    Int.ofNat 9804239203, Int.ofNat 5050595009, Int.ofNat 10117646452, Int.ofNat 9556574287, Int.ofNat 4756911614, Int.ofNat 2324898456, Int.ofNat 844363077, Int.ofNat 194643210,
    Int.ofNat 50206985, Int.ofNat 1766181, Int.negSucc 184423, Int.negSucc 122614, Int.negSucc 16584, Int.ofNat 10188, Int.ofNat 7061, Int.negSucc 10811,
    Int.negSucc 8845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 108547269507, Int.ofNat 155741504721, Int.negSucc 209766629719, Int.ofNat 139437799964, Int.negSucc 185556552938, Int.ofNat 103727688534, Int.negSucc 138658280423, Int.ofNat 44327074739,
    Int.negSucc 62813916072, Int.negSucc 39737079107, Int.ofNat 42247475010, Int.negSucc 138755035185, Int.ofNat 161165878961, Int.negSucc 224404005735, Int.ofNat 254622197816, Int.negSucc 249220204087,
    Int.ofNat 264313624078, Int.negSucc 166931491891, Int.ofNat 146768995672, Int.ofNat 19207479617, Int.negSucc 66042961793, Int.ofNat 207512587413, Int.negSucc 232491943281, Int.ofNat 228474377202,
    Int.negSucc 188759670251, Int.ofNat 17686622761, Int.ofNat 41093574183, Int.negSucc 209016271598, Int.ofNat 178497829744, Int.negSucc 137671343234, Int.ofNat 49278700549, Int.ofNat 128904761726,
    Int.negSucc 81762887455, Int.ofNat 131198281747, Int.negSucc 2500906576, Int.negSucc 74596274549, Int.ofNat 13675631478, Int.negSucc 53647354192, Int.negSucc 33696073399, Int.ofNat 10404304708,
    Int.ofNat 6282969187, Int.ofNat 9604885055, Int.ofNat 8885706132, Int.ofNat 4432472572, Int.ofNat 2179521708, Int.ofNat 807844236, Int.ofNat 188737477, Int.ofNat 50121785,
    Int.ofNat 1808404, Int.negSucc 183670, Int.negSucc 130257, Int.negSucc 21834, Int.ofNat 12230, Int.ofNat 10659, Int.negSucc 11905, Int.negSucc 10319,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72313252355, Int.ofNat 116811848840, Int.negSucc 149637900520, Int.ofNat 130668255695, Int.negSucc 163097236409, Int.ofNat 155576618276, Int.negSucc 179804933763, Int.ofNat 184684332250,
    Int.negSucc 189936714223, Int.ofNat 205438121899, Int.negSucc 178961038590, Int.ofNat 199603455174, Int.negSucc 131099011108, Int.ofNat 148397379946, Int.negSucc 39194000315, Int.ofNat 45742691258,
    Int.ofNat 79585294839, Int.negSucc 83263485305, Int.ofNat 172716635135, Int.negSucc 174864031711, Int.ofNat 168995193446, Int.negSucc 157111851142, Int.ofNat 40460747588, Int.negSucc 24315723967,
    Int.negSucc 125723527958, Int.ofNat 111273475987, Int.negSucc 158206180808, Int.ofNat 107771534344, Int.negSucc 1418977662, Int.negSucc 8761381092, Int.ofNat 137757529142, Int.negSucc 51116418666,
    Int.ofNat 55994592242, Int.ofNat 5750076682, Int.negSucc 74614357531, Int.negSucc 2200606153, Int.negSucc 36823528253, Int.negSucc 25103559317, Int.ofNat 10764255453, Int.ofNat 7343696842,
    Int.ofNat 8953197258, Int.ofNat 8036202180, Int.ofNat 4008499100, Int.ofNat 1970822826, Int.ofNat 744616922, Int.ofNat 175666045, Int.ofNat 47987656, Int.ofNat 1764725,
    Int.negSucc 179587, Int.negSucc 130830, Int.negSucc 24771, Int.ofNat 12896, Int.ofNat 13471, Int.negSucc 12610, Int.negSucc 11582, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 72095952875, Int.negSucc 98389225573, Int.ofNat 141288645140, Int.negSucc 89143895260, Int.ofNat 131269065826, Int.negSucc 68920168261, Int.ofNat 110574707956, Int.negSucc 35299448429,
    Int.ofNat 74776676289, Int.ofNat 12422324556, Int.ofNat 21551316538, Int.ofNat 69380438860, Int.negSucc 44583619206, Int.ofNat 121044837630, Int.negSucc 107479765078, Int.ofNat 142756576233,
    Int.negSucc 139540145577, Int.ofNat 109204720443, Int.negSucc 113980671620, Int.ofNat 17204219093, Int.negSucc 30403169316, Int.negSucc 89837983621, Int.ofNat 64326689772, Int.negSucc 129870975124,
    Int.ofNat 96963382390, Int.negSucc 52502022395, Int.ofNat 42421372577, Int.ofNat 74274176268, Int.negSucc 26508225995, Int.ofNat 101963259317, Int.negSucc 26437152613, Int.ofNat 1751406768,
    Int.ofNat 3263931064, Int.negSucc 65619490638, Int.negSucc 11435981085, Int.negSucc 22495951263, Int.negSucc 16715387220, Int.ofNat 10811867269, Int.ofNat 8035067059, Int.ofNat 8161361996,
    Int.ofNat 7057651854, Int.ofNat 3515662451, Int.ofNat 1718421428, Int.ofNat 661134652, Int.ofNat 156926493, Int.ofNat 44060299, Int.ofNat 1642356, Int.negSucc 172599,
    Int.negSucc 124507, Int.negSucc 24621, Int.ofNat 12054, Int.ofNat 15004, Int.negSucc 12846, Int.negSucc 12509, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37958233477, Int.negSucc 25585367259, Int.ofNat 79167380673, Int.negSucc 34258576708, Int.ofNat 88113037424, Int.negSucc 50732280847, Int.ofNat 100054647197, Int.negSucc 72539843037,
    Int.ofNat 109781179412, Int.negSucc 94489126318, Int.ofNat 109327447318, Int.negSucc 107966319979, Int.ofNat 89438074551, Int.negSucc 102224852377, Int.ofNat 44260152695, Int.negSucc 69364377282,
    Int.negSucc 20685882550, Int.negSucc 12780384682, Int.negSucc 81669966691, Int.ofNat 46280253920, Int.negSucc 101461483693, Int.ofNat 74894187776, Int.negSucc 55208127581, Int.ofNat 53772172461,
    Int.ofNat 33014100222, Int.ofNat 4348741148, Int.ofNat 87418605026, Int.negSucc 23732475436, Int.ofNat 51077058869, Int.negSucc 13108237118, Int.negSucc 29407056815, Int.negSucc 3380081670,
    Int.negSucc 51433113560, Int.negSucc 14530150041, Int.negSucc 11183971597, Int.negSucc 9237457565, Int.ofNat 10505319855, Int.ofNat 8243300953, Int.ofNat 7245990721, Int.ofNat 6007987191,
    Int.ofNat 2987424223, Int.ofNat 1444200590, Int.ofNat 565330614, Int.ofNat 134533691, Int.ofNat 38790577, Int.ofNat 1458667, Int.negSucc 162340, Int.negSucc 112630,
    Int.negSucc 21411, Int.ofNat 9859, Int.ofNat 14979, Int.negSucc 12588, Int.negSucc 12999, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43124720195, Int.ofNat 71143387123, Int.negSucc 86223428644, Int.ofNat 66829884497, Int.negSucc 85421200360, Int.ofNat 57026215770, Int.negSucc 81745673746, Int.ofNat 39868244576,
    Int.negSucc 72094137928, Int.ofNat 13981151829, Int.negSucc 53375724247, Int.negSucc 19493744526, Int.negSucc 24494228081, Int.negSucc 54428095578, Int.ofNat 11008375494, Int.negSucc 78480281423,
    Int.ofNat 43315957955, Int.negSucc 76230307331, Int.ofNat 58749751232, Int.negSucc 39207186851, Int.ofNat 48274925755, Int.ofNat 20437921666, Int.ofNat 18126638267, Int.ofNat 66285159077,
    Int.negSucc 9732338418, Int.ofNat 60676243003, Int.negSucc 16645511175, Int.ofNat 6793672161, Int.negSucc 9449305977, Int.negSucc 40659004043, Int.negSucc 9105912946, Int.negSucc 35737408407,
    Int.negSucc 13042691072, Int.negSucc 2969296743, Int.negSucc 3199023786, Int.ofNat 9842675584, Int.ofNat 7952184899, Int.ofNat 6242798075, Int.ofNat 4948150394, Int.ofNat 2456692553,
    Int.ofNat 1169283214, Int.ofNat 465408369, Int.ofNat 110667636, Int.ofNat 32740794, Int.ofNat 1237067, Int.negSucc 148135, Int.negSucc 97292, Int.negSucc 15965,
    Int.ofNat 6710, Int.ofNat 13399, Int.negSucc 11865, Int.negSucc 12999, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14318067874, Int.negSucc 27916745968, Int.negSucc 30951957381, Int.negSucc 23716082598, Int.negSucc 37585951976, Int.negSucc 15178557752, Int.negSucc 47410990462, Int.negSucc 2388096449,
    Int.negSucc 58012563327, Int.ofNat 13691379960, Int.negSucc 65243639888, Int.ofNat 30475389022, Int.negSucc 63454658997, Int.ofNat 43483971486, Int.negSucc 47294688291, Int.ofNat 47363257395,
    Int.negSucc 15586847112, Int.ofNat 38727381080, Int.ofNat 24007447940, Int.ofNat 19796504976, Int.ofNat 53867745566, Int.negSucc 576306209, Int.ofNat 54561380247, Int.negSucc 12168793177,
    Int.ofNat 22064968325, Int.negSucc 12776787604, Int.negSucc 20506852426, Int.negSucc 10504703675, Int.negSucc 38146445462, Int.negSucc 11387583283, Int.negSucc 21341560075, Int.negSucc 8985295938,
    Int.ofNat 2399275540, Int.ofNat 1130694658, Int.ofNat 8866536456, Int.ofNat 7233033675, Int.ofNat 5202339376, Int.ofNat 3935514766, Int.ofNat 1952625804, Int.ofNat 911484347,
    Int.ofNat 368731299, Int.ofNat 87332350, Int.ofNat 26487717, Int.ofNat 1002139, Int.negSucc 129732, Int.negSucc 80772, Int.negSucc 9627, Int.ofNat 3152,
    Int.ofNat 10551, Int.negSucc 10756, Int.negSucc 12509, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21679567289, Int.negSucc 80730787206, Int.ofNat 43845890989, Int.negSucc 79254162302, Int.ofNat 44961898223, Int.negSucc 75152292681, Int.ofNat 45687092988, Int.negSucc 66352228647,
    Int.ofNat 44428605024, Int.negSucc 50484409420, Int.ofNat 39384049227, Int.negSucc 26151904546, Int.ofNat 29337001923, Int.ofNat 5163460180, Int.ofNat 14822839435, Int.ofNat 37285123702,
    Int.negSucc 948638786, Int.ofNat 59399065180, Int.negSucc 12634178761, Int.ofNat 60174331464, Int.negSucc 15741509177, Int.ofNat 36065340150, Int.negSucc 10875774664, Int.negSucc 1426872563,
    Int.negSucc 4800958412, Int.negSucc 29224230047, Int.negSucc 4276338999, Int.negSucc 30574543592, Int.negSucc 7346611802, Int.negSucc 12153842617, Int.negSucc 5523690942, Int.ofNat 3789337781,
    Int.ofNat 1888408939, Int.ofNat 6591828151, Int.ofNat 5421207757, Int.ofNat 3682632809, Int.ofNat 2840996040, Int.ofNat 1383529423, Int.ofNat 664536532, Int.ofNat 270721760,
    Int.ofNat 65671059, Int.ofNat 20540293, Int.ofNat 811557, Int.negSucc 102202, Int.negSucc 72697, Int.ofNat 4013, Int.negSucc 8500, Int.ofNat 15778,
    Int.negSucc 9378, Int.negSucc 11582, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r2_e0_M : List (List Int) := c2_LL_3_r2_e0_p0 ++ c2_LL_3_r2_e0_p1 ++ c2_LL_3_r2_e0_p2 ++ c2_LL_3_r2_e0_p3 ++ c2_LL_3_r2_e0_p4 ++ c2_LL_3_r2_e0_p5 ++ c2_LL_3_r2_e0_p6
private def c2_LL_3_r2_e0 : List (List Int) × Nat := (c2_LL_3_r2_e0_M, 9070047576686923)
private def c2_LL_3_r2 : List (List (List Int) × Nat) := [c2_LL_3_r2_e0]

private def c2_LL_3_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 527262746064737242, Int.negSucc 1254527317708237406, Int.ofNat 1591989436424718186, Int.negSucc 1577637535998954877, Int.ofNat 1036718561124277180, Int.negSucc 278253136994546752, Int.negSucc 242802201368755781, Int.ofNat 338828203184823572,
    Int.negSucc 161008984193359224, Int.negSucc 35734545865496379, Int.ofNat 117642045589996976, Int.negSucc 100877049803100588, Int.ofNat 54300890706074628, Int.negSucc 20541164106155818, Int.ofNat 5603574442464485, Int.negSucc 1100668744018368,
    Int.ofNat 146970722227556, Int.negSucc 10502670223225, Int.ofNat 1479513866672, Int.negSucc 396101892589, Int.ofNat 299834907326, Int.negSucc 1076421394432, Int.ofNat 41550049079, Int.ofNat 1213653638428,
    Int.negSucc 490016767692, Int.ofNat 673560422608, Int.negSucc 940298710624, Int.negSucc 849463234025, Int.ofNat 1816712276386, Int.negSucc 535528275970, Int.negSucc 1273418595865, Int.ofNat 1010930396611,
    Int.ofNat 493683822893, Int.negSucc 262679437577, Int.negSucc 141012471673, Int.negSucc 511416044537, Int.ofNat 70995501022, Int.ofNat 700036918074, Int.negSucc 64740404874, Int.negSucc 506548801324,
    Int.ofNat 54649477196, Int.ofNat 265186248900, Int.negSucc 39080328687, Int.negSucc 112113691428, Int.ofNat 23884736602, Int.ofNat 40973012770, Int.negSucc 12544713104, Int.negSucc 13588992024,
    Int.ofNat 5925279559, Int.ofNat 4175217771, Int.negSucc 3001114667, Int.negSucc 1094315597, Int.ofNat 2154477615, Int.ofNat 70229632, Int.negSucc 1959248342, Int.ofNat 119310286,
    Int.ofNat 1459387570, Int.ofNat 196986886, Int.negSucc 471746995, Int.negSucc 364527937, Int.negSucc 217708460, Int.ofNat 95044704, Int.ofNat 152937643, Int.ofNat 60907898,
    Int.ofNat 26216537, Int.negSucc 6732427, Int.negSucc 10135899, Int.negSucc 5684562, Int.negSucc 3747268, Int.negSucc 1194172, Int.negSucc 631214, Int.negSucc 173465,
    Int.negSucc 77697, Int.negSucc 21598, Int.negSucc 8342, Int.negSucc 2538, Int.negSucc 900, Int.negSucc 295, Int.negSucc 95, Int.negSucc 29
],
  [
    Int.negSucc 1667081548198653520, Int.ofNat 3471623389535024897, Int.negSucc 3537041681917867634, Int.ofNat 2935708550762242635, Int.negSucc 1603622792899903181, Int.ofNat 169434904246455982, Int.ofNat 647524123719021042, Int.negSucc 664703889109455123,
    Int.ofNat 252716867620682040, Int.ofNat 118604239195814651, Int.negSucc 245771042496604046, Int.ofNat 193392551431868422, Int.negSucc 98553033224471027, Int.ofNat 35390920264925324, Int.negSucc 9077211722889722, Int.ofNat 1636677330217956,
    Int.negSucc 186350808033701, Int.ofNat 5458541611235, Int.negSucc 366184328232, Int.negSucc 1255095051755, Int.ofNat 878943973756, Int.ofNat 1933390295889, Int.negSucc 132878238759, Int.negSucc 440462332243,
    Int.negSucc 719180697656, Int.ofNat 139993339619, Int.ofNat 1294070992336, Int.ofNat 133265451312, Int.negSucc 2122372678308, Int.negSucc 884302179005, Int.ofNat 2760335225957, Int.ofNat 400913866896,
    Int.negSucc 2401042134335, Int.ofNat 1083981316792, Int.ofNat 1430862751857, Int.negSucc 1979472596942, Int.negSucc 611110308634, Int.ofNat 1789875081103, Int.ofNat 178795478863, Int.negSucc 1109879693333,
    Int.negSucc 10475859775, Int.ofNat 524406054750, Int.negSucc 36125257358, Int.negSucc 198398051900, Int.ofNat 36285948484, Int.ofNat 60241275459, Int.negSucc 23889483544, Int.negSucc 12349132292,
    Int.ofNat 12668761538, Int.negSucc 1515589733, Int.negSucc 5839003773, Int.ofNat 4202430635, Int.ofNat 2553961767, Int.negSucc 3163963685, Int.negSucc 1484528443, Int.ofNat 852904955,
    Int.ofNat 1324039935, Int.ofNat 1079603015, Int.negSucc 689737556, Int.negSucc 1203441161, Int.negSucc 186894069, Int.ofNat 182795631, Int.ofNat 231518167, Int.ofNat 181452415,
    Int.ofNat 25578792, Int.negSucc 8996957, Int.negSucc 17622206, Int.negSucc 14442009, Int.negSucc 5580638, Int.negSucc 3223417, Int.negSucc 929972, Int.negSucc 449783,
    Int.negSucc 123396, Int.negSucc 50725, Int.negSucc 14717, Int.negSucc 5394, Int.negSucc 1727, Int.negSucc 589, Int.negSucc 191, Int.negSucc 58
],
  [
    Int.ofNat 2170776857095163747, Int.negSucc 3989739695048083405, Int.ofNat 2971174252367371581, Int.negSucc 1496148562452306116, Int.ofNat 40608099488456972, Int.ofNat 855760797655689369, Int.negSucc 969344447249272039, Int.ofNat 541484842577151270,
    Int.negSucc 32550249047821016, Int.negSucc 244166633931135489, Int.ofNat 263270254414725548, Int.negSucc 163470615214191108, Int.ofNat 68878861934834612, Int.negSucc 19824922402282182, Int.ofNat 3607900556808283, Int.negSucc 288342203357677,
    Int.negSucc 46231663345120, Int.ofNat 17991816267237, Int.ofNat 1090116067386, Int.negSucc 536960915564, Int.ofNat 986550299601, Int.negSucc 2224608251177, Int.negSucc 340893325567, Int.ofNat 2422547655803,
    Int.negSucc 886654461411, Int.ofNat 1544203535851, Int.negSucc 1763959285224, Int.negSucc 2156219405654, Int.ofNat 3538317225032, Int.negSucc 521205601836, Int.negSucc 2564253366842, Int.ofNat 1574862097799,
    Int.ofNat 1109659976043, Int.negSucc 254655773290, Int.negSucc 447596549627, Int.negSucc 1151631005256, Int.ofNat 284096264013, Int.ofNat 1450108522279, Int.negSucc 218594970539, Int.negSucc 1028926383197,
    Int.ofNat 152426489286, Int.ofNat 533693493328, Int.negSucc 94613236723, Int.negSucc 223788027481, Int.ofNat 52567319713, Int.ofNat 80890648548, Int.negSucc 25873269814, Int.negSucc 26408271180,
    Int.ofNat 11561781317, Int.ofNat 7959359173, Int.negSucc 5562727185, Int.negSucc 2061675381, Int.ofNat 3980842170, Int.ofNat 143298349, Int.negSucc 3771541573, Int.ofNat 216436298,
    Int.ofNat 2924097336, Int.ofNat 391074020, Int.negSucc 1002857071, Int.negSucc 720621807, Int.negSucc 404528115, Int.ofNat 191655511, Int.ofNat 306933144, Int.ofNat 119300931,
    Int.ofNat 48595292, Int.negSucc 13675580, Int.negSucc 20468554, Int.negSucc 11200380, Int.negSucc 7296648, Int.negSucc 2343863, Int.negSucc 1212345, Int.negSucc 339802,
    Int.negSucc 148529, Int.negSucc 42119, Int.negSucc 15975, Int.negSucc 4928, Int.negSucc 1733, Int.negSucc 571, Int.negSucc 184, Int.negSucc 57
],
  [
    Int.negSucc 683868569073340069, Int.ofNat 841170063697765750, Int.ofNat 416149637457863092, Int.negSucc 1653984111662275612, Int.ofNat 2193138249941190822, Int.negSucc 1848803695440964299, Int.ofNat 974126190691512471, Int.negSucc 127049097516337382,
    Int.negSucc 331370155408822925, Int.ofNat 389908615883472903, Int.negSucc 249548400116252328, Int.ofNat 102093232727160828, Int.negSucc 22918690544179151, Int.negSucc 929015093879436, Int.ofNat 2708446647857646, Int.negSucc 1007144398491784,
    Int.ofNat 211259928446203, Int.negSucc 25187712853187, Int.negSucc 1585402192741, Int.negSucc 1526690411019, Int.ofNat 238916388466, Int.ofNat 1815520954604, Int.ofNat 924818263191, Int.negSucc 506888946298,
    Int.negSucc 922352786624, Int.negSucc 162365929871, Int.ofNat 750460978445, Int.ofNat 1179700223390, Int.negSucc 1852085300158, Int.negSucc 2065453535166, Int.ofNat 2987358171033, Int.ofNat 1203452563243,
    Int.negSucc 2694851765005, Int.ofNat 671709439867, Int.ofNat 1517289484730, Int.negSucc 1787957153876, Int.negSucc 536403943308, Int.ofNat 1699081646226, Int.ofNat 72196357643, Int.negSucc 1065510800490,
    Int.ofNat 63593096071, Int.ofNat 503008981711, Int.negSucc 73778500924, Int.negSucc 188568996360, Int.ofNat 52261648070, Int.ofNat 56067279816, Int.negSucc 30103395571, Int.negSucc 10729373812,
    Int.ofNat 15105516237, Int.negSucc 2172952658, Int.negSucc 6879767996, Int.ofNat 4636861253, Int.ofNat 3009284849, Int.negSucc 3605616944, Int.negSucc 1627420334, Int.ofNat 1240305896,
    Int.ofNat 1328073333, Int.ofNat 875820956, Int.negSucc 687875984, Int.negSucc 1181451721, Int.negSucc 172169008, Int.ofNat 216219427, Int.ofNat 226959281, Int.ofNat 171665479,
    Int.ofNat 23183300, Int.negSucc 11973794, Int.negSucc 17312941, Int.negSucc 14020966, Int.negSucc 5387797, Int.negSucc 3003363, Int.negSucc 894167, Int.negSucc 411961,
    Int.negSucc 117859, Int.negSucc 46354, Int.negSucc 13919, Int.negSucc 4972, Int.negSucc 1623, Int.negSucc 548, Int.negSucc 178, Int.negSucc 54
],
  [
    Int.negSucc 2094167411064670009, Int.ofNat 4405881271384392749, Int.negSucc 4725529851430553226, Int.ofNat 4486006865657010901, Int.negSucc 3362995187104326845, Int.ofNat 1696799240595821167, Int.negSucc 200489441451768538, Int.negSucc 608340118473093693,
    Int.ofNat 711809196118053248, Int.negSucc 446236841215146080, Int.ofNat 159991060643543437, Int.negSucc 7432437799628807, Int.negSucc 29125755618144940, Int.ofNat 19359442755762644, Int.negSucc 6804610458190862, Int.ofNat 1445954252165450,
    Int.negSucc 179207352188819, Int.ofNat 1340450546761, Int.ofNat 6537962408887, Int.ofNat 113250683544, Int.ofNat 2210637791236, Int.negSucc 2039302534953, Int.negSucc 1609611813729, Int.ofNat 2143998385723,
    Int.negSucc 662659541370, Int.ofNat 2079120814801, Int.negSucc 1156201514735, Int.negSucc 3391835977885, Int.ofNat 2862829802940, Int.ofNat 1117021729940, Int.negSucc 2285553242142, Int.ofNat 157648356249,
    Int.ofNat 1279829282820, Int.ofNat 620989087672, Int.negSucc 849777447409, Int.negSucc 1556948759707, Int.ofNat 669109196686, Int.ofNat 1593110334704, Int.negSucc 468243341223, Int.negSucc 1064664291078,
    Int.ofNat 274275008573, Int.ofNat 535663100173, Int.negSucc 140859836801, Int.negSucc 218469614359, Int.ofNat 65755796962, Int.ofNat 76000182766, Int.negSucc 27800347662, Int.negSucc 23383972247,
    Int.ofNat 10554054013, Int.ofNat 6472525252, Int.negSucc 4177598540, Int.negSucc 1533365201, Int.ofNat 2933885644, Int.ofNat 88740203, Int.negSucc 3268338028, Int.ofNat 165719239,
    Int.ofNat 2897147831, Int.ofNat 384492014, Int.negSucc 1165766688, Int.negSucc 697506894, Int.negSucc 310870478, Int.ofNat 196067362, Int.ofNat 307450572, Int.ofNat 112049109,
    Int.ofNat 37435571, Int.negSucc 14253340, Int.negSucc 20864386, Int.negSucc 10712877, Int.negSucc 6711151, Int.negSucc 2215237, Int.negSucc 1071440, Int.negSucc 318904,
    Int.negSucc 129620, Int.negSucc 38978, Int.negSucc 14033, Int.negSucc 4504, Int.negSucc 1548, Int.negSucc 517, Int.negSucc 165, Int.negSucc 51
],
  [
    Int.ofNat 3455031291899058939, Int.negSucc 6672652498031689984, Int.ofNat 5818013551577291916, Int.negSucc 4180589357572330175, Int.ofNat 2012822213318143129, Int.negSucc 14941216428409131, Int.negSucc 1141760081688544441, Int.ofNat 1301418791483684459,
    Int.negSucc 845175623938527360, Int.ofNat 303595804635549288, Int.ofNat 15569918731426002, Int.negSucc 98701732156882885, Int.ofNat 69078835936706797, Int.negSucc 27585687930090109, Int.ofNat 6712121868056029, Int.negSucc 865931381269091,
    Int.ofNat 15538389988885, Int.ofNat 21054000614973, Int.negSucc 4745134891561, Int.negSucc 3123638111489, Int.negSucc 1189088271230, Int.ofNat 785955987172, Int.ofNat 2933158787789, Int.negSucc 183104056125,
    Int.negSucc 1131153615904, Int.negSucc 662166502289, Int.negSucc 806168009616, Int.ofNat 2966800648628, Int.negSucc 603241412993, Int.negSucc 4257578393945, Int.ofNat 2766689557278, Int.ofNat 2829133812945,
    Int.negSucc 2825858027708, Int.negSucc 271321819632, Int.ofNat 1454499134736, Int.negSucc 1283009503299, Int.negSucc 290184290640, Int.ofNat 1435280858460, Int.negSucc 173367324892, Int.negSucc 935019425280,
    Int.ofNat 220211489801, Int.ofNat 443712120699, Int.negSucc 150241889627, Int.negSucc 164000003276, Int.ofNat 83655478502, Int.ofNat 46901949810, Int.negSucc 41883145601, Int.negSucc 7749633765,
    Int.ofNat 19579812912, Int.negSucc 3086707130, Int.negSucc 8793093129, Int.ofNat 5193561399, Int.ofNat 3895194657, Int.negSucc 4311144245, Int.negSucc 1944017567, Int.ofNat 1958994167,
    Int.ofNat 1361538802, Int.ofNat 455271887, Int.negSucc 689182572, Int.negSucc 1114636211, Int.negSucc 144773086, Int.ofNat 275575802, Int.ofNat 218228963, Int.ofNat 151018459,
    Int.ofNat 18736916, Int.negSucc 17126685, Int.negSucc 16710928, Int.negSucc 13096282, Int.negSucc 5024420, Int.negSucc 2593063, Int.negSucc 825580, Int.negSucc 344665,
    Int.negSucc 107173, Int.negSucc 38730, Int.negSucc 12413, Int.negSucc 4236, Int.negSucc 1430, Int.negSucc 474, Int.negSucc 154, Int.negSucc 46
],
  [
    Int.negSucc 2090426944216243914, Int.ofNat 3755824551885253085, Int.negSucc 2531015952762975398, Int.ofNat 764764099374994272, Int.ofNat 973887342438710112, Int.negSucc 2025058545033224101, Int.ofNat 2079187159305924534, Int.negSucc 1391607627586034413,
    Int.ofNat 538036153483386659, Int.ofNat 29966953321243173, Int.negSucc 214864459254939015, Int.ofNat 170971895670471236, Int.negSucc 78867289846786638, Int.ofNat 22382511827970059, Int.negSucc 3195566122522493, Int.negSucc 48811535083690,
    Int.ofNat 78268616671518, Int.negSucc 19281569126667, Int.ofNat 1433948888351, Int.ofNat 2149898692909, Int.ofNat 4488637697757, Int.negSucc 377702637082, Int.negSucc 3311791315497, Int.ofNat 883473599677,
    Int.negSucc 581734019996, Int.ofNat 2597692895924, Int.ofNat 606617185921, Int.negSucc 4687282568575, Int.ofNat 548996589633, Int.ofNat 3473782336526, Int.negSucc 743479524378, Int.negSucc 2205424439743,
    Int.ofNat 872938307985, Int.ofNat 2148666492141, Int.negSucc 1157691204596, Int.negSucc 2230794713713, Int.ofNat 1138442862179, Int.ofNat 1783636640868, Int.negSucc 806761910787, Int.negSucc 1077488283274,
    Int.ofNat 444490901083, Int.ofNat 510371551120, Int.negSucc 205079088277, Int.negSucc 195986721163, Int.ofNat 83198809938, Int.ofNat 62189953250, Int.negSucc 29630640382, Int.negSucc 16069223866,
    Int.ofNat 8528654262, Int.ofNat 3010108420, Int.negSucc 1750994610, Int.negSucc 179003008, Int.ofNat 1044862035, Int.negSucc 217844652, Int.negSucc 2250782136, Int.ofNat 143936347,
    Int.ofNat 2714289230, Int.ofNat 375338069, Int.negSucc 1382829847, Int.negSucc 665489429, Int.negSucc 154566485, Int.ofNat 202825338, Int.ofNat 300061554, Int.ofNat 100839029,
    Int.ofNat 20197921, Int.negSucc 15063326, Int.negSucc 20939069, Int.negSucc 9957282, Int.negSucc 5772877, Int.negSucc 2015216, Int.negSucc 866037, Int.negSucc 285694,
    Int.negSucc 103147, Int.negSucc 34063, Int.negSucc 11345, Int.negSucc 3863, Int.negSucc 1286, Int.negSucc 437, Int.negSucc 138, Int.negSucc 42
],
  [
    Int.negSucc 442114210731600349, Int.ofNat 1158073642270732838, Int.negSucc 1861085649957472141, Int.ofNat 2645172646501420930, Int.negSucc 3040601802795354938, Int.ofNat 2730670476809386270, Int.negSucc 1804837273483120485, Int.ofNat 713012127774097066,
    Int.ofNat 73563683565939532, Int.negSucc 375643780844002885, Int.ofNat 328209883557395230, Int.negSucc 171104624292602037, Int.ofNat 55848577666153733, Int.negSucc 9052202402663221, Int.negSucc 478367992333208, Int.ofNat 370868356786018,
    Int.negSucc 7271873294237, Int.ofNat 5265621817581, Int.ofNat 3320529730707, Int.negSucc 3286233060477, Int.negSucc 3569829823516, Int.negSucc 2690596999113, Int.ofNat 4860428902471, Int.ofNat 1201470793127,
    Int.negSucc 791942250234, Int.negSucc 796002548749, Int.negSucc 3972023619805, Int.ofNat 4277371765707, Int.ofNat 2718803877649, Int.negSucc 6461497928702, Int.ofNat 844362552637, Int.ofNat 4835585140764,
    Int.negSucc 1854066615595, Int.negSucc 1710907646473, Int.ofNat 741737033815, Int.negSucc 349329127410, Int.ofNat 323098180787, Int.ofNat 889371699652, Int.negSucc 611403376484, Int.negSucc 657244537138,
    Int.ofNat 465744222906, Int.ofNat 321959683332, Int.negSucc 261626362006, Int.negSucc 117796041589, Int.ofNat 126458932192, Int.ofNat 32001942690, Int.negSucc 56714169710, Int.negSucc 4150192858,
    Int.ofNat 24776192508, Int.negSucc 3408967161, Int.negSucc 11003751177, Int.ofNat 5218104062, Int.ofNat 5047858378, Int.negSucc 4880528410, Int.negSucc 2450221224, Int.ofNat 2853099332,
    Int.ofNat 1465913883, Int.negSucc 182639413, Int.negSucc 706006050, Int.negSucc 964018397, Int.negSucc 107092887, Int.ofNat 344791671, Int.ofNat 206067440, Int.ofNat 118466419,
    Int.ofNat 12788674, Int.negSucc 22928243, Int.negSucc 15850427, Int.negSucc 11569649, Int.negSucc 4527292, Int.negSucc 2051879, Int.negSucc 729551, Int.negSucc 262187,
    Int.negSucc 92184, Int.negSucc 29651, Int.negSucc 10380, Int.negSucc 3354, Int.negSucc 1177, Int.negSucc 384, Int.negSucc 124, Int.negSucc 37
]
]

private def c2_LL_3_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1810822713478193936, Int.negSucc 3640569738023779128, Int.ofNat 3618828134418893993, Int.negSucc 3364868820263635109, Int.ofNat 2711028713657865894, Int.negSucc 1688147174504229956, Int.ofNat 579928983592773044, Int.ofNat 242720840020665945,
    Int.negSucc 580874949572131691, Int.ofNat 517280598383019482, Int.negSucc 293370627665173534, Int.ofNat 107110733252629470, Int.negSucc 19514326917316520, Int.negSucc 1709200364577969, Int.ofNat 1368348685032827, Int.ofNat 56918236746655,
    Int.negSucc 72494373168006, Int.negSucc 21106961783173, Int.negSucc 4479354618728, Int.ofNat 215155095226, Int.ofNat 6475733342090, Int.ofNat 4453132479757, Int.negSucc 3537133088283, Int.negSucc 1873652673233,
    Int.negSucc 1229640812907, Int.ofNat 1951573145305, Int.ofNat 3932554226615, Int.negSucc 4026056759795, Int.negSucc 4383964166358, Int.ofNat 4937773899898, Int.ofNat 3244868502742, Int.negSucc 4647532031564,
    Int.negSucc 1055149592829, Int.ofNat 3909866913903, Int.negSucc 768596100051, Int.negSucc 2932144817897, Int.ofNat 1357987151568, Int.ofNat 1864625899054, Int.negSucc 1070793083274, Int.negSucc 973892790531,
    Int.ofNat 593281491371, Int.ofNat 410982168338, Int.negSucc 261547881630, Int.negSucc 136468081811, Int.ofNat 96969611845, Int.ofNat 31989247774, Int.negSucc 29593376491, Int.negSucc 1738465391,
    Int.ofNat 5443242729, Int.negSucc 3558198770, Int.ofNat 1521083689, Int.ofNat 2588457459, Int.negSucc 1665172224, Int.negSucc 1091155916, Int.negSucc 565357609, Int.ofNat 270820958,
    Int.ofNat 2196898053, Int.ofNat 349022092, Int.negSucc 1563509288, Int.negSucc 630808563, Int.ofNat 54620889, Int.ofNat 211944271, Int.ofNat 274795117, Int.ofNat 86636334,
    Int.negSucc 583041, Int.negSucc 15950965, Int.negSucc 20035948, Int.negSucc 9000094, Int.negSucc 4566292, Int.negSucc 1760515, Int.negSucc 633992, Int.negSucc 242632,
    Int.negSucc 74824, Int.negSucc 27891, Int.negSucc 8494, Int.negSucc 3093, Int.negSucc 1001, Int.negSucc 344, Int.negSucc 107, Int.negSucc 32
],
  [
    Int.negSucc 1391402479355523239, Int.ofNat 2667968928376691471, Int.negSucc 2308978594526629167, Int.ofNat 1692374998181200418, Int.negSucc 876872725593901116, Int.ofNat 40697027337906341, Int.ofNat 573064574982085652, Int.negSucc 803720576431143654,
    Int.ofNat 684862583315530648, Int.negSucc 405688970671183903, Int.ofNat 160286667281119247, Int.negSucc 31739928112645349, Int.negSucc 4093124531252555, Int.ofNat 3499694902978844, Int.ofNat 131538055012687, Int.negSucc 410928802349240,
    Int.negSucc 37499083240905, Int.ofNat 46837460656039, Int.ofNat 17044273384301, Int.ofNat 1661859712049, Int.negSucc 3471144826401, Int.negSucc 9404015235831, Int.ofNat 3559013419645, Int.ofNat 3386997220913,
    Int.ofNat 791055889160, Int.ofNat 945287887401, Int.negSucc 8196361555083, Int.ofNat 2330823714258, Int.ofNat 8231809554027, Int.negSucc 5945736179253, Int.negSucc 3760160640029, Int.ofNat 5507023769052,
    Int.ofNat 1253322341024, Int.negSucc 2921992815765, Int.negSucc 1218200261077, Int.ofNat 827090009529, Int.ofNat 1509196708478, Int.ofNat 66057266947, Int.negSucc 1263855509971, Int.negSucc 211107805056,
    Int.ofNat 775431131435, Int.ofNat 127259118150, Int.negSucc 385290582959, Int.negSucc 48124699394, Int.ofNat 167572309192, Int.ofNat 12466970244, Int.negSucc 68065829944, Int.negSucc 1368786519,
    Int.ofNat 27613057245, Int.negSucc 1942274122, Int.negSucc 12134182809, Int.ofNat 3776787792, Int.ofNat 5955809654, Int.negSucc 4669295374, Int.negSucc 3049357634, Int.ofNat 3605434933,
    Int.ofNat 1670615377, Int.negSucc 978695115, Int.negSucc 758201604, Int.negSucc 690959423, Int.negSucc 58986330, Int.ofNat 398960116, Int.ofNat 191241572, Int.ofNat 74921875,
    Int.ofNat 5887548, Int.negSucc 27377693, Int.negSucc 14773103, Int.negSucc 9434811, Int.negSucc 3935894, Int.negSucc 1463433, Int.negSucc 613038, Int.negSucc 180507,
    Int.negSucc 74287, Int.negSucc 20922, Int.negSucc 8083, Int.negSucc 2487, Int.negSucc 903, Int.negSucc 290, Int.negSucc 93, Int.negSucc 27
],
  [
    Int.ofNat 265297462779709409, Int.negSucc 431922430048021833, Int.ofNat 153704640171099829, Int.ofNat 243416409389946674, Int.negSucc 647632410572864104, Int.ofNat 918161254028093522, Int.negSucc 952656187541804533, Int.ofNat 758361051537351923,
    Int.negSucc 454394553554713774, Int.ofNat 188078131877377510, Int.negSucc 38617274421632005, Int.negSucc 7417945917210757, Int.ofNat 6315433183072257, Int.ofNat 233160412787494, Int.negSucc 1151800708313674, Int.ofNat 53630543219128,
    Int.ofNat 209700726800160, Int.negSucc 2588289086512, Int.negSucc 35008720010715, Int.negSucc 11494441171052, Int.ofNat 2327402955621, Int.ofNat 11176622975897, Int.ofNat 1565310962566, Int.negSucc 4560358639160,
    Int.negSucc 2714326977524, Int.negSucc 1939269657475, Int.ofNat 7080428659310, Int.ofNat 1848864711663, Int.negSucc 10611926425495, Int.ofNat 2128292382971, Int.ofNat 9430406960835, Int.negSucc 4672689913350,
    Int.negSucc 4924675212884, Int.ofNat 4432789914360, Int.ofNat 885363139851, Int.negSucc 2903991027496, Int.ofNat 893196057011, Int.ofNat 1478967795856, Int.negSucc 1014164148396, Int.negSucc 598455460135,
    Int.ofNat 610539431446, Int.ofNat 176633398032, Int.negSucc 270883420832, Int.negSucc 19203345497, Int.ofNat 96427098561, Int.negSucc 20527386662, Int.negSucc 26381967556, Int.ofNat 21055558192,
    Int.ofNat 2221523623, Int.negSucc 13696881885, Int.ofNat 4655859577, Int.ofNat 7139501831, Int.negSucc 4692702833, Int.negSucc 2856218586, Int.ofNat 1742688822, Int.ofNat 728222081,
    Int.ofNat 1183377050, Int.ofNat 257165141, Int.negSucc 1579959556, Int.negSucc 593374928, Int.ofNat 286488752, Int.ofNat 224062689, Int.ofNat 223209082, Int.ofNat 70162031,
    Int.negSucc 20886708, Int.negSucc 16775005, Int.negSucc 17657441, Int.negSucc 7901205, Int.negSucc 3240178, Int.negSucc 1468458, Int.negSucc 415442, Int.negSucc 193302,
    Int.negSucc 49679, Int.negSucc 21189, Int.negSucc 5955, Int.negSucc 2303, Int.negSucc 733, Int.negSucc 251, Int.negSucc 77, Int.negSucc 22
],
  [
    Int.ofNat 433024721042553336, Int.negSucc 895860605395236244, Int.ofNat 968132795848027586, Int.negSucc 1035197100379640983, Int.ofNat 1033980779705144558, Int.negSucc 916764029604507250, Int.ofNat 686792569858236971, Int.negSucc 408609067872749873,
    Int.ofNat 172274778525607664, Int.negSucc 34603977255696569, Int.negSucc 10353137489638532, Int.ofNat 8172519161992373, Int.ofNat 583711514606525, Int.negSucc 2161302190934564, Int.ofNat 275986147796568, Int.ofNat 500640136526515,
    Int.negSucc 129461498916561, Int.negSucc 104355156859326, Int.ofNat 22052945416185, Int.ofNat 26349035291174, Int.ofNat 8719920861737, Int.negSucc 13848541253648, Int.negSucc 4760644181734, Int.ofNat 3064151987498,
    Int.ofNat 2663171392545, Int.ofNat 6269849588232, Int.negSucc 9315245038725, Int.negSucc 5884488018681, Int.ofNat 12204815571602, Int.ofNat 1157880016887, Int.negSucc 9385323287225, Int.ofNat 1732244874629,
    Int.ofNat 6145602505650, Int.negSucc 2107393359760, Int.negSucc 4363686787982, Int.ofNat 1424803014705, Int.ofNat 3144106834042, Int.negSucc 714916521938, Int.negSucc 1980194349900, Int.ofNat 290019800690,
    Int.ofNat 1038996011998, Int.negSucc 101353699110, Int.negSucc 460652060880, Int.ofNat 31431932909, Int.ofNat 178800479392, Int.negSucc 6927613993, Int.negSucc 63739709763, Int.negSucc 1182607965,
    Int.ofNat 22775094231, Int.ofNat 2253547260, Int.negSucc 9769904372, Int.ofNat 47032698, Int.ofNat 5569463533, Int.negSucc 2927855915, Int.negSucc 3401354255, Int.ofNat 3722712985,
    Int.ofNat 1936731618, Int.negSucc 1761000243, Int.negSucc 863372978, Int.negSucc 285602319, Int.ofNat 4331974, Int.ofNat 408247385, Int.ofNat 173711266, Int.ofNat 25239259,
    Int.negSucc 1538533, Int.negSucc 28550011, Int.negSucc 13497748, Int.negSucc 6872691, Int.negSucc 3283608, Int.negSucc 919910, Int.negSucc 484586, Int.negSucc 112465,
    Int.negSucc 55405, Int.negSucc 13778, Int.negSucc 5821, Int.negSucc 1746, Int.negSucc 643, Int.negSucc 205, Int.negSucc 63, Int.negSucc 18
],
  [
    Int.negSucc 488855606440596530, Int.ofNat 964894780384085912, Int.negSucc 920400942639127072, Int.ofNat 830369291147364167, Int.negSucc 685010803110678173, Int.ofNat 493327808793836134, Int.negSucc 289774562690553496, Int.ofNat 121841144392138877,
    Int.negSucc 22367397456682050, Int.negSucc 10733470425356316, Int.ofNat 7407856035223066, Int.ofNat 1363839216631434, Int.negSucc 2956894468215074, Int.ofNat 440479858686066, Int.ofNat 870003992003707, Int.negSucc 365395651958829,
    Int.negSucc 183706420735488, Int.ofNat 126003640822680, Int.ofNat 42665660015463, Int.negSucc 26916942432091, Int.negSucc 23780229793285, Int.ofNat 7591358114706, Int.ofNat 12672217852956, Int.negSucc 2038859256590,
    Int.negSucc 2000685312411, Int.negSucc 9487359216056, Int.ofNat 3900895144464, Int.ofNat 13731196132035, Int.negSucc 11476958676335, Int.negSucc 7689139876236, Int.ofNat 13245020862232, Int.ofNat 946455753687,
    Int.negSucc 8695903513862, Int.ofNat 1381186629597, Int.ofNat 3335418137840, Int.negSucc 925589183566, Int.negSucc 359214208261, Int.ofNat 134053583228, Int.negSucc 472498293530, Int.ofNat 204330179280,
    Int.ofNat 403957494031, Int.negSucc 227158237025, Int.negSucc 199548207376, Int.ofNat 156570839821, Int.ofNat 74466407149, Int.negSucc 90371999423, Int.negSucc 21073596954, Int.ofNat 48435530034,
    Int.ofNat 1402442928, Int.negSucc 25415784078, Int.ofNat 5512566714, Int.ofNat 12828773654, Int.negSucc 6722898002, Int.negSucc 5535984245, Int.ofNat 4169996421, Int.ofNat 1684093566,
    Int.negSucc 333526176, Int.ofNat 13658258, Int.negSucc 1301513794, Int.negSucc 537537214, Int.ofNat 484556030, Int.ofNat 238759592, Int.ofNat 144268366, Int.ofNat 51592905,
    Int.negSucc 35771635, Int.negSucc 17363413, Int.negSucc 13781401, Int.negSucc 6697278, Int.negSucc 1990581, Int.negSucc 1156750, Int.negSucc 241525, Int.negSucc 142443,
    Int.negSucc 30599, Int.negSucc 14791, Int.negSucc 3968, Int.negSucc 1588, Int.negSucc 507, Int.negSucc 168, Int.negSucc 52, Int.negSucc 13
],
  [
    Int.ofNat 272816450993752253, Int.negSucc 526810765051277029, Int.ofNat 471140223697539450, Int.negSucc 382632764656723339, Int.ofNat 272057031531826850, Int.negSucc 158692778971740875, Int.ofNat 65948108356237506, Int.negSucc 10501270054103151,
    Int.negSucc 7679763379537121, Int.ofNat 4296417851737762, Int.ofNat 2124731005779415, Int.negSucc 2915926562963022, Int.ofNat 244215400680594, Int.ofNat 1221565002762600, Int.negSucc 592744149933160, Int.negSucc 263847790478248,
    Int.ofNat 285085515637913, Int.ofNat 29287118707353, Int.negSucc 93450637988161, Int.negSucc 10708822029798, Int.ofNat 37159160693650, Int.ofNat 5883207844038, Int.negSucc 13870546227371, Int.negSucc 4522981543201,
    Int.negSucc 749367083639, Int.ofNat 12095394411879, Int.ofNat 798820916739, Int.negSucc 17200578460058, Int.ofNat 5639823259876, Int.ofNat 14612703497236, Int.negSucc 9266390796408, Int.negSucc 8077957533068,
    Int.ofNat 8893553276721, Int.ofNat 2499188365481, Int.negSucc 6656863016162, Int.ofNat 219193048515, Int.ofNat 4184799338257, Int.negSucc 794751091687, Int.negSucc 2233361284373, Int.ofNat 553537465307,
    Int.ofNat 1007500839163, Int.negSucc 254685353006, Int.negSucc 381598361975, Int.ofNat 87209268323, Int.ofNat 119082707640, Int.negSucc 18581266674, Int.negSucc 28570951165, Int.negSucc 3938397712,
    Int.ofNat 4308643026, Int.ofNat 8421054007, Int.negSucc 1124329411, Int.negSucc 5753363874, Int.ofNat 2436375264, Int.ofNat 731144642, Int.negSucc 2858908139, Int.ofNat 2672933590,
    Int.ofNat 2086620714, Int.negSucc 2229508887, Int.negSucc 1010983600, Int.ofNat 199169412, Int.ofNat 90103954, Int.ofNat 348797256, Int.ofNat 151631850, Int.negSucc 21160155,
    Int.negSucc 9064932, Int.negSucc 25403435, Int.negSucc 11988441, Int.negSucc 4264347, Int.negSucc 2598578, Int.negSucc 496431, Int.negSucc 354781, Int.negSucc 64256,
    Int.negSucc 37730, Int.negSucc 8642, Int.negSucc 3863, Int.negSucc 1170, Int.negSucc 424, Int.negSucc 135, Int.negSucc 39, Int.negSucc 11
],
  [
    Int.negSucc 96897550304293485, Int.ofNat 183360416643341753, Int.negSucc 154052558528732700, Int.ofNat 111847236922100353, Int.negSucc 66161181512123934, Int.ofNat 27671302193693887, Int.negSucc 4208798450510982, Int.negSucc 3311137244830541,
    Int.ofNat 1193002909628444, Int.ofNat 2009546667807994, Int.negSucc 1860254034589454, Int.negSucc 305849059249810, Int.ofNat 1363262394274163, Int.negSucc 605583538563863, Int.negSucc 379866404728403, Int.ofNat 445678993570193,
    Int.negSucc 3923375965273, Int.negSucc 172898238420738, Int.ofNat 33609821968555, Int.ofNat 67911040870415, Int.negSucc 21625483412773, Int.negSucc 27066056353725, Int.ofNat 10344890693792, Int.ofNat 6517603543377,
    Int.ofNat 7692009989482, Int.negSucc 11849223358466, Int.negSucc 12164690479389, Int.ofNat 21292384379898, Int.ofNat 2579542610788, Int.negSucc 18962764110508, Int.ofNat 5703498288244, Int.ofNat 11172433931926,
    Int.negSucc 6666914215722, Int.negSucc 5812100851147, Int.ofNat 3943462943011, Int.ofNat 3455515558473, Int.negSucc 1470438588256, Int.negSucc 2248284107962, Int.ofNat 297749755533, Int.ofNat 1351404396528,
    Int.ofNat 33915365972, Int.negSucc 710069303407, Int.negSucc 64136559997, Int.ofNat 333902707533, Int.ofNat 38787844318, Int.negSucc 148009263817, Int.negSucc 18592725345, Int.ofNat 66245591215,
    Int.ofNat 6549474734, Int.negSucc 32212887815, Int.ofNat 1311957448, Int.ofNat 16967596768, Int.negSucc 5728833149, Int.negSucc 8332949500, Int.ofNat 5601733661, Int.ofNat 3092030331,
    Int.negSucc 2037147112, Int.negSucc 465452820, Int.negSucc 672207552, Int.negSucc 428037863, Int.ofNat 576018295, Int.ofNat 250967527, Int.ofNat 49602018, Int.ofNat 30846367,
    Int.negSucc 41025322, Int.negSucc 17418243, Int.negSucc 9028971, Int.negSucc 5407755, Int.negSucc 1003602, Int.negSucc 846132, Int.negSucc 125504, Int.negSucc 95455,
    Int.negSucc 17958, Int.negSucc 9420, Int.negSucc 2550, Int.negSucc 1015, Int.negSucc 331, Int.negSucc 104, Int.negSucc 31, Int.negSucc 7
],
  [
    Int.ofNat 23299808634477416, Int.negSucc 43050409592299530, Int.ofNat 33510994045156716, Int.negSucc 20986594011266095, Int.ofNat 9367611756695755, Int.negSucc 1840538808174195, Int.negSucc 690736644840633, Int.ofNat 7091521837104,
    Int.ofNat 932650449111012, Int.negSucc 462701634700999, Int.negSucc 735065812635713, Int.ofNat 1097994364897169, Int.negSucc 313117995225588, Int.negSucc 516252107095433, Int.ofNat 510267994164712, Int.ofNat 3284325212717,
    Int.negSucc 254762502234599, Int.ofNat 94104534744568, Int.ofNat 89615638976607, Int.negSucc 66653226202735, Int.negSucc 26273190680664, Int.ofNat 34216771290862, Int.ofNat 5678627559506, Int.negSucc 7963751336208,
    Int.negSucc 13612141221645, Int.ofNat 3286368513147, Int.ofNat 22463346602601, Int.negSucc 14418969505317, Int.negSucc 16347672451125, Int.ofNat 21334078300005, Int.ofNat 4266466386674, Int.negSucc 17259963410725,
    Int.ofNat 2869493010972, Int.ofNat 8860677720966, Int.negSucc 3980957752488, Int.negSucc 2765013828267, Int.ofNat 2581459143836, Int.ofNat 222854104511, Int.negSucc 1156904326825, Int.ofNat 302176828547,
    Int.ofNat 362023484252, Int.negSucc 214212562311, Int.negSucc 46478685066, Int.ofNat 85506212242, Int.negSucc 38378865669, Int.negSucc 19445167849, Int.ofNat 42633769683, Int.negSucc 5329562478,
    Int.negSucc 28516800546, Int.ofNat 12284312263, Int.ofNat 14428564938, Int.negSucc 11125194887, Int.negSucc 4359499047, Int.ofNat 5535941998, Int.negSucc 685531216, Int.ofNat 260690182,
    Int.ofNat 1786820990, Int.negSucc 2043330411, Int.negSucc 1128128395, Int.ofNat 630965627, Int.ofNat 198318607, Int.ofNat 219246544, Int.ofNat 121438418, Int.negSucc 52600467,
    Int.negSucc 15918879, Int.negSucc 18504557, Int.negSucc 10167745, Int.negSucc 2075381, Int.negSucc 1914390, Int.negSucc 225933, Int.negSucc 235857, Int.negSucc 34936,
    Int.negSucc 23179, Int.negSucc 5280, Int.negSucc 2365, Int.negSucc 749, Int.negSucc 257, Int.negSucc 82, Int.negSucc 22, Int.negSucc 6
]
]

private def c2_LL_3_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 3826183305743172, Int.ofNat 6835136641699862, Int.negSucc 4748472416151591, Int.ofNat 2298994476822638, Int.negSucc 459328791946251, Int.negSucc 291456894595561, Int.ofNat 228441980461027, Int.negSucc 76982937193814,
    Int.ofNat 287114125941725, Int.negSucc 606422786062167, Int.ofNat 486641938007597, Int.ofNat 103582617779909, Int.negSucc 556445191733350, Int.ofNat 402502913079666, Int.ofNat 87049725078950, Int.negSucc 311668360018659,
    Int.ofNat 124150850446457, Int.ofNat 115106806278461, Int.negSucc 118434429683539, Int.negSucc 11527725718417, Int.ofNat 60767752760728, Int.negSucc 11264193361115, Int.negSucc 20036136882665, Int.negSucc 4960746213809,
    Int.ofNat 18106166121893, Int.ofNat 9722630503969, Int.negSucc 28154004922816, Int.ofNat 2610728214516, Int.ofNat 26307460982856, Int.negSucc 12910427009425, Int.negSucc 15354261988840, Int.ofNat 14445828952718,
    Int.ofNat 5517499360248, Int.negSucc 11315175332445, Int.negSucc 659855598976, Int.ofNat 7428806733390, Int.negSucc 598862525480, Int.negSucc 4261223549061, Int.ofNat 486164222800, Int.ofNat 2137970107979,
    Int.negSucc 197141987939, Int.negSucc 941047209876, Int.ofNat 38056537738, Int.ofNat 369736330275, Int.ofNat 15702196969, Int.negSucc 134917479086, Int.negSucc 24337385294, Int.ofNat 50369510819,
    Int.ofNat 18580371816, Int.negSucc 23442714989, Int.negSucc 8945053197, Int.ofNat 14650421869, Int.negSucc 131591748, Int.negSucc 9249428859, Int.ofNat 4615777269, Int.ofNat 4417949835,
    Int.negSucc 3221483290, Int.negSucc 1158560698, Int.ofNat 191060191, Int.negSucc 225086823, Int.ofNat 505129722, Int.ofNat 248165868, Int.negSucc 36513053, Int.ofNat 8701406,
    Int.negSucc 35451146, Int.negSucc 16502188, Int.negSucc 4501134, Int.negSucc 4068611, Int.negSucc 380551, Int.negSucc 561967, Int.negSucc 61361, Int.negSucc 57157,
    Int.negSucc 10385, Int.negSucc 5476, Int.negSucc 1591, Int.negSucc 601, Int.negSucc 201, Int.negSucc 57, Int.negSucc 17, Int.negSucc 3
],
  [
    Int.ofNat 263549149394134, Int.negSucc 399653403140491, Int.ofNat 96408598353250, Int.ofNat 197678291690731, Int.negSucc 332466081187625, Int.ofNat 297265381998112, Int.negSucc 209163426481328, Int.ofNat 162200898271079,
    Int.negSucc 108658469989198, Int.negSucc 64071609645764, Int.ofNat 310021800736202, Int.negSucc 386456563210219, Int.ofNat 146772458465209, Int.ofNat 203878167205138, Int.negSucc 304319677811027, Int.ofNat 88651157578721,
    Int.ofNat 150079568884731, Int.negSucc 152880262028341, Int.negSucc 2973203660698, Int.ofNat 87732565983505, Int.negSucc 37833426104941, Int.negSucc 25696552110094, Int.ofNat 14088349896202, Int.ofNat 19964528340170,
    Int.negSucc 7063002266838, Int.negSucc 29540128478112, Int.ofNat 24268927539135, Int.ofNat 18429007165409, Int.negSucc 31622625449354, Int.ofNat 811005102727, Int.ofNat 22815552243965, Int.negSucc 9718445022656,
    Int.negSucc 11572673596376, Int.ofNat 8275226596347, Int.ofNat 5207302360968, Int.negSucc 4083713037527, Int.negSucc 2648460356239, Int.ofNat 1319803441057, Int.ofNat 1546702529755, Int.negSucc 236984170786,
    Int.negSucc 896237808724, Int.negSucc 25201861549, Int.ofNat 481789717824, Int.ofNat 43471977371, Int.negSucc 243666720149, Int.negSucc 22459085992, Int.ofNat 121150110145, Int.ofNat 4876175102,
    Int.negSucc 61552147470, Int.ofNat 6234606611, Int.ofNat 31082580114, Int.negSucc 11027707265, Int.negSucc 13284462487, Int.ofNat 8945644432, Int.ofNat 3235460589, Int.negSucc 2858329295,
    Int.ofNat 702282749, Int.negSucc 1048398887, Int.negSucc 1072271995, Int.ofNat 833259333, Int.ofNat 307227656, Int.ofNat 53453943, Int.ofNat 80509071, Int.negSucc 60692803,
    Int.negSucc 20729279, Int.negSucc 10087288, Int.negSucc 8008017, Int.negSucc 644422, Int.negSucc 1280012, Int.negSucc 90886, Int.negSucc 139203, Int.negSucc 19093,
    Int.negSucc 12783, Int.negSucc 3185, Int.negSucc 1347, Int.negSucc 454, Int.negSucc 142, Int.negSucc 45, Int.negSucc 10, Int.negSucc 3
],
  [
    Int.ofNat 840740442876, Int.negSucc 9621225268222, Int.ofNat 21032047553707, Int.negSucc 12807782352745, Int.negSucc 25301690497905, Int.ofNat 77940789396637, Int.negSucc 122139795575008, Int.ofNat 152075029096326,
    Int.negSucc 173389814399124, Int.ofNat 164854083776518, Int.negSucc 73730486017222, Int.negSucc 101493282021070, Int.ofNat 242816819323583, Int.negSucc 199722338204578, Int.negSucc 11695122213194, Int.ofNat 185345029017754,
    Int.negSucc 152312349327266, Int.negSucc 14010109170256, Int.ofNat 109238464301546, Int.negSucc 57463584606362, Int.negSucc 29560568831258, Int.ofNat 35436445438396, Int.ofNat 13211011476746, Int.negSucc 24566843014811,
    Int.negSucc 16394354998013, Int.ofNat 37352014328705, Int.negSucc 853204811597, Int.negSucc 37241913834272, Int.ofNat 21941650927963, Int.ofNat 19852692874208, Int.negSucc 26542889940289, Int.negSucc 2963807012442,
    Int.ofNat 18005635494616, Int.negSucc 4384898667103, Int.negSucc 8121679901321, Int.ofNat 4733539291013, Int.ofNat 2461969262865, Int.negSucc 2877407124198, Int.negSucc 428870848454, Int.ofNat 1286810100807,
    Int.ofNat 1789849999, Int.negSucc 439021974954, Int.ofNat 7356758725, Int.ofNat 100293100145, Int.ofNat 21977181425, Int.ofNat 676643753, Int.negSucc 31737648620, Int.negSucc 16110147621,
    Int.ofNat 29058809991, Int.ofNat 8209923750, Int.negSucc 20385560311, Int.ofNat 1486172578, Int.ofNat 8813036491, Int.negSucc 5704996374, Int.ofNat 556621636, Int.ofNat 4570494594,
    Int.negSucc 3048889882, Int.negSucc 1815840172, Int.ofNat 960582344, Int.ofNat 73331956, Int.ofNat 280592228, Int.ofNat 213867057, Int.negSucc 86658034, Int.negSucc 11878664,
    Int.negSucc 22315038, Int.negSucc 14254335, Int.negSucc 1259722, Int.negSucc 2769527, Int.negSucc 94880, Int.negSucc 330022, Int.negSucc 31380, Int.negSucc 30179,
    Int.negSucc 6037, Int.negSucc 2945, Int.negSucc 957, Int.negSucc 329, Int.negSucc 111, Int.negSucc 28, Int.negSucc 8, Int.negSucc 2
],
  [
    Int.ofNat 39628560715198, Int.negSucc 78269976441576, Int.ofNat 75285400994770, Int.negSucc 71298081012105, Int.ofNat 62910894403124, Int.negSucc 45548606226931, Int.ofNat 16004818664967, Int.ofNat 23761352868925,
    Int.negSucc 70349290616581, Int.ofNat 119363917278052, Int.negSucc 151481695957526, Int.ofNat 127929275239801, Int.negSucc 20905917661802, Int.negSucc 121065894558199, Int.ofNat 185328585424093, Int.negSucc 101784855993375,
    Int.negSucc 51722877546870, Int.ofNat 124508482727469, Int.negSucc 62635585706698, Int.negSucc 34486585056508, Int.ofNat 50006629554685, Int.ofNat 5860353941362, Int.negSucc 37771761799878, Int.ofNat 400033939906,
    Int.ofNat 43453509704497, Int.negSucc 25305803085349, Int.negSucc 28023351987477, Int.ofNat 41201553334044, Int.ofNat 1418523693332, Int.negSucc 33682991794827, Int.ofNat 13938023533665, Int.ofNat 17246364162430,
    Int.negSucc 15907747091198, Int.negSucc 5562303923700, Int.ofNat 11948752753380, Int.ofNat 765758137541, Int.negSucc 7324617651020, Int.ofNat 265626044865, Int.ofNat 3888356692736, Int.negSucc 178247039130,
    Int.negSucc 1830226958954, Int.ofNat 13119530128, Int.ofNat 782626826590, Int.ofNat 49438115030, Int.negSucc 316932833816, Int.negSucc 51020152969, Int.ofNat 131124615675, Int.ofNat 33736612091,
    Int.negSucc 61951080223, Int.negSucc 14342264667, Int.ofNat 34444121342, Int.negSucc 904621551, Int.negSucc 18710986553, Int.ofNat 7428511702, Int.ofNat 7412593052, Int.negSucc 4993338861,
    Int.negSucc 1119979836, Int.ofNat 447250698, Int.negSucc 703849285, Int.ofNat 689962286, Int.ofNat 368319828, Int.negSucc 86103841, Int.ofNat 32016687, Int.negSucc 46419028,
    Int.negSucc 21919286, Int.negSucc 3049122, Int.negSucc 5654016, Int.negSucc 6490, Int.negSucc 753812, Int.negSucc 40809, Int.negSucc 71389, Int.negSucc 10799,
    Int.negSucc 6409, Int.negSucc 1887, Int.negSucc 719, Int.negSucc 255, Int.negSucc 70, Int.negSucc 22, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.ofNat 40303286926038, Int.negSucc 81479427324445, Int.ofNat 84788463988463, Int.negSucc 88885969220019, Int.ofNat 93750137772092, Int.negSucc 96119082593102, Int.ofNat 93772168747333, Int.negSucc 80675783450222,
    Int.ofNat 54462908446487, Int.negSucc 10630279183587, Int.negSucc 47886795255898, Int.ofNat 110740857411471, Int.negSucc 143654583806042, Int.ofNat 109682266296657, Int.negSucc 6217241585732, Int.negSucc 99653765434049,
    Int.ofNat 120541936180629, Int.negSucc 42686520485286, Int.negSucc 48799733546528, Int.ofNat 59137710747862, Int.ofNat 1911340045030, Int.negSucc 45094315939499, Int.ofNat 13741018457660, Int.ofNat 43746094864434,
    Int.negSucc 44473207205405, Int.negSucc 13495818290874, Int.ofNat 53825626623370, Int.negSucc 23853346625546, Int.negSucc 29923876376624, Int.ofNat 34558855359567, Int.ofNat 3358192805746, Int.negSucc 24754115555718,
    Int.ofNat 7330336494067, Int.ofNat 12875832918417, Int.negSucc 6581521866884, Int.negSucc 5988656806822, Int.ofNat 3266217365643, Int.ofNat 2909613649904, Int.negSucc 1141203139193, Int.negSucc 1516810137518,
    Int.ofNat 297983652660, Int.ofNat 799527686032, Int.negSucc 57891588737, Int.negSucc 411315968263, Int.ofNat 11092269668, Int.ofNat 208082085819, Int.negSucc 11065200935, Int.negSucc 105140246771,
    Int.ofNat 18038236038, Int.ofNat 50977605971, Int.negSucc 20658119692, Int.negSucc 19749187885, Int.ofNat 15093652728, Int.ofNat 3021806913, Int.negSucc 4986319433, Int.ofNat 2488319549,
    Int.negSucc 1222268364, Int.negSucc 1969671533, Int.ofNat 1229576152, Int.ofNat 384146805, Int.ofNat 629626, Int.ofNat 140813082, Int.negSucc 87262118, Int.negSucc 25912574,
    Int.negSucc 8202972, Int.negSucc 10781028, Int.ofNat 266494, Int.negSucc 1649154, Int.negSucc 21297, Int.negSucc 166651, Int.negSucc 17801, Int.negSucc 14101,
    Int.negSucc 3505, Int.negSucc 1501, Int.negSucc 543, Int.negSucc 163, Int.negSucc 55, Int.negSucc 12, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.negSucc 5864204234975, Int.ofNat 9916950637491, Int.negSucc 3492646478255, Int.negSucc 6735217209300, Int.ofNat 21757857457723, Int.negSucc 40258076798547, Int.ofNat 62074278630273, Int.negSucc 83469039353904,
    Int.ofNat 100773205158263, Int.negSucc 106232505749300, Int.ofNat 92971644461918, Int.negSucc 53464823304555, Int.negSucc 9779803680101, Int.ofNat 77099134953841, Int.negSucc 109363436073226, Int.ofNat 76215031766179,
    Int.ofNat 4772352001434, Int.negSucc 67556506613218, Int.ofNat 55202480796072, Int.ofNat 11674878543354, Int.negSucc 54596662245248, Int.ofNat 22982172570834, Int.ofNat 42032906985408, Int.negSucc 57497419236975,
    Int.ofNat 2166310132051, Int.ofNat 56649709532181, Int.negSucc 45024324940869, Int.negSucc 17697599087471, Int.ofNat 48953137761054, Int.negSucc 16517621523090, Int.negSucc 26924525278717, Int.ofNat 24397677422068,
    Int.ofNat 6632329797053, Int.negSucc 16481581823693, Int.ofNat 2107148626952, Int.ofNat 7484578709773, Int.negSucc 3188274033713, Int.negSucc 2567943172857, Int.ofNat 1944251745375, Int.ofNat 760973632490,
    Int.negSucc 824228448084, Int.negSucc 260601153530, Int.ofNat 258018454720, Int.ofNat 134456186676, Int.negSucc 51522687700, Int.negSucc 89542768187, Int.ofNat 625054658, Int.ofNat 61826491035,
    Int.negSucc 658524480, Int.negSucc 38283617136, Int.ofNat 9848978824, Int.ofNat 16291430652, Int.negSucc 12911077994, Int.negSucc 382347859, Int.ofNat 8607449959, Int.negSucc 4266459081,
    Int.negSucc 2869587080, Int.ofNat 1635802843, Int.negSucc 45274236, Int.ofNat 268828233, Int.ofNat 330295789, Int.negSucc 142544672, Int.negSucc 12329425, Int.negSucc 21442347,
    Int.negSucc 18868526, Int.ofNat 718088, Int.negSucc 3444829, Int.ofNat 99406, Int.negSucc 378647, Int.negSucc 25094, Int.negSucc 31487, Int.negSucc 6175,
    Int.negSucc 3037, Int.negSucc 1077, Int.negSucc 356, Int.negSucc 129, Int.negSucc 29, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 45377994831487, Int.ofNat 90976322005129, Int.negSucc 89969482861158, Int.ofNat 88478796470677, Int.negSucc 83829841545506, Int.ofNat 76066358843647, Int.negSucc 61833706635163, Int.ofNat 41483242758279,
    Int.negSucc 12901047282438, Int.negSucc 20175934563446, Int.ofNat 54353925233704, Int.negSucc 78785029642094, Int.ofNat 82910456420864, Int.negSucc 56138948635606, Int.ofNat 2986574696441, Int.ofNat 50307127819958,
    Int.negSucc 65990555262691, Int.ofNat 25376769365167, Int.ofNat 37681692554835, Int.negSucc 63448529097760, Int.ofNat 19932229922198, Int.ofNat 49717885093620, Int.negSucc 69817432804763, Int.ofNat 15420268981659,
    Int.ofNat 56132345824147, Int.negSucc 62271976062706, Int.ofNat 348375423258, Int.ofNat 52685199219762, Int.negSucc 36894513868147, Int.negSucc 18363386374580, Int.ofNat 36660412598231, Int.negSucc 5656346823580,
    Int.negSucc 20971449219127, Int.ofNat 12768465527491, Int.ofNat 8225677170034, Int.negSucc 10690113182386, Int.negSucc 2317024661111, Int.ofNat 6531684963520, Int.ofNat 516957538605, Int.negSucc 3316595301727,
    Int.negSucc 169620524334, Int.ofNat 1489048425182, Int.ofNat 125888974868, Int.negSucc 624222686969, Int.negSucc 98850012342, Int.ofNat 262743776381, Int.ofNat 62453911900, Int.negSucc 122065730790,
    Int.negSucc 27341469237, Int.ofNat 64631903620, Int.ofNat 1073862187, Int.negSucc 33444016050, Int.ofNat 10559624437, Int.ofNat 12566405038, Int.negSucc 7951300539, Int.negSucc 1529066496,
    Int.ofNat 1333551946, Int.negSucc 1250856513, Int.ofNat 823571913, Int.ofNat 549561478, Int.negSucc 189238745, Int.ofNat 46308047, Int.negSucc 51037559, Int.negSucc 29329517,
    Int.ofNat 856095, Int.negSucc 6852220, Int.ofNat 479952, Int.negSucc 829858, Int.negSucc 22513, Int.negSucc 70715, Int.negSucc 10351, Int.negSucc 6084,
    Int.negSucc 1993, Int.negSucc 733, Int.negSucc 281, Int.negSucc 70, Int.negSucc 23, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 9143628512681, Int.ofNat 20266097583606, Int.negSucc 23977921742752, Int.ofNat 31307293426526, Int.negSucc 39647977526330, Int.ofNat 50004387042482, Int.negSucc 58924999498999, Int.ofNat 65719033819377,
    Int.negSucc 66041639901263, Int.ofNat 57850166735491, Int.negSucc 38534629819085, Int.ofNat 8949359609400, Int.ofNat 24666741786092, Int.negSucc 51689029154220, Int.ofNat 55045440124934, Int.negSucc 27329743325618,
    Int.negSucc 24246969808252, Int.ofNat 63972219753732, Int.negSucc 56743065389508, Int.negSucc 2803118525605, Int.ofNat 68831118225151, Int.negSucc 78099116943572, Int.ofNat 16571494305501, Int.ofNat 62111579315270,
    Int.negSucc 77771703757389, Int.ofNat 16352106476857, Int.ofNat 52955574686308, Int.negSucc 56348633809219, Int.negSucc 1594721796788, Int.ofNat 42411863243170, Int.negSucc 23207815451995, Int.negSucc 15809630674065,
    Int.ofNat 22627412358981, Int.ofNat 1232763856586, Int.negSucc 14471347458727, Int.ofNat 2232018075918, Int.ofNat 7813049095908, Int.negSucc 1654011616872, Int.negSucc 3922648669100, Int.ofNat 736120352678,
    Int.ofNat 1895833478872, Int.negSucc 256422952735, Int.negSucc 894907079727, Int.ofNat 83181055281, Int.ofNat 420243447941, Int.negSucc 38583456420, Int.negSucc 199486090362, Int.ofNat 34263350608,
    Int.ofNat 92467918880, Int.negSucc 34311329298, Int.negSucc 35167906988, Int.ofNat 25338639119, Int.ofNat 5560721735, Int.negSucc 9839789672, Int.ofNat 4130244588, Int.negSucc 539784555,
    Int.negSucc 3203191890, Int.ofNat 1702193370, Int.ofNat 603318305, Int.negSucc 164099059, Int.ofNat 190126044, Int.negSucc 108267129, Int.negSucc 37547815, Int.negSucc 1156008,
    Int.negSucc 12924679, Int.ofNat 1401936, Int.negSucc 1747065, Int.ofNat 22899, Int.negSucc 157280, Int.negSucc 16350, Int.negSucc 12295, Int.negSucc 3471,
    Int.negSucc 1423, Int.negSucc 571, Int.negSucc 157, Int.negSucc 55, Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_3_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 20169657922936, Int.negSucc 39432135320220, Int.ofNat 36786124406632, Int.negSucc 31946671224211, Int.ofNat 24593257592372, Int.negSucc 14342043842749, Int.ofNat 983252302902, Int.ofNat 14693237692553,
    Int.negSucc 31548143944099, Int.ofNat 46021689041903, Int.negSucc 54580837253071, Int.ofNat 51211703212552, Int.negSucc 33182224811213, Int.negSucc 374842687594, Int.ofNat 40005588887801, Int.negSucc 69583934924130,
    Int.ofNat 67260615694108, Int.negSucc 23963079930139, Int.negSucc 43036060505449, Int.ofNat 90031662258906, Int.negSucc 75026013748810, Int.ofNat 1324227401464, Int.ofNat 75862469505189, Int.negSucc 87636181844596,
    Int.ofNat 22330172461354, Int.ofNat 56665279161820, Int.negSucc 71889873662920, Int.ofNat 13880389840996, Int.ofNat 45018761110273, Int.negSucc 41915657069496, Int.negSucc 4738564676578, Int.ofNat 30995360282195,
    Int.negSucc 12093452777674, Int.negSucc 13346806863473, Int.ofNat 11020407030906, Int.ofNat 3517555418817, Int.negSucc 5862985334148, Int.negSucc 386114705063, Int.ofNat 2450944313581, Int.negSucc 80833503206,
    Int.negSucc 962245477911, Int.ofNat 2624518944, Int.ofNat 416238386393, Int.ofNat 51333698671, Int.negSucc 213708251405, Int.negSucc 43462791167, Int.ofNat 124898181227, Int.ofNat 14458967464,
    Int.negSucc 73075037497, Int.ofNat 10322108416, Int.ofNat 33530846578, Int.negSucc 19418908897, Int.negSucc 5567241602, Int.ofNat 14041566171, Int.negSucc 4822331826, Int.negSucc 4910660536,
    Int.ofNat 2732333182, Int.ofNat 97606714, Int.ofNat 54595913, Int.ofNat 453918634, Int.negSucc 202874929, Int.negSucc 29968638, Int.negSucc 9975976, Int.negSucc 22937729,
    Int.ofNat 3246840, Int.negSucc 3530471, Int.ofNat 196926, Int.negSucc 341367, Int.negSucc 23291, Int.negSucc 25327, Int.negSucc 5738, Int.negSucc 2642,
    Int.negSucc 1081, Int.negSucc 329, Int.negSucc 124, Int.negSucc 24, Int.negSucc 8, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31633330110788, Int.negSucc 63349854854676, Int.ofNat 64287926461696, Int.negSucc 64788204743649, Int.ofNat 64791859357680, Int.negSucc 62456133398214, Int.ofNat 56858752808647, Int.negSucc 46041103261307,
    Int.ofNat 28867482746428, Int.negSucc 5087802527231, Int.negSucc 24206607583086, Int.ofNat 53988580060238, Int.negSucc 77882927007106, Int.ofNat 84702765353915, Int.negSucc 67282361043864, Int.ofNat 21690829526975,
    Int.ofNat 39324644397165, Int.negSucc 90942696114289, Int.ofNat 100686416147484, Int.negSucc 52973667332879, Int.negSucc 29920529935404, Int.ofNat 95175510039904, Int.negSucc 89989085888860, Int.ofNat 16739430859809,
    Int.ofNat 64398308051876, Int.negSucc 81765189841489, Int.ofNat 22538496106553, Int.ofNat 46256521743683, Int.negSucc 55728362404129, Int.ofNat 6673747555816, Int.ofNat 36254580743250, Int.negSucc 25864472963257,
    Int.negSucc 9176255925202, Int.ofNat 20126029557399, Int.negSucc 4219234675994, Int.negSucc 10027881523124, Int.ofNat 6273331815100, Int.ofNat 3903325629091, Int.negSucc 4272031934166, Int.negSucc 1405362921019,
    Int.ofNat 2194720878318, Int.ofNat 573069351513, Int.negSucc 978375118168, Int.negSucc 285755663760, Int.ofNat 420357789198, Int.ofNat 152758910531, Int.negSucc 195611365767, Int.negSucc 70906927749,
    Int.ofNat 104616811428, Int.ofNat 17083342084, Int.negSucc 56249413933, Int.ofNat 9717014855, Int.ofNat 22891173223, Int.negSucc 11557361235, Int.negSucc 3984012182, Int.ofNat 3342373532,
    Int.negSucc 1485362489, Int.ofNat 648463346, Int.ofNat 817973003, Int.negSucc 331625720, Int.ofNat 22614238, Int.negSucc 35045379, Int.negSucc 37767183, Int.ofNat 6297908,
    Int.negSucc 6855172, Int.ofNat 690337, Int.negSucc 715723, Int.negSucc 25744, Int.negSucc 53010, Int.negSucc 9150, Int.negSucc 4759, Int.negSucc 1904,
    Int.negSucc 647, Int.negSucc 265, Int.negSucc 56, Int.negSucc 19, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4465081754350, Int.negSucc 10986663741366, Int.ofNat 15904564749639, Int.negSucc 24962400198163, Int.ofNat 36538491897097, Int.negSucc 51739701788586, Int.ofNat 67633209807180, Int.negSucc 84403073126584,
    Int.ofNat 96710258423334, Int.negSucc 103226818881344, Int.ofNat 96626767830847, Int.negSucc 75956264407540, Int.ofNat 37040632476333, Int.ofNat 13920626659781, Int.negSucc 68389428010596, Int.ofNat 107972009424065,
    Int.negSucc 113760498624501, Int.ofNat 75574336697791, Int.ofNat 38558994486, Int.negSucc 77247763815526, Int.ofNat 114306014910306, Int.negSucc 81062177674765, Int.negSucc 3278198997805, Int.ofNat 78728549673948,
    Int.negSucc 88264278309836, Int.ofNat 24565928622698, Int.ofNat 48700745179739, Int.negSucc 64504014656139, Int.ofNat 16564501438117, Int.ofNat 36827218229385, Int.negSucc 36502305352059, Int.negSucc 2509932257806,
    Int.ofNat 25206566168592, Int.negSucc 12224880804383, Int.negSucc 10882333857736, Int.ofNat 12477132285637, Int.ofNat 3244147866336, Int.negSucc 8185589128951, Int.negSucc 647157543988, Int.ofNat 4358911512037,
    Int.ofNat 72836462527, Int.negSucc 2065779176269, Int.negSucc 5273081438, Int.ofNat 929067694973, Int.negSucc 4253054815, Int.negSucc 417632937642, Int.ofNat 23564514311, Int.ofNat 188832407021,
    Int.negSucc 39544778846, Int.negSucc 76390655326, Int.ofNat 37100995400, Int.ofNat 18916425912, Int.negSucc 18735055625, Int.ofNat 2898347249, Int.ofNat 2393626606, Int.negSucc 4452415220,
    Int.ofNat 1820726673, Int.ofNat 1121490521, Int.negSucc 458112949, Int.ofNat 170578223, Int.negSucc 92335097, Int.negSucc 56194340, Int.ofNat 10189140, Int.negSucc 12806931,
    Int.ofNat 1873739, Int.negSucc 1442293, Int.negSucc 5153, Int.negSucc 111147, Int.negSucc 14322, Int.negSucc 8494, Int.negSucc 3129, Int.negSucc 1194,
    Int.negSucc 526, Int.negSucc 124, Int.negSucc 44, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 60923204868485, Int.ofNat 121023896834682, Int.negSucc 120763154715740, Int.ofNat 117964331725299, Int.negSucc 113907732609789, Int.ofNat 104774089826713, Int.negSucc 91116255168991, Int.ofNat 69239469149671,
    Int.negSucc 40061159341093, Int.ofNat 2379326073179, Int.ofNat 39999602622193, Int.negSucc 82212299660425, Int.ofNat 115545591194170, Int.negSucc 128992553995714, Int.ofNat 114477004053757, Int.negSucc 66961833220603,
    Int.negSucc 3275602471708, Int.ofNat 76887950653095, Int.negSucc 120995982413881, Int.ofNat 111708632622489, Int.negSucc 46623004457153, Int.negSucc 42267566712529, Int.ofNat 99691752527453, Int.negSucc 88291678347741,
    Int.ofNat 15555189439111, Int.ofNat 58070966598864, Int.negSucc 72373945447048, Int.ofNat 22934141600811, Int.ofNat 36510065389467, Int.negSucc 45352339736086, Int.ofNat 6584309565000, Int.ofNat 26214995415928,
    Int.negSucc 20180385817150, Int.negSucc 6918071978354, Int.ofNat 16014697021413, Int.negSucc 894984037481, Int.negSucc 9043371011515, Int.ofNat 2022962862136, Int.ofNat 4386411820876, Int.negSucc 1367110354839,
    Int.negSucc 1989967913207, Int.ofNat 732613007636, Int.ofNat 877637901019, Int.negSucc 382161043885, Int.negSucc 376292118701, Int.ofNat 215102715834, Int.ofNat 144995870436, Int.negSucc 128226636722,
    Int.negSucc 34106284877, Int.ofNat 67237871052, Int.negSucc 11889575954, Int.negSucc 20935953011, Int.ofNat 17922965128, Int.negSucc 1820369285, Int.negSucc 8253247509, Int.ofNat 3693206298,
    Int.ofNat 959129922, Int.negSucc 485045337, Int.ofNat 482461700, Int.negSucc 204431213, Int.negSucc 71341110, Int.ofNat 12803277, Int.negSucc 23033928, Int.ofNat 4379371,
    Int.negSucc 2790454, Int.ofNat 88568, Int.negSucc 229476, Int.negSucc 22268, Int.negSucc 15364, Int.negSucc 4820, Int.negSucc 2067, Int.negSucc 972,
    Int.negSucc 255, Int.negSucc 99, Int.negSucc 14, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3541161572194, Int.ofNat 9330756187166, Int.negSucc 16574971314255, Int.ofNat 28218395883918, Int.negSucc 44451744365676, Int.ofNat 64135938205369, Int.negSucc 86317392616366, Int.ofNat 108383339974579,
    Int.negSucc 127195805740488, Int.ofNat 138152060313783, Int.negSucc 136259608244019, Int.ofNat 117120460417898, Int.negSucc 78298289450367, Int.ofNat 22564257385963, Int.ofNat 41861546235369, Int.negSucc 98798644365736,
    Int.ofNat 129955506388541, Int.negSucc 118797145240541, Int.ofNat 63633545461969, Int.ofNat 18024135212466, Int.negSucc 89326206961019, Int.ofNat 111486034690344, Int.negSucc 69954807508123, Int.negSucc 11043634565210,
    Int.ofNat 74915862478917, Int.negSucc 76785835400578, Int.ofNat 20129352813480, Int.ofNat 41979336223098, Int.negSucc 53486092616017, Int.ofNat 14212225078547, Int.ofNat 27183186562080, Int.negSucc 28998745239700,
    Int.negSucc 370541461468, Int.ofNat 18190124332024, Int.negSucc 7992830567056, Int.negSucc 6611875537725, Int.ofNat 6481252854745, Int.ofNat 1228592125811, Int.negSucc 3550589037205, Int.ofNat 204279910177,
    Int.ofNat 1711899927594, Int.negSucc 314585656801, Int.negSucc 821821854473, Int.ofNat 209553542851, Int.ofNat 407302977101, Int.negSucc 140165566856, Int.negSucc 196425075261, Int.ofNat 105884186682,
    Int.ofNat 75062268688, Int.negSucc 74744935191, Int.negSucc 8982643434, Int.ofNat 38566450147, Int.negSucc 11174840266, Int.negSucc 10701227682, Int.ofNat 6118622202, Int.negSucc 373719444,
    Int.negSucc 224540779, Int.ofNat 1021355332, Int.negSucc 397008749, Int.negSucc 64447341, Int.ofNat 8507780, Int.negSucc 39851079, Int.ofNat 9146464, Int.negSucc 5191056,
    Int.ofNat 371107, Int.negSucc 459986, Int.negSucc 34199, Int.negSucc 28564, Int.negSucc 7043, Int.negSucc 3373, Int.negSucc 1675, Int.negSucc 494,
    Int.negSucc 207, Int.negSucc 33, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 72943963298295, Int.negSucc 146415689468011, Int.ofNat 145812810529068, Int.negSucc 145278278935608, Int.ofNat 141748113142690, Int.negSucc 135406627329092, Int.ofNat 122713432871888, Int.negSucc 103267156676377,
    Int.ofNat 74461051053748, Int.negSucc 36918493294939, Int.negSucc 8043887908379, Int.ofNat 56081334412981, Int.negSucc 98983528599432, Int.ofNat 128275505219306, Int.negSucc 131968642381239, Int.ofNat 106019292221187,
    Int.negSucc 49482991525574, Int.negSucc 21920964194871, Int.ofNat 86139856915384, Int.negSucc 115254602899805, Int.ofNat 92359912521571, Int.negSucc 26913194995079, Int.negSucc 49540153095257, Int.ofNat 89032627166517,
    Int.negSucc 68503912000221, Int.ofNat 4424079128627, Int.ofNat 53529467193720, Int.negSucc 57766380971240, Int.ofNat 14392990231053, Int.ofNat 31101944612290, Int.negSucc 36846763191698, Int.ofNat 4479931216568,
    Int.ofNat 21241017604431, Int.negSucc 15514114395348, Int.negSucc 3423562438679, Int.ofNat 11572270939484, Int.negSucc 3857137621240, Int.negSucc 5816868695987, Int.ofNat 4188607580022, Int.ofNat 2449734244276,
    Int.negSucc 2640388728725, Int.negSucc 992243451099, Int.ofNat 1365994089538, Int.ofNat 408107517606, Int.negSucc 665416251273, Int.negSucc 150245228305, Int.ofNat 326048061881, Int.ofNat 23157263115,
    Int.negSucc 151966818499, Int.ofNat 27639742355, Int.ofNat 54064277863, Int.negSucc 26633970186, Int.negSucc 7555663311, Int.ofNat 8400505326, Int.negSucc 3777304141, Int.ofNat 624875735,
    Int.ofNat 1786944268, Int.negSucc 690084621, Int.ofNat 4248701, Int.negSucc 14132661, Int.negSucc 66160848, Int.ofNat 17353599, Int.negSucc 9311912, Int.ofNat 1078496,
    Int.negSucc 887194, Int.negSucc 50176, Int.negSucc 54529, Int.negSucc 10009, Int.negSucc 5227, Int.negSucc 2674, Int.negSucc 900, Int.negSucc 409,
    Int.negSucc 72, Int.negSucc 25, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10143397474429, Int.ofNat 18215359877769, Int.negSucc 11106642666873, Int.negSucc 76924781744, Int.ofNat 16373207600505, Int.negSucc 35965926817360, Int.ofNat 59663580567771, Int.negSucc 83579835470157,
    Int.ofNat 107558902689880, Int.negSucc 124757991035784, Int.ofNat 133998045691427, Int.negSucc 126921683955778, Int.ofNat 103964800537194, Int.negSucc 61260559516694, Int.ofNat 6558282867545, Int.ofNat 51760660179509,
    Int.negSucc 97472555563935, Int.ofNat 114011328913973, Int.negSucc 93826437696009, Int.ofNat 37444652459231, Int.ofNat 30376552212480, Int.negSucc 81676631468850, Int.ofNat 87007716066764, Int.negSucc 43037708666375,
    Int.negSucc 20745697068900, Int.ofNat 64131676663717, Int.negSucc 54199220179473, Int.ofNat 5579438962690, Int.ofNat 37071617063935, Int.negSucc 40142820127552, Int.ofNat 5102372636633, Int.ofNat 24951892096693,
    Int.negSucc 20720753943081, Int.negSucc 1872597103835, Int.ofNat 15649474880147, Int.negSucc 8285044888639, Int.negSucc 7315579484103, Int.ofNat 8271467601643, Int.ofNat 2445679898013, Int.negSucc 5222377181575,
    Int.negSucc 569396786131, Int.ofNat 2673221934426, Int.ofNat 27019277289, Int.negSucc 1226201990079, Int.ofNat 101131692866, Int.ofNat 523921754636, Int.negSucc 119968177833, Int.negSucc 194654779640,
    Int.ofNat 94120470780, Int.ofNat 44684219292, Int.negSucc 46312576694, Int.ofNat 6856868308, Int.ofNat 8934691327, Int.negSucc 9973531318, Int.ofNat 2486638736, Int.ofNat 2615739332,
    Int.negSucc 1084172833, Int.ofNat 206438436, Int.negSucc 74625292, Int.negSucc 104971998, Int.ofNat 30138966, Int.negSucc 16160212, Int.ofNat 2643278, Int.negSucc 1639277,
    Int.negSucc 65298, Int.negSucc 105291, Int.negSucc 14398, Int.negSucc 7804, Int.negSucc 3942, Int.negSucc 1537, Int.negSucc 761, Int.negSucc 149,
    Int.negSucc 57, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62969525836024, Int.ofNat 127181177692299, Int.negSucc 127262182887136, Int.ofNat 129038318886773, Int.negSucc 128115043353896, Int.ofNat 126501340574196, Int.negSucc 119288538639036, Int.ofNat 107794346607996,
    Int.negSucc 87638688358385, Int.ofNat 60377684955558, Int.negSucc 24609472313633, Int.negSucc 15998388407041, Int.ofNat 56831018095398, Int.negSucc 91221618928010, Int.ofNat 109083467174798, Int.negSucc 105563863485212,
    Int.ofNat 74660292371823, Int.negSucc 24701825981588, Int.negSucc 33450651806368, Int.ofNat 77138261123768, Int.negSucc 88302865673839, Int.ofNat 60647768412286, Int.negSucc 4489511788260, Int.negSucc 47292475103822,
    Int.ofNat 66874797554761, Int.negSucc 41298416895563, Int.negSucc 8928584872100, Int.ofNat 42839982940685, Int.negSucc 37917466429563, Int.ofNat 1810104539652, Int.ofNat 27651374196128, Int.negSucc 22827450044970,
    Int.negSucc 1889783737396, Int.ofNat 17787057110601, Int.negSucc 10606076472753, Int.negSucc 7441896578272, Int.ofNat 10671805201095, Int.ofNat 1407280327666, Int.negSucc 6724616774995, Int.ofNat 576922775685,
    Int.ofNat 3350612913137, Int.negSucc 793035996536, Int.negSucc 1427425959744, Int.ofNat 574514104959, Int.ofNat 518481378430, Int.negSucc 349734665873, Int.negSucc 129117592128, Int.ofNat 180128813614,
    Int.negSucc 13837137558, Int.negSucc 62902754446, Int.ofNat 37547974490, Int.ofNat 4826728432, Int.negSucc 18833984790, Int.ofNat 5897420781, Int.ofNat 3050045280, Int.negSucc 1544514008,
    Int.ofNat 655376006, Int.negSucc 201825656, Int.negSucc 158256628, Int.ofNat 48022921, Int.negSucc 27212355, Int.ofNat 5784107, Int.negSucc 2898307, Int.negSucc 61754,
    Int.negSucc 201558, Int.negSucc 21908, Int.negSucc 11501, Int.negSucc 5327, Int.negSucc 2452, Int.negSucc 1326, Int.negSucc 294, Int.negSucc 120,
    Int.negSucc 11, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 16616454296295, Int.negSucc 31497289987770, Int.ofNat 26444482297966, Int.negSucc 17852148331566, Int.ofNat 5745272838267, Int.ofNat 9699898664595, Int.negSucc 28238974229561, Int.ofNat 48467168462895,
    Int.negSucc 69278818433130, Int.ofNat 87242504100045, Int.negSucc 100114514131625, Int.ofNat 102897273738448, Int.negSucc 93763976819101, Int.ofNat 69566515255314, Int.negSucc 33160716305673, Int.negSucc 11218577994634,
    Int.ofNat 52937572627129, Int.negSucc 80490914918854, Int.ofNat 83455691591517, Int.negSucc 57757902954493, Int.ofNat 11928680373801, Int.ofNat 36682932557722, Int.negSucc 64113790296764, Int.ofNat 56713868301461,
    Int.negSucc 18635988405674, Int.negSucc 25980243626740, Int.ofNat 46505520402892, Int.negSucc 31352477904049, Int.negSucc 4864412791521, Int.ofNat 29531599656479, Int.negSucc 22750934491354, Int.negSucc 2391943567074,
    Int.ofNat 18714861216339, Int.negSucc 11664215023657, Int.negSucc 6382349432933, Int.ofNat 11154997971971, Int.negSucc 641396661767, Int.negSucc 6347518750483, Int.ofNat 2361721611539, Int.ofNat 2675309317274,
    Int.negSucc 1932056086670, Int.negSucc 833331327284, Int.ofNat 1169922884601, Int.ofNat 105491303343, Int.negSucc 601456211152, Int.ofNat 120409785354, Int.ofNat 250782516386, Int.negSucc 141040258735,
    Int.negSucc 61429610346, Int.ofNat 85670904028, Int.negSucc 8389267848, Int.negSucc 28565632748, Int.ofNat 11485715998, Int.ofNat 2214372795, Int.negSucc 1989841508, Int.ofNat 1509075397,
    Int.negSucc 433027762, Int.negSucc 224967292, Int.ofNat 70022311, Int.negSucc 44558425, Int.ofNat 11588803, Int.negSucc 4907529, Int.ofNat 4503, Int.negSucc 376055,
    Int.negSucc 35923, Int.negSucc 17283, Int.negSucc 6551, Int.negSucc 3639, Int.negSucc 2161, Int.negSucc 548, Int.negSucc 241, Int.negSucc 23,
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43322744546752, Int.negSucc 86818176617440, Int.ofNat 88188647392482, Int.negSucc 89406366287690, Int.ofNat 90789941782358, Int.negSucc 90501487266270, Int.ofNat 88299030217946, Int.negSucc 82083993081950,
    Int.ofNat 71334811071227, Int.negSucc 54589640925579, Int.ofNat 32035607228347, Int.negSucc 4655305775426, Int.negSucc 25157866679348, Int.ofNat 52372927017296, Int.negSucc 72352920363724, Int.ofNat 77985260735147,
    Int.negSucc 67007710406151, Int.ofNat 38257453173537, Int.ofNat 677886016364, Int.negSucc 38499066947178, Int.ofNat 61236645692773, Int.negSucc 57473743974350, Int.ofNat 29487157032545, Int.ofNat 11290588915149,
    Int.negSucc 41446742249416, Int.ofNat 43836236109969, Int.negSucc 19369161456919, Int.negSucc 15223442494039, Int.ofNat 31814213692552, Int.negSucc 20388108255541, Int.negSucc 4248770806416, Int.ofNat 20069176597769,
    Int.negSucc 12811328378070, Int.negSucc 5442438105537, Int.ofNat 11312966022373, Int.negSucc 3230856819912, Int.negSucc 4672037195210, Int.ofNat 4599516510506, Int.ofNat 539409924021, Int.negSucc 3203783553853,
    Int.ofNat 791174602749, Int.ofNat 1714106042381, Int.negSucc 855861713351, Int.negSucc 758999886477, Int.ofNat 602088527482, Int.ofNat 247019723230, Int.negSucc 341867135702, Int.negSucc 19115208249,
    Int.ofNat 145682137930, Int.negSucc 36708119511, Int.negSucc 35133758900, Int.ofNat 19943654755, Int.negSucc 1233837280, Int.negSucc 2293737965, Int.ofNat 2961102231, Int.negSucc 809945067,
    Int.negSucc 298318318, Int.ofNat 92591887, Int.negSucc 71025784, Int.ofNat 21558881, Int.negSucc 7973607, Int.ofNat 222237, Int.negSucc 676261, Int.negSucc 61987,
    Int.negSucc 27264, Int.negSucc 7286, Int.negSucc 4988, Int.negSucc 3278, Int.negSucc 967, Int.negSucc 458, Int.negSucc 50, Int.negSucc 18,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12792175889626, Int.ofNat 24528231353790, Int.negSucc 21505876704763, Int.ofNat 16182042177934, Int.negSucc 8939876395653, Int.negSucc 937803953480, Int.ofNat 12170151249156, Int.negSucc 25800009175596,
    Int.ofNat 38853104395784, Int.negSucc 52465669720069, Int.ofNat 61546931715964, Int.negSucc 67328668545290, Int.ofNat 63700441453597, Int.negSucc 52945780640190, Int.ofNat 31595775208454, Int.negSucc 4715429183368,
    Int.negSucc 24031168453993, Int.ofNat 47571686294347, Int.negSucc 56506085853943, Int.ofNat 49545766234806, Int.negSucc 23484486895067, Int.negSucc 8852660066845, Int.ofNat 36407101168742, Int.negSucc 45431835585464,
    Int.ofNat 28978657017237, Int.negSucc 313915831852, Int.negSucc 26691146671247, Int.ofNat 32183792940128, Int.negSucc 13460101182018, Int.negSucc 9671002915904, Int.ofNat 22013138680603, Int.negSucc 13213966677483,
    Int.negSucc 6452197738815, Int.ofNat 12844446237560, Int.negSucc 5284057617009, Int.negSucc 3499486743293, Int.ofNat 7026186702264, Int.negSucc 2234731459638, Int.negSucc 4523476984523, Int.ofNat 3262500016872,
    Int.ofNat 2088391880984, Int.negSucc 2360909625667, Int.negSucc 710738981595, Int.ofNat 1314762416175, Int.ofNat 102826177805, Int.negSucc 602457759183, Int.ofNat 90629037415, Int.ofNat 204971834933,
    Int.negSucc 86992905361, Int.negSucc 32431687535, Int.ofNat 31989019242, Int.negSucc 9001738790, Int.negSucc 2304646523, Int.ofNat 5214694952, Int.negSucc 1371551437, Int.negSucc 362931227,
    Int.ofNat 108718937, Int.negSucc 110218196, Int.ofNat 37576858, Int.negSucc 12461583, Int.ofNat 745586, Int.negSucc 1165389, Int.negSucc 107670, Int.negSucc 45462,
    Int.negSucc 7378, Int.negSucc 6245, Int.negSucc 4591, Int.negSucc 1616, Int.negSucc 827, Int.negSucc 100, Int.negSucc 39, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25188422137535, Int.ofNat 49283995215344, Int.negSucc 51330338906281, Int.ofNat 50909920301092, Int.negSucc 53084530462233, Int.ofNat 51964574853236, Int.negSucc 52246323406740, Int.ofNat 48047234190401,
    Int.negSucc 43481968014280, Int.ofNat 33641803253881, Int.negSucc 21856462027022, Int.ofNat 6041697942035, Int.ofNat 11403092218424, Int.negSucc 27722856816435, Int.ofNat 42008943833572, Int.negSucc 46910975379006,
    Int.ofNat 44883480659255, Int.negSucc 29257090597180, Int.ofNat 8022116464779, Int.ofNat 17020225611192, Int.negSucc 35906916309721, Int.ofNat 39500988893364, Int.negSucc 29207029464220, Int.ofNat 3441496179228,
    Int.ofNat 20129774894782, Int.negSucc 31508513434399, Int.ofNat 24885586066873, Int.negSucc 946580119472, Int.negSucc 17811067892992, Int.ofNat 21833387117696, Int.negSucc 9991864523351, Int.negSucc 10085852452229,
    Int.ofNat 15345504999606, Int.negSucc 5318907697743, Int.negSucc 4528474416783, Int.ofNat 9119012129977, Int.negSucc 4149665517538, Int.negSucc 5931430813370, Int.ofNat 5916647983724, Int.ofNat 2349330362243,
    Int.negSucc 4215445125138, Int.negSucc 433309374005, Int.ofNat 2203589003820, Int.negSucc 221080574060, Int.negSucc 895604739360, Int.ofNat 289143242533, Int.ofNat 247497603850, Int.negSucc 165450519809,
    Int.negSucc 13589909696, Int.ofNat 48297710063, Int.negSucc 22853946338, Int.negSucc 1884568810, Int.ofNat 8440729355, Int.negSucc 2145071586, Int.negSucc 393031238, Int.ofNat 107661658,
    Int.negSucc 166383973, Int.ofNat 61761884, Int.negSucc 18779895, Int.ofNat 1810770, Int.negSucc 1920487, Int.negSucc 181360, Int.negSucc 78567, Int.negSucc 7212,
    Int.negSucc 7012, Int.negSucc 5857, Int.negSucc 2550, Int.negSucc 1415, Int.negSucc 194, Int.negSucc 79, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5820340810044, Int.negSucc 11310069744505, Int.ofNat 9567639735814, Int.negSucc 6958539682072, Int.ofNat 3187756234065, Int.ofNat 1957407182310, Int.negSucc 7530667824804, Int.ofNat 14933656118812,
    Int.negSucc 21150405479004, Int.ofNat 29015610223489, Int.negSucc 32969274274540, Int.ofNat 37284307207975, Int.negSucc 34601239980558, Int.ofNat 30408208736280, Int.negSucc 18421136858661, Int.ofNat 4700419255039,
    Int.ofNat 11641056912499, Int.negSucc 26012674946671, Int.ofNat 32323462671894, Int.negSucc 31854179704570, Int.ofNat 17767045617612, Int.negSucc 226519956285, Int.negSucc 18773918235551, Int.ofNat 28981878886301,
    Int.negSucc 22985734886187, Int.ofNat 8395060931530, Int.ofNat 12617720759294, Int.negSucc 22850663560760, Int.ofNat 16124843163849, Int.negSucc 1819800469362, Int.negSucc 14444115224108, Int.ofNat 16063294662375,
    Int.negSucc 2373479949057, Int.negSucc 7791648866308, Int.ofNat 9981362981846, Int.negSucc 3852921895788, Int.negSucc 7387268908738, Int.ofNat 7789415442115, Int.ofNat 2718128141218, Int.negSucc 6048656959668,
    Int.negSucc 48677108845, Int.ofNat 3169771892607, Int.negSucc 700251265938, Int.negSucc 1193466768201, Int.ofNat 580060163069, Int.ofNat 260956026462, Int.negSucc 275261763844, Int.ofNat 26611942253,
    Int.ofNat 69375392972, Int.negSucc 44113064195, Int.negSucc 958267936, Int.ofNat 12726825064, Int.negSucc 3137593667, Int.negSucc 353277908, Int.ofNat 75854863, Int.negSucc 244024790,
    Int.ofNat 96197773, Int.negSucc 27352085, Int.ofNat 3740075, Int.negSucc 3026917, Int.negSucc 289904, Int.negSucc 136354, Int.negSucc 8156, Int.negSucc 6814,
    Int.negSucc 6645, Int.negSucc 3789, Int.negSucc 2291, Int.negSucc 360, Int.negSucc 157, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12702699898992, Int.negSucc 23999070865687, Int.ofNat 25740177265825, Int.negSucc 24515565327929, Int.ofNat 26224909096821, Int.negSucc 24547166340843, Int.ofNat 25276433686254, Int.negSucc 22106746798536,
    Int.ofNat 20427498114425, Int.negSucc 14731803563912, Int.ofNat 9413564745802, Int.negSucc 1258358427364, Int.negSucc 7162768450809, Int.ofNat 15020289993648, Int.negSucc 22515875665979, Int.ofNat 24342204289663,
    Int.negSucc 24298269887312, Int.ofNat 15619190084157, Int.negSucc 5402261225371, Int.negSucc 8536383467401, Int.ofNat 19570019291619, Int.negSucc 22659413589579, Int.ofNat 19368899253486, Int.negSucc 4815082112858,
    Int.negSucc 9156357834706, Int.ofNat 18943527351575, Int.negSucc 18922745729329, Int.ofNat 5127776171528, Int.ofNat 8056159919905, Int.negSucc 15852247942177, Int.ofNat 12346068531255, Int.ofNat 2833146496863,
    Int.negSucc 11250612443549, Int.ofNat 8693365839039, Int.negSucc 1069713484705, Int.negSucc 8520692071165, Int.ofNat 8015218466482, Int.ofNat 3399945254912, Int.negSucc 7389767639258, Int.ofNat 202462724585,
    Int.ofNat 4083426777235, Int.negSucc 1228895366129, Int.negSucc 1478899932117, Int.ofNat 938286647646, Int.ofNat 244462483710, Int.negSucc 413857912593, Int.ofNat 88890165209, Int.ofNat 95347656735,
    Int.negSucc 73070404341, Int.ofNat 441888775, Int.ofNat 18030909258, Int.negSucc 4331094986, Int.negSucc 203648584, Int.negSucc 688621, Int.negSucc 347191323, Int.ofNat 142549669,
    Int.negSucc 38571776, Int.ofNat 6923910, Int.negSucc 4569089, Int.negSucc 435579, Int.negSucc 231355, Int.negSucc 12853, Int.negSucc 5274, Int.negSucc 6357,
    Int.negSucc 5274, Int.negSucc 3501, Int.negSucc 639, Int.negSucc 297, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1037033428907, Int.ofNat 2138074164816, Int.negSucc 1164495126322, Int.ofNat 174908285832, Int.ofNat 1592642115680, Int.negSucc 3768233156014, Int.ofNat 6097350979744, Int.negSucc 9333844267455,
    Int.ofNat 11579657964710, Int.negSucc 15076324719991, Int.ofNat 15900229917220, Int.negSucc 17871951075522, Int.ofNat 15458386812775, Int.negSucc 13651435374579, Int.ofNat 7136547741254, Int.negSucc 923040308297,
    Int.negSucc 7079244845252, Int.ofNat 13930605003320, Int.negSucc 16605740831605, Int.ofNat 16832537939591, Int.negSucc 9195242656368, Int.ofNat 668344607144, Int.ofNat 9940087392464, Int.negSucc 16299514653070,
    Int.ofNat 13895753311280, Int.negSucc 7057051550598, Int.negSucc 5827751370345, Int.ofNat 13591561586399, Int.negSucc 11926695653403, Int.ofNat 4593523681986, Int.ofNat 7749728997764, Int.negSucc 12152531461420,
    Int.ofNat 5090303478436, Int.ofNat 3023158294415, Int.negSucc 8662067262572, Int.ofNat 6281790818915, Int.ofNat 4349681141063, Int.negSucc 7804138336157, Int.ofNat 81468232232, Int.ofNat 4794190269643,
    Int.negSucc 1641213951657, Int.negSucc 1746191150724, Int.ofNat 1306989179407, Int.ofNat 212251401179, Int.negSucc 570841048089, Int.ofNat 167334613921, Int.ofNat 125688472343, Int.negSucc 108488386512,
    Int.ofNat 2151837447, Int.ofNat 24154426173, Int.negSucc 5682668711, Int.ofNat 91202248, Int.negSucc 132603462, Int.negSucc 478489655, Int.ofNat 201624471, Int.negSucc 52739264,
    Int.ofNat 11774252, Int.negSucc 6617924, Int.negSucc 613484, Int.negSucc 377438, Int.negSucc 25148, Int.negSucc 2364, Int.negSucc 4339, Int.negSucc 6831,
    Int.negSucc 5033, Int.negSucc 1090, Int.negSucc 539, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5550630062816, Int.ofNat 10078071595306, Int.negSucc 11106322832559, Int.ofNat 10010552822165, Int.negSucc 10910014959037, Int.ofNat 9486180181101, Int.negSucc 9885540088816, Int.ofNat 7767652420280,
    Int.negSucc 7109912979598, Int.ofNat 4026876365951, Int.negSucc 1854479740953, Int.negSucc 1918452521266, Int.ofNat 5330226046965, Int.negSucc 8401880013601, Int.ofNat 11354748465641, Int.negSucc 11273143003117,
    Int.ofNat 11001010355116, Int.negSucc 6163915256296, Int.ofNat 1503316536933, Int.ofNat 5303821385590, Int.negSucc 10409323652592, Int.ofNat 11637986158024, Int.negSucc 10224678101184, Int.ofNat 2525516455159,
    Int.ofNat 4619070705994, Int.negSucc 10436626037890, Int.ofNat 11366144471897, Int.negSucc 4152160963291, Int.negSucc 3399599347325, Int.ofNat 9521230368686, Int.negSucc 9195174050197, Int.ofNat 300646480440,
    Int.ofNat 6373722778829, Int.negSucc 7267807878683, Int.ofNat 3084910397599, Int.ofNat 5187902013688, Int.negSucc 7060850841904, Int.negSucc 494063216843, Int.ofNat 5147561862740, Int.negSucc 1772425688775,
    Int.negSucc 1989130546454, Int.ofNat 1607461837563, Int.ofNat 189998003967, Int.negSucc 727764821794, Int.ofNat 249250993240, Int.ofNat 158964562855, Int.negSucc 147401299697, Int.ofNat 3883958590,
    Int.ofNat 30746110520, Int.negSucc 7129651606, Int.ofNat 549447062, Int.negSucc 322757223, Int.negSucc 637934080, Int.ofNat 272963706, Int.negSucc 69982342, Int.ofNat 18648601,
    Int.negSucc 9216025, Int.negSucc 810689, Int.negSucc 587299, Int.negSucc 49405, Int.ofNat 1321, Int.negSucc 114, Int.negSucc 8129, Int.negSucc 6769,
    Int.negSucc 1782, Int.negSucc 936, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 822320544937, Int.ofNat 1512577491843, Int.negSucc 1986939251946, Int.ofNat 2270921100753, Int.negSucc 2990218576196, Int.ofNat 3729064877880, Int.negSucc 4518795504543, Int.ofNat 5630391201219,
    Int.negSucc 6145783305888, Int.ofNat 7284827771107, Int.negSucc 6956858660360, Int.ofNat 7428146350403, Int.negSucc 5632775914868, Int.ofNat 4622492409653, Int.negSucc 1298355113811, Int.negSucc 1316616356966,
    Int.ofNat 4743599062484, Int.negSucc 7367942845777, Int.ofNat 7937624979286, Int.negSucc 7655939286941, Int.ofNat 3548672167685, Int.ofNat 437279805405, Int.negSucc 5571316195705, Int.ofNat 8538564660793,
    Int.negSucc 7234448768191, Int.ofNat 3927632935506, Int.ofNat 2936331084309, Int.negSucc 7361489843301, Int.ofNat 7172215428676, Int.negSucc 3669446905486, Int.negSucc 3656608281978, Int.ofNat 7294714650033,
    Int.negSucc 4447708412662, Int.negSucc 421432008060, Int.ofNat 5383244122809, Int.negSucc 5266682084385, Int.negSucc 1364749216078, Int.ofNat 5019941231789, Int.negSucc 1534712334573, Int.negSucc 2184945347039,
    Int.ofNat 1761378084531, Int.ofNat 204004276468, Int.negSucc 860639517485, Int.ofNat 317614525353, Int.ofNat 192717130049, Int.negSucc 185365627338, Int.ofNat 5269607105, Int.ofNat 37337884347,
    Int.negSucc 8597184466, Int.ofNat 1159777448, Int.negSucc 562476713, Int.negSucc 821896917, Int.ofNat 354571201, Int.negSucc 90170227, Int.ofNat 27751791, Int.negSucc 12361929,
    Int.negSucc 1007964, Int.negSucc 869241, Int.negSucc 89250, Int.ofNat 4408, Int.ofNat 6330, Int.negSucc 8679, Int.negSucc 8444, Int.negSucc 2797,
    Int.negSucc 1559, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2034490443145, Int.negSucc 3523039239979, Int.ofNat 3979308586036, Int.negSucc 3310377692872, Int.ofNat 3637279358278, Int.negSucc 2759439651564, Int.ofNat 2838993786423, Int.negSucc 1658393006236,
    Int.ofNat 1325829453612, Int.ofNat 160432045427, Int.negSucc 1002034759689, Int.ofNat 2536560280630, Int.negSucc 3695449248674, Int.ofNat 4604431029324, Int.negSucc 5396881038798, Int.ofNat 4738971247431,
    Int.negSucc 4193941781501, Int.ofNat 1607732445619, Int.ofNat 513625076264, Int.negSucc 3503879939331, Int.ofNat 5472773730290, Int.negSucc 5602520085260, Int.ofNat 4644854139806, Int.negSucc 752822893451,
    Int.negSucc 2651127859228, Int.ofNat 5514320558280, Int.negSucc 6015028794155, Int.ofNat 2451742058581, Int.ofNat 1464440680079, Int.negSucc 5119716659221, Int.ofNat 5516111096977, Int.negSucc 1108439174721,
    Int.negSucc 2962117787212, Int.ofNat 4603878892507, Int.negSucc 2882115023641, Int.negSucc 2183815197169, Int.ofNat 4371270548651, Int.negSucc 968110489703, Int.negSucc 2288313456386, Int.ofNat 1718130328776,
    Int.ofNat 267843931474, Int.negSucc 945071071741, Int.ofNat 355707823448, Int.ofNat 223598475923, Int.negSucc 217181494981, Int.ofNat 5928458062, Int.ofNat 43404109388, Int.negSucc 10004798784,
    Int.ofNat 1873891386, Int.negSucc 829904790, Int.negSucc 1022478183, Int.ofNat 442861180, Int.negSucc 112835867, Int.ofNat 39032395, Int.negSucc 15995473, Int.negSucc 1183822,
    Int.negSucc 1224037, Int.negSucc 146060, Int.ofNat 4819, Int.ofNat 14279, Int.negSucc 7882, Int.negSucc 9618, Int.negSucc 4213, Int.negSucc 2495,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1038544252250, Int.negSucc 2002176604402, Int.ofNat 2181022192436, Int.negSucc 2239188788070, Int.ofNat 2464238367205, Int.negSucc 2653814134130, Int.ofNat 2822618239223, Int.negSucc 3087195690913,
    Int.ofNat 3032684060333, Int.negSucc 3226754106488, Int.ofNat 2729377405481, Int.negSucc 2616337493604, Int.ofNat 1512071693765, Int.negSucc 877489705881, Int.negSucc 687765090636, Int.ofNat 1748580171284,
    Int.negSucc 3031058972133, Int.ofNat 3818339968860, Int.negSucc 3623771414116, Int.ofNat 3105187502014, Int.negSucc 958792291572, Int.negSucc 915174378574, Int.ofNat 3179032991309, Int.negSucc 4326287916092,
    Int.ofNat 3510486783967, Int.negSucc 1808250661439, Int.negSucc 1563422009671, Int.ofNat 3787837036611, Int.negSucc 3906524297759, Int.ofNat 2276535736012, Int.ofNat 1501305071320, Int.negSucc 3778087379727,
    Int.ofNat 2981495877068, Int.negSucc 572898629149, Int.negSucc 2592315889569, Int.ofNat 3289905235606, Int.negSucc 234706522068, Int.negSucc 2244689598941, Int.ofNat 1475677137232, Int.ofNat 373373933746,
    Int.negSucc 962731981021, Int.ofNat 352429795146, Int.ofNat 247815441806, Int.negSucc 237945100739, Int.ofNat 5550374974, Int.ofNat 48429188314, Int.negSucc 11269711367, Int.ofNat 2608045394,
    Int.negSucc 1091644942, Int.negSucc 1227600379, Int.ofNat 532865942, Int.negSucc 137126183, Int.ofNat 52098602, Int.negSucc 19987227, Int.negSucc 1319477, Int.negSucc 1642781,
    Int.negSucc 217793, Int.ofNat 196, Int.ofNat 22193, Int.negSucc 5138, Int.negSucc 9700, Int.negSucc 6095, Int.negSucc 3835, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 556697201148, Int.ofNat 873971427357, Int.negSucc 1031183865091, Int.ofNat 698774330854, Int.negSucc 765019642192, Int.ofNat 319221684972, Int.negSucc 268010145429, Int.negSucc 297055114777,
    Int.ofNat 491360861992, Int.negSucc 1123181042615, Int.ofNat 1441033550681, Int.negSucc 1971749072015, Int.ofNat 2283476877679, Int.negSucc 2407144803925, Int.ofNat 2442715612484, Int.negSucc 1835829721653,
    Int.ofNat 1315098704573, Int.negSucc 1136292233, Int.negSucc 987759167688, Int.ofNat 2206574768050, Int.negSucc 2860820145577, Int.ofNat 2645634267509, Int.negSucc 1955040249068, Int.ofNat 43039819214,
    Int.ofNat 1560659089416, Int.negSucc 2859160465717, Int.ofNat 3028133185526, Int.negSucc 1348496651643, Int.negSucc 594116187693, Int.ofNat 2541317235360, Int.negSucc 2971725409549, Int.ofNat 1077880573735,
    Int.ofNat 1056047890683, Int.negSucc 2410527074968, Int.ofNat 1993233300426, Int.ofNat 445672502675, Int.negSucc 2018755189439, Int.ofNat 1084713236931, Int.ofNat 491464562461, Int.negSucc 906991428177,
    Int.ofNat 306237647512, Int.ofNat 261822796423, Int.negSucc 244159960046, Int.ofNat 3972738971, Int.ofNat 51969208160, Int.negSucc 12307236211, Int.ofNat 3255614395, Int.negSucc 1307978209,
    Int.negSucc 1422002480, Int.ofNat 618680900, Int.negSucc 161800255, Int.ofNat 66182545, Int.negSucc 24135889, Int.negSucc 1402711, Int.negSucc 2106382, Int.negSucc 298793,
    Int.negSucc 11377, Int.ofNat 27900, Int.negSucc 0, Int.negSucc 8030, Int.negSucc 8469, Int.negSucc 5661, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 751364388070, Int.ofNat 1479357570688, Int.negSucc 1521571244708, Int.ofNat 1526022179222, Int.negSucc 1558451534141, Int.ofNat 1579923051393, Int.negSucc 1551181665105, Int.ofNat 1555041130781,
    Int.negSucc 1391776830972, Int.ofNat 1317972920817, Int.negSucc 944682121427, Int.ofNat 724514787000, Int.negSucc 122242174870, Int.negSucc 264898782559, Int.ofNat 958833156920, Int.negSucc 1389298398927,
    Int.ofNat 1809066953988, Int.negSucc 1962612263922, Int.ofNat 1649837024936, Int.negSucc 1192137679201, Int.ofNat 98990627895, Int.ofNat 813107080303, Int.negSucc 1783336745416, Int.ofNat 2194387475256,
    Int.negSucc 1720353710353, Int.ofNat 826774350141, Int.ofNat 774523835236, Int.negSucc 1872893372916, Int.ofNat 2051620345142, Int.negSucc 1346353387169, Int.negSucc 431883784047, Int.ofNat 1710104105555,
    Int.negSucc 1726582231116, Int.ofNat 766049023069, Int.ofNat 886681076694, Int.negSucc 1621454163855, Int.ofNat 633080440767, Int.ofNat 582902866720, Int.negSucc 785532471734, Int.ofNat 226065995670,
    Int.ofNat 263102207934, Int.negSucc 234587253425, Int.ofNat 1236242938, Int.ofNat 53699605073, Int.negSucc 13031534003, Int.ofNat 3708845572, Int.negSucc 1440770889, Int.negSucc 1589081970,
    Int.ofNat 694072343, Int.negSucc 185291290, Int.ofNat 80178302, Int.negSucc 28177526, Int.negSucc 1429338, Int.negSucc 2586893, Int.negSucc 380888, Int.negSucc 30552,
    Int.ofNat 29128, Int.ofNat 7639, Int.negSucc 4015, Int.negSucc 11308, Int.negSucc 8030, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47958659872, Int.negSucc 2631270706, Int.ofNat 42224237526, Int.ofNat 106658142649, Int.negSucc 121247710694, Int.ofNat 325793093574, Int.negSucc 394762243932, Int.ofNat 641679470346,
    Int.negSucc 754848048897, Int.ofNat 999371358352, Int.negSucc 1119454248069, Int.ofNat 1268527495465, Int.negSucc 1316395201219, Int.ofNat 1236911718321, Int.negSucc 1104079012298, Int.ofNat 695422897613,
    Int.negSucc 321402214615, Int.negSucc 331088614882, Int.ofNat 816144662389, Int.negSucc 1309607889585, Int.ofNat 1515222592702, Int.negSucc 1304646055446, Int.ofNat 864086348772, Int.ofNat 65564810223,
    Int.negSucc 851625524482, Int.ofNat 1461950586227, Int.negSucc 1542011403478, Int.ofNat 806117804940, Int.ofNat 128684977003, Int.negSucc 1132940990818, Int.ofNat 1497338358631, Int.negSucc 832728702137,
    Int.negSucc 141986499801, Int.ofNat 1006847577683, Int.negSucc 1117447817324, Int.ofNat 216587753819, Int.ofNat 614451659242, Int.negSucc 618780620155, Int.ofNat 128746404801, Int.ofNat 250804462648,
    Int.negSucc 210576510846, Int.negSucc 2395958476, Int.ofNat 53447958331, Int.negSucc 13360917950, Int.ofNat 3884227702, Int.negSucc 1462151203, Int.negSucc 1713280504, Int.ofNat 753149936,
    Int.negSucc 205839283, Int.ofNat 92764905, Int.negSucc 31808845, Int.negSucc 1402199, Int.negSucc 3050300, Int.negSucc 455507, Int.negSucc 56083, Int.ofNat 24268,
    Int.ofNat 17411, Int.ofNat 2673, Int.negSucc 14511, Int.negSucc 10951, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 463221128179, Int.negSucc 924147661821, Int.ofNat 921966243362, Int.negSucc 917048987164, Int.ofNat 897262845826, Int.negSucc 880461189293, Int.ofNat 819045557601, Int.negSucc 770770477290,
    Int.ofNat 636918807392, Int.negSucc 532003108092, Int.ofNat 302053932630, Int.negSucc 124340520750, Int.negSucc 188962532614, Int.ofNat 418181922682, Int.negSucc 727062879469, Int.ofNat 916994712963,
    Int.negSucc 1046433737419, Int.ofNat 1042650023019, Int.negSucc 814148999219, Int.ofNat 506739174310, Int.ofNat 45636341070, Int.negSucc 517200419275, Int.ofNat 962298329643, Int.negSucc 1141810370619,
    Int.ofNat 918030125056, Int.negSucc 473457340742, Int.negSucc 280486192324, Int.ofNat 852758223393, Int.negSucc 1048162434475, Int.ofNat 816435114862, Int.negSucc 59699636677, Int.negSucc 607705222178,
    Int.ofNat 847269044519, Int.negSucc 605898307467, Int.negSucc 91302186008, Int.ofNat 572274830065, Int.negSucc 434559543695, Int.ofNat 33888698352, Int.ofNat 226052221552, Int.negSucc 175769969361,
    Int.negSucc 6466360779, Int.ofNat 51214162141, Int.negSucc 13230085448, Int.ofNat 3743819729, Int.negSucc 1361539639, Int.negSucc 1782518627, Int.ofNat 791014619, Int.negSucc 221687665,
    Int.ofNat 102602642, Int.negSucc 34723124, Int.negSucc 1329006, Int.negSucc 3460142, Int.negSucc 515983, Int.negSucc 84714, Int.ofNat 13114, Int.ofNat 28413,
    Int.ofNat 11927, Int.negSucc 17898, Int.negSucc 14358, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69098424570, Int.negSucc 171994266735, Int.ofNat 169872697738, Int.negSucc 234879159600, Int.ofNat 263428994501, Int.negSucc 355993067547, Int.ofNat 410754540372, Int.negSucc 518756447049,
    Int.ofNat 586519990808, Int.negSucc 681910599112, Int.ofNat 734110861678, Int.negSucc 768360451791, Int.ofNat 759280210442, Int.negSucc 673000063050, Int.ofNat 554580812094, Int.negSucc 315713629317,
    Int.ofNat 80304290720, Int.ofNat 250087056037, Int.negSucc 511128089915, Int.ofNat 737269989921, Int.negSucc 826765130293, Int.ofNat 712952812225, Int.negSucc 475520981909, Int.ofNat 29070132675,
    Int.ofNat 378889246292, Int.negSucc 706107546600, Int.ofNat 800517437071, Int.negSucc 533242778033, Int.ofNat 120404431110, Int.ofNat 382839482603, Int.negSucc 665687626705, Int.ofNat 533378504474,
    Int.negSucc 183766484700, Int.negSucc 258573146504, Int.ofNat 466497363438, Int.negSucc 260841778451, Int.negSucc 41807151999, Int.ofNat 191793596085, Int.negSucc 135264965832, Int.negSucc 10400127654,
    Int.ofNat 47177949145, Int.negSucc 12607579302, Int.ofNat 3305612665, Int.negSucc 1148911550, Int.negSucc 1790134067, Int.ofNat 804317197, Int.negSucc 231320244, Int.ofNat 108565222,
    Int.negSucc 36653080, Int.negSucc 1220572, Int.negSucc 3781386, Int.negSucc 559032, Int.negSucc 111738, Int.negSucc 2720, Int.ofNat 39303, Int.ofNat 23083,
    Int.negSucc 21224, Int.negSucc 18103, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 280899348566, Int.ofNat 564235481998, Int.negSucc 555199465812, Int.ofNat 550838100254, Int.negSucc 529168028691, Int.ofNat 511694618161, Int.negSucc 465897922702, Int.ofNat 424099420324,
    Int.negSucc 340307692948, Int.ofNat 262105786869, Int.negSucc 131988826941, Int.ofNat 13673590567, Int.ofNat 151262773564, Int.negSucc 290374505884, Int.ofNat 442586180552, Int.negSucc 547666202352,
    Int.ofNat 602667372843, Int.negSucc 593581003871, Int.ofNat 472501121672, Int.negSucc 301203843361, Int.ofNat 25398752027, Int.ofNat 232320170584, Int.negSucc 467813268260, Int.ofNat 591189600289,
    Int.negSucc 529678073249, Int.ofNat 346797547094, Int.negSucc 8506983748, Int.negSucc 296431385594, Int.ofNat 472168419514, Int.negSucc 466641664566, Int.ofNat 207978278090, Int.ofNat 88955489598,
    Int.negSucc 296337473236, Int.ofNat 325490881473, Int.negSucc 119103341611, Int.negSucc 88729861574, Int.ofNat 152230435622, Int.negSucc 94481345666, Int.negSucc 13619007462, Int.ofNat 41689075147,
    Int.negSucc 11512614807, Int.ofNat 2639447328, Int.negSucc 853200652, Int.negSucc 1735890896, Int.ofNat 791680174, Int.negSucc 233698026, Int.ofNat 109952152, Int.negSucc 37411783,
    Int.negSucc 1090097, Int.negSucc 3984236, Int.negSucc 584704, Int.negSucc 132151, Int.negSucc 19982, Int.ofNat 48526, Int.ofNat 34936, Int.negSucc 24197,
    Int.negSucc 21955, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 54399679573, Int.ofNat 120073959582, Int.negSucc 127549981719, Int.ofNat 156943776334, Int.negSucc 182457728025, Int.ofNat 227293185695, Int.negSucc 267515337843, Int.ofNat 320535366485,
    Int.negSucc 366600888118, Int.ofNat 412514338630, Int.negSucc 446833462952, Int.ofNat 460636206703, Int.negSucc 456926666074, Int.ofNat 409300566930, Int.negSucc 341648046157, Int.ofNat 217431181937,
    Int.negSucc 82733928798, Int.negSucc 89213435700, Int.ofNat 243160446064, Int.negSucc 372014359248, Int.ofNat 444676784215, Int.negSucc 418003880893, Int.ofNat 323954197640, Int.negSucc 126908314196,
    Int.negSucc 81460215953, Int.ofNat 270928772017, Int.negSucc 377863246418, Int.ofNat 329572626718, Int.negSucc 192802125746, Int.negSucc 27378620354, Int.ofNat 204936310531, Int.negSucc 245317668037,
    Int.ofNat 183604353581, Int.negSucc 20368109263, Int.negSucc 105735995047, Int.ofNat 111972838169, Int.negSucc 58058117199, Int.negSucc 15665607124, Int.ofNat 35233613915, Int.negSucc 10023599622,
    Int.ofNat 1849839701, Int.negSucc 516186062, Int.negSucc 1625863953, Int.ofNat 753934209, Int.negSucc 228445400, Int.ofNat 106624658, Int.negSucc 36922234, Int.negSucc 952802,
    Int.negSucc 4047773, Int.negSucc 594926, Int.negSucc 142028, Int.negSucc 34570, Int.ofNat 54635, Int.ofNat 45906, Int.negSucc 26528, Int.negSucc 25614,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 176139336888, Int.negSucc 355200000937, Int.ofNat 349130161453, Int.negSucc 348288092547, Int.ofNat 336150396244, Int.negSucc 327428736970, Int.ofNat 303227745705, Int.negSucc 279697638250,
    Int.ofNat 235969165340, Int.negSucc 190168266362, Int.ofNat 121933515434, Int.negSucc 50944425405, Int.negSucc 37283893408, Int.ofNat 123950335229, Int.negSucc 210197745741, Int.ofNat 283823780104,
    Int.negSucc 327433567214, Int.ofNat 344360954810, Int.negSucc 303916282832, Int.ofNat 232396586560, Int.negSucc 107235533822, Int.negSucc 28013340214, Int.ofNat 160967985415, Int.negSucc 260587018670,
    Int.ofNat 280897547769, Int.negSucc 243243184191, Int.ofNat 119890349687, Int.ofNat 20190246202, Int.negSucc 137748075962, Int.ofNat 201162133808, Int.negSucc 155441863758, Int.ofNat 68637527921,
    Int.ofNat 35186730882, Int.negSucc 98684254102, Int.ofNat 75149794766, Int.negSucc 29070723271, Int.negSucc 16303099648, Int.ofNat 28374147564, Int.negSucc 8272583174, Int.ofNat 1051309784,
    Int.negSucc 183551099, Int.negSucc 1471280482, Int.ofNat 694112085, Int.negSucc 215938367, Int.ofNat 99027584, Int.negSucc 35229012, Int.negSucc 824544, Int.negSucc 3963178,
    Int.negSucc 591477, Int.negSucc 139664, Int.negSucc 42746, Int.ofNat 56624, Int.ofNat 54328, Int.negSucc 27968, Int.negSucc 28751, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9029650635, Int.negSucc 21094569519, Int.ofNat 29249657031, Int.negSucc 43109980319, Int.ofNat 62373542970, Int.negSucc 85947548918, Int.ofNat 115010779192, Int.negSucc 145138148057,
    Int.ofNat 179745832248, Int.negSucc 209320690056, Int.ofNat 240270750294, Int.negSucc 256978650123, Int.ofNat 269580174511, Int.negSucc 257734482876, Int.ofNat 235694109345, Int.negSucc 184135417977,
    Int.ofNat 120395402724, Int.negSucc 36431188679, Int.negSucc 51790322270, Int.ofNat 131411654557, Int.negSucc 197109095158, Int.ofNat 217743693023, Int.negSucc 208857528753, Int.ofNat 144716819007,
    Int.negSucc 59506016275, Int.negSucc 36578999275, Int.ofNat 118739803829, Int.negSucc 144701816781, Int.ofNat 134825312884, Int.negSucc 67973392393, Int.negSucc 5637853918, Int.ofNat 55584951481,
    Int.negSucc 77164602477, Int.ofNat 44709436128, Int.negSucc 8734556448, Int.negSucc 15559428092, Int.ofNat 21671058030, Int.negSucc 6424899443, Int.ofNat 343811558, Int.ofNat 104408651,
    Int.negSucc 1286630324, Int.ofNat 617152651, Int.negSucc 197266668, Int.ofNat 88092865, Int.negSucc 32490114, Int.negSucc 718723, Int.negSucc 3735982, Int.negSucc 574587,
    Int.negSucc 126034, Int.negSucc 42334, Int.ofNat 54169, Int.ofNat 58825, Int.negSucc 28355, Int.negSucc 31051, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 105152527245, Int.ofNat 213589923755, Int.negSucc 210728402536, Int.ofNat 213910188627, Int.negSucc 210042160708, Int.ofNat 210597279080, Int.negSucc 202479590985, Int.ofNat 196054779301,
    Int.negSucc 179196675206, Int.ofNat 160505528205, Int.negSucc 130795269477, Int.ofNat 95982888328, Int.negSucc 52912403329, Int.ofNat 3688911734, Int.ofNat 45385111156, Int.negSucc 97282153078,
    Int.ofNat 134870944016, Int.negSucc 167321925442, Int.ofNat 171121919060, Int.negSucc 161514663492, Int.ofNat 121009324967, Int.negSucc 67044061959, Int.ofNat 3165725755, Int.ofNat 60954248311,
    Int.negSucc 98453929460, Int.ofNat 119441784677, Int.negSucc 96487639827, Int.ofNat 57878156889, Int.negSucc 6179065991, Int.negSucc 40004482974, Int.ofNat 52843240457, Int.negSucc 50929278295,
    Int.ofNat 22071495768, Int.ofNat 3406458803, Int.negSucc 13702171146, Int.ofNat 15601546605, Int.negSucc 4649103749, Int.negSucc 204979286, Int.ofNat 319981545, Int.negSucc 1087478136,
    Int.ofNat 529313049, Int.negSucc 174072703, Int.ofNat 75054199, Int.negSucc 28951900, Int.negSucc 642343, Int.negSucc 3386507, Int.negSucc 542947, Int.negSucc 104421,
    Int.negSucc 33439, Int.ofNat 47711, Int.ofNat 58624, Int.negSucc 27646, Int.negSucc 32268, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26569920609, Int.negSucc 52804152681, Int.ofNat 47209970096, Int.negSucc 41119890215, Int.ofNat 29200440961, Int.negSucc 17437963684, Int.negSucc 995624994, Int.ofNat 17787604266,
    Int.negSucc 41743003205, Int.ofNat 61285560477, Int.negSucc 87260256477, Int.ofNat 104572501294, Int.negSucc 125572348663, Int.ofNat 132947325960, Int.negSucc 139282546848, Int.ofNat 128824769245,
    Int.negSucc 112340137908, Int.ofNat 81840834373, Int.negSucc 43499243871, Int.ofNat 3117318747, Int.ofNat 40823236280, Int.negSucc 68612844187, Int.ofNat 91334128339, Int.negSucc 86314278516,
    Int.ofNat 71305815673, Int.negSucc 38603793915, Int.ofNat 1694210726, Int.ofNat 24670637942, Int.negSucc 45006507563, Int.ofNat 38883703755, Int.negSucc 27292856747, Int.ofNat 7176277166,
    Int.ofNat 8951204468, Int.negSucc 11154066022, Int.ofNat 10496716596, Int.negSucc 3086175226, Int.negSucc 566811198, Int.ofNat 451503003, Int.negSucc 888411958, Int.ofNat 437362611,
    Int.negSucc 148302275, Int.ofNat 61224477, Int.negSucc 24913229, Int.negSucc 593348, Int.negSucc 2947769, Int.negSucc 495126, Int.negSucc 79375, Int.negSucc 18419,
    Int.ofNat 38338, Int.ofNat 53750, Int.negSucc 25920, Int.negSucc 32268, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46387663632, Int.negSucc 96504284031, Int.ofNat 94953125179, Int.negSucc 100585314828, Int.ofNat 100597352760, Int.negSucc 106891607305, Int.ofNat 106945676637, Int.negSucc 111575218547,
    Int.ofNat 109276888930, Int.negSucc 108929609489, Int.ofNat 101419754339, Int.negSucc 92552518048, Int.ofNat 77677430317, Int.negSucc 58314240423, Int.ofNat 36637312483, Int.negSucc 8997836390,
    Int.negSucc 14216069953, Int.ofNat 41830051812, Int.negSucc 56885797356, Int.ofNat 71920284393, Int.negSucc 69694412484, Int.ofNat 63006028172, Int.negSucc 43751550882, Int.ofNat 19631811055,
    Int.ofNat 2368843721, Int.negSucc 24883256515, Int.ofNat 31214657241, Int.negSucc 34312872725, Int.ofNat 22777430201, Int.negSucc 10079690400, Int.negSucc 1147276621, Int.ofNat 9989729131,
    Int.negSucc 8379184306, Int.ofNat 6512404657, Int.negSucc 1827103578, Int.negSucc 749536651, Int.ofNat 502704476, Int.negSucc 701465272, Int.ofNat 347704471, Int.negSucc 121923647,
    Int.ofNat 47790445, Int.negSucc 20685818, Int.negSucc 561184, Int.negSucc 2460777, Int.negSucc 431530, Int.negSucc 55383, Int.negSucc 1107, Int.ofNat 27528,
    Int.ofNat 45021, Int.negSucc 23368, Int.negSucc 31051, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42429812856, Int.ofNat 83138997942, Int.negSucc 81197088705, Int.ofNat 75916510491, Int.negSucc 69782740817, Int.ofNat 60712071595, Int.negSucc 49667431606, Int.ofNat 36659882176,
    Int.negSucc 20396355306, Int.ofNat 4109112744, Int.ofNat 16339642049, Int.negSucc 33589263857, Int.ofNat 54882957381, Int.negSucc 68638467351, Int.ofNat 84880936363, Int.negSucc 89337611051,
    Int.ofNat 93630134887, Int.negSucc 84470981784, Int.ofNat 72830630677, Int.negSucc 51492668745, Int.ofNat 27580622142, Int.negSucc 3678255873, Int.negSucc 20149578599, Int.ofNat 32967979538,
    Int.negSucc 42735705000, Int.ofNat 37859777564, Int.negSucc 30283115244, Int.ofNat 16195249090, Int.negSucc 2974217849, Int.negSucc 4875630077, Int.ofNat 10197925334, Int.negSucc 7802103190,
    Int.ofNat 5367298309, Int.negSucc 1904184142, Int.negSucc 217717927, Int.ofNat 242206104, Int.negSucc 444402203, Int.ofNat 234403584, Int.negSucc 86496948, Int.ofNat 34736255,
    Int.negSucc 15660702, Int.negSucc 386918, Int.negSucc 1928580, Int.negSucc 360960, Int.negSucc 53467, Int.ofNat 25901, Int.negSucc 5881, Int.ofNat 55804,
    Int.negSucc 20255, Int.negSucc 28751, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_3_r3_e0_M : List (List Int) := c2_LL_3_r3_e0_p0 ++ c2_LL_3_r3_e0_p1 ++ c2_LL_3_r3_e0_p2 ++ c2_LL_3_r3_e0_p3 ++ c2_LL_3_r3_e0_p4 ++ c2_LL_3_r3_e0_p5 ++ c2_LL_3_r3_e0_p6
private def c2_LL_3_r3_e0 : List (List Int) × Nat := (c2_LL_3_r3_e0_M, 17750177055638189)
private def c2_LL_3_r3 : List (List (List Int) × Nat) := [c2_LL_3_r3_e0]

private def c2_LL_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x8d094a657205bfe17 0xadb5e500ccb75de5830e true 0x3c91fcd46d4d95fd09e7d3eea2653a3cf9a6df40ff5619081727b333651144e6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8b8dd3c5c8bd34059d37cc00bdf275138d5fed83216bdbb98917d1ef43277a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9e76c2f732146b28510e05ae03ddc18141bec08e4c29b5a4ffc9b5fc794cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c8afda48c34feaa851b89409d80d837a242a63e6994e0b1ebfe1b1a25e2f35a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009be567cf397a4690d250715eb5395a31c192c22ad3042b1433002d5826e1360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f67dca4a45d2b991745c901bbc04a59e299f79abb34e72d03a9bfe0f7441211f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff9427217cac17bf8438aa0c066db4745c46d9ed812914f76e88f5d4d80650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515c59ad5544e8c830aff4d14c8a168d83f16b3e28eed319382a3f0dfc4805aa1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa76db2ddfcee553377714175ee9f8493f5288b8f2fe366cb9a16eb1493ecc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031927c6fa12acf32a0fcdca849313e8b189eba3ca7f8b03242cceaaec994677b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276d5623a38cbdf5a4d23f6bba9901ec2a47f7d73b990dacddb6ee66a547030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139f5d2584c6c4693a33a50757784357881fde0f8c3fba5ab0a3bd69c14ddbef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001443fe5067c1d398ec9b0b21bdebb960b1933b2f3fb4d0c4d82d2340eb0cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000559a839576d169407eff7f430e310943e0d7c6efc4f4017d7667c404e81ee2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f34a421f058f70c00eb0f71e5df8d5b0003c3eb0530ee13ef866e0b163e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bfb68313c8e499483a244c971410ef7876fab0dd499fe4a64e11065f2f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab79c104cbe9cddcf87f2c73f08349300d53cee147e648796e17d715f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c1aaf67c3345829c09e9988712b542fd55c4078acff510fef1f55a750f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a7a5b77238fc9457b51f1a6b95f0e8386550c7b2f3d5f3fd331020b1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043c0bf2d49340b79d03051b51c2b8ecdf824d0240a23d6b3abaa934389e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a67e4dbcb3c755ea0c314da6793f65918b35dbb6b06ecc73112de15800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005aef39ddad78fbbefd69fdc1afec4458a837eb21b4c4cbbf6e53f34570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2813e52534dbb99fc953cebca521abcb2e54e41dded62097ca65380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ecd12db573b4044a73ae7c901cfb303dd015092a3ff013dbc36e6b5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012469a8958f170e2a39ddfc11fc34fbe3fee5e1029d4d2f3a71b8d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d6367ab797232e6642fadf34b46a77b9c08bc24814ce209ec4818c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011136c8fc08b96f1285e01c2a8592bb60697e09df7bc237a6588800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b602bd7aac2c4a52469bd5b32e2aab6b33901dc66bd1add2c7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6f1da3a104257da32dfc1d58b1224ae5817db8d32ce11fc6b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192df6da163c0b6b2bc7a4d210dc1bf35375451a282db65dfe2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071307f21d08c70e49694711525febdeb3a91c69144df23bf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0ce04a15067eae6464e140925c5add4aeb0e66e102558bf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324bb79de8192df9697db309012d153b219c9938c6d4d5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003267c06c5105a4bcc60c17779aeb8a0d61a79241fb30d8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001164af952394c732d3368ffbafbef116ac3af90cce6b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c54297a06d6e175223d6344c11be3a5f1dcb9b55bf1ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a63d9160f39301d8298785b0187d3276c4b36ace6d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548af86962992829abaab427d1774fcf485439be40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f359480688dbbec8a36765282ea8badf6efcdf57800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055f3aba16c7fa5beb05e1c6836b76f04dd50b3f150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000257e969940699be487b162ad288c2ec85201bcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094563babe0f7e5b695c8f2ea3cf87aee9c998900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004451efb85266cd47c7b0bddc899fda41b7a3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb54af5cb3f3c035cadce97e4d667cf34ad60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0b3a8561cb03cb6002c0184407b3d90700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a932fa061bc1ae701c920fe654f7d065f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005550ed4d7795040e746e18ea63f10b8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006eae5cba969ac7ffc44bca4c6b4d5de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe0f6e002e669b5477d56b808399000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040844d4cadfa25bf5fde42e5352d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ab81ed2db079ca4dbe75970d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd561fb3554ee2f30d62d34ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256ffeb39501a13356712a9d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120f39caced844676a03ca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001073eef81f2e7dfabd41f 0x1e99d5ab544d42d3fa4fec72bf96067ba62cf619591cdd4794bcee6a2c263ba7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019dc8ee8dcd7d600783d68a861c3072af3c0aaced8f39a9cd9f9d62deeae024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014413eb562fe5acb3abdec9e3945e8c1ae7401fc7a1c334bff43d2453dec0509b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038bfbc2c593d49afc9fde5e34d6d2d9abe261cc12c6a787535eaecbae462c46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de3a9ec9a1efd4e7a43bc068115c5f2de175ffc531606126b0d43e5132593bd74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d929101acca3eb29531a1806bf9ecdc46d1306f82c8d3fc3f4a0f7e3b777e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056666ba5dd0a4f44f26a875496b9845d0267fd4941781989f6a7de79239fb1d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6ae493c47545d5bde33641880c835d2b95fcd7e18de5951b3476e484378f98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004355df23ef619aacf4ddae37dd52aa00ad43f35cd20dda237b1cc7f4029705062000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e44a4037d360b5b82de068ed000fe1d45867b1e671d05c6fc92b131b762a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c77a1ae9897bbfef5ab509ba0e555192142fcbfd36b60a6ad2e21a56d1f46e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd88f77445e6ee0f3890f71958eb4001fcd569bd624fc1ecdb022702f10f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab440ed3c7d96be5a64e0867664961ac816204c8563c582f2c15af9080490300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c70de8fb1fa4556715b3ad5290d70f1720b8a45953dbb41143a2074806e6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276328d37f58f99faa2a5246eeb859c00455e7acbf3f0b27781b69bb4692280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038d9882c891a5751d4c9730a1dc8145e5fbc1a746b5538865b5f321b4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069acd73c4d07cae3b74b57753cd3303b70643340bde283494b9132036c92c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b96abfffc18802b18a00621361a83c15bb59353c1bb6c1a06139b67046000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40bdd5f4744945149213a658e116fdd53a8b96834ece48a96cc9a2667400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc8cd5a2110426335699fc5dde50e20e6e4c3c1ed1b11954326a82de60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001443fda7fb014e2a6eb6cbb266ca3bda4365b380248e4df631d48983bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032099d683d5365a9c743f014d9c74853304fcd091d0ca30b279710d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f15558ecf6551f31e96796d3de4c347ddab233f771f2c19012bbe90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c36c589e32739ee28c62146228e1ff407248bd5848fe2a22f4db88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001611def7267c38fca42dc935344c8c442c81e0d474f7b9a9e463c7c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048eb84d9c9e8b605c9cd1705cb5defc474f3b13b07f732ad9f455400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff97f446745e8332f8e599784bb3f441ac80d82baefbee4f6f24d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c1dbcc49da3dd0b00af002476c8bb70c49c24ab744e02d78667000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c7aa108bf4cb0e6f0fe2b36cb83d56b177fe74184b7ac89fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b053df16cc37307fd0c444433566d119d09f3773e96b1d7a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419095b4d617ec025d15eb22c95f192d2a1835037b81840f0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001375290017d9f635736ec2dbcf5c0bc502abe3b37bf4852850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173493f864a9b927cbcc889311c55a1ce87cbb79307afbb540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a1df032a6683c3bad84a2c63ca4dfc281a546a2b28c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066e8a40f4b19cec7796680de6ecc6f5c33fe000af6b1d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252b1c43c600f915097ba0051db09ba5cc84f6411522800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162899a240648ecff9a349415d62cbe80c9544165d0c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b3ec3776998df4ec6a35608fce02158358cd3d242000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a9f5fd76076ca3093e88ab6fdb1e5774ec031cd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c4656b3325cf57dc8491de11b2404deb115a0850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000753b47b55dab2d68654c1e962493906a91a53a740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a23129c0127f4cdcc56814d6a5e594340ddf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad9ad6373f2e3f18ca68ead1fad13c1731aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051c5b31bf61fe1d325b91ba8c08395d44e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9d515d6a2ed5042e32d12aa879baa3bc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b2fcbe5cb74db8006404fbadcc0e6f430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dbea3794cc26c5a6bfab6120ea29e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae86a9a795b20d7f2e01bf3b34cb94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005369159dcddb3560df593133838a7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037974ecdf8e86645756215dfa87b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b3313e4ed229f9bed2c14297c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e288c13225603a37f8bfd5ebc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002264d79f0f8cef4693d56e3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001693eb6de5ee555ade4c16a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6258c3c8e41615c35f2 0x4462dc574d53347c6b23338d9d7e4ee256b22a81545c2ee24b468a806845738bfe70de9711ef91f6865f936c0795911d50e2cad57 0x1fe1eab875da3730883840187690d88c651803783dc2ffb0d07a442ae4c84b78302b32e90eafcab34aebfaa17a0f80307285a72dc,
  BSMonomPM.mk 56 0x4dae06c7143bc4659 0xc5fd074be91a829a5e1e true 0x27474d610fbde1e8636c9d1933c1604b16a951738b595ee78ef8ecc7b2c71746600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da3d75d35e206f72a3c984455118b338925665f1d34bef7bb634ec0522f2f6fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3dbee6d47007a8d0f94c4a057a8d371dd27987522c060598add05553eb41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660bf98291c4c3c9a114da4f8cf24b1105f5578e2c40c3cd7e903187d17c1ca0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125c6f4e5578a21d7a80db553f65384813d68ee303e1c9760f63a349d6338980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f03b32d37727cbca48b03863aa44b927430c3370f4a4b0f553650ed3703daf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038f783cb228ca87e670c0d88b909fb8959cf40ff53c4f2fc31289febc02e938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000894315d12a1940c3b8e60dbe4b2d8fd1bdfff7afe57153734f090debde4a4f72000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507ff16063283e07ae31d47feb988ed836843e028509f7046b8e053e0e33e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049894ce4e2932627806160e684dbfe375f47c09ebfc6ab0d679c03f674b907000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f488b6801ed99c26ed3ae0e287d0dc8c335290edad003d6372e77f1dd1c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a48f2c4dfc6be29b51e1471d996be214c0921ace813629cdbc80b9fe67b1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef487bf4ec7cc370037943a7055ec5b3c4941a9cf7697a8d6754dc6504f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006962762be6fc155fd81477e83cd54044ee56a5026056870894077669f6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1d11dd52e5f8f5b18004705ec951152dc1e9759e1489b1ab4a7766b6c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132df5a07b86209c2bce4170f6e06f8e536d768e1ca9756dbf99b1d1e23a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250db11d86ee062c5d473d39289925bd92e43b123711cd29bba0325c2880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a120b1c63c22d409b0bc79e11a229f673a4ec63e826d5c2906a6c65d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062724f52d24f0f4f602cbdf3baea83aade63e21d757bec081e679b6d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a89458b9bb8e21358bf5e5308eb9108796cfbeafe8d7f8f3d0157378000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26b07091faaed1ae1feb431dcc175642ea7f7a6107bb05ef8c166800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057453daee00f65b27bb724fa16bb795452314fab471acfb3aafb1f5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001228c2fe571616556c6ef6730ea8913260e369fe69ae35668f569c88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000565c27d1f93caa77b6c78072fb0f4fc2024bcdf8c4629cd10e9dd740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ccbb0bebbba04bbaae9d2e8ddd50e7f368ea8b962f7f4d07f28c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042fb31a9d7f990e9ae37a285e37c69d3fb8d4979baef01f4984920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126ab8304addbdb38b72761e8b5592cbe1c81588b55427514222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028dedaa772c0bac751dea061179384050f14bc2b0615965593b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cab2a73c08186da56042a842c8ac254d876ebcd88b7bcb9ef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a335577a563adfde3d107972ceb72807b5a8c71527deb210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c81609892ecfbde44134d8f220862efc8ff8a19c08711480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076a8be5e52aba5cd44fe67f688da8778b00042bd11cb8f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d222d544a0b3f63c180ac69a7ec055c56c59e26df73348000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230e2c7330160377c07eb299ab009d446091b1190699f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e84edeaa8f9e612a40b3b9ff6c98a897b7b61e0ee116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000809ab72ac8248289a70a11db5f4c7bffa262f7a5594800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003953f2b0efd9261ca2f5a2186449e4452524a6990f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a0006c4a8f75459b8e2a3080d30dbc7376f6937c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab98a52719bb5d024c5f703d9d9786dca29e95970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301dbef56d34565743c79a52352d220e2a71f7540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f734868e9f43944ec05b04659c6ff74123d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd72f30c2c6e6dc66794b0ea4defa88434a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000275672e1e20c05c4b9bf8ca043e49ea4f39c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056f46dc08d3155edb656c8ae6bd40dca85800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f51c13d893b34ec49927a7731ab1807d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492905210ce552f144854d765dd5383800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce0585bb4f7cdb309830cd3e4245d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000347fb62c099b3021e9ee7ea0cca6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4a9efa8647ff2f4d8834cd4604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c400c27bba0739c4167a7d26b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002731dbc68e0e2649c8a16146200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209bd3c332ae09351f35bd0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b8d774942033a3c1e6dde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e7386713a356aee3ddf 0x486cf8e464e4810624d46cffb5b8eed38e80f617cac06bd5677500e4b51fee9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a839dbefd2091efeb485f77ab2dc9545a1d6681630f77e143d9d75ed34055008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003561644d785976354dfe3c3b7668a8c98f1c61d913ce2c239b8505679f0fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de0f1c1da81413053c8fae838635e8023763290f433e4c500a9282f0a74e0c590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e1f3bb34707cc080d698e508d010acc874665fca097a4d5cc99135bdb99780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a79203790996d82ee5fcbacc419cf81386fca924babd8732f4c6b6c74d437f7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000245abda1bd39d35ff65b63fc9b7a8c1d0670b679c32f15bf07fa33392ea1d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dba7be53b8580b62a9f030d8184df55b47196dcfdfc29216a5e481e30b75fe30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004990c6098c3b3ae3723530668cfcbc44161f7b6404ec0fa0edb03f81c3f1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a163ee35e2c86d8c296c5e51f1e182ecfccc06de108292747bfa304c3a9bd0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2b30d45033211e71dd5257b3e0a213ae58e562a5197ba256e3f3756b81c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1599472c84b9eb90aabf60decba328b0e62144e2dff6d8090ba2d4c0f620c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb99d8afea09058e273b116b72e563ebc28ae3a0648447f001d55170b5a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db89b5f518d61aeeaaaf39fcb3cc54b54a81b7b8ba30de49ddd35f5e2a8a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128bbacbd0aa7de66864a4994d5aa7588e9d2000289dc21bf7d36768615c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb513375ffa5e4a8f244f8708089c2d17ee07a4dfab23c775265915ac9af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c1e70d2296111463e4e0849dc69a96fb941879cbb27eebfa1d156c3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075193277857fcb5d9b6bafdd08528e88c08d26d22c8d61f8485fa75c7c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb0e2c48a8761e00467388fff941226368e049a2a80c38d60348ca91a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd19467ef0da3cfbdfed3283992382a80313a56b5cf9a162368b6eae740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d924dad601ee4fd75dd7f69b54fe5cb20eea8f908169eeaa36d5c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fa560ffb5f8e9924044a022c70a88c52f60e43a4af2e592e897f24f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d78129a4487e6c2ad0f0c953bbb136cf879824714d4e7c607047400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001661e36e0ab92b6b98d812c8beb0f7cd51a8c7bd288fcc3699bfb68f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505117c6e6c8d38cbd804e6d919005972a78727070532c67183e840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139894e9a912d00efd655698bd56fab0d6a08a6a1f8d6686471685400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050d127134056bccfbd514af56482a42daacb2bd5bdb3e8efa70f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7a18ccfb4a0ab5440c5d4a2f9d4881fd60345c6524279269432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0bdcd867cc32cd835fade00df6ccc94d1809c7fa5e9f1a7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074c326f32588edfc03f506955bf72d0bad4b604b8555341fa180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002641d164f3565e8424098a892eaea40132da40aa3bd25d0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c21c574e0431eb89301423367b733ea5cfaaab3ef0f4f3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120f3607317f8c9f42062abfe4284d90b393fffb5c3fc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a2202d4db0349f73cbec207598bacb78eab67afb2aa1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069c8847b826533dbc315cdd720bcd77cd69cd8da8d32400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000455931fb47553cce56f8ac40730e49aa585ee1e4322b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd79af613524e3bd601d2bfba742fbcd7b1aae738b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df393b1ed73444f1a12d33b756e72d2ae265222f6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066c4875d9e50aee188651731d05dd4940919a32f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002235a62072d7471d0231a1fcd7ef726979189ab68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a57278d42195df013d7953e0091042dee8222c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ecb605c6288bd09e4f5a366dbb9ed2e94131480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff0139fbbd871cefd3db15764742206f01b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054917ea64556bcc8b0485ac8ad4b7547c73a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc95b2a8a4924b210a6a65905c812cc41800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005298b3a1ae6ebbd6cc01e6822af9a74180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef41122f551173be7ecc9575d81312800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003df021dd8f30300cb0fd9eef0f22c3e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aeb6c98313639b0641757f5afdc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee48ade81b5c15467065675a719000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2129b0176f4e5a2e94b84d77800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028dd8973f958a7c6b25ce17e6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e470da0178a3f8572311f7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013166ad4ae2e6ca8195ba980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113f577d69c90889da793 0x2927f755c0e987b55243d8b9b1253f4f35c8129eebb839142ed480da2db88331bd5b5bcbff1c0ddc3c8ab0773c3028502abdd68d 0x532f0672e8a1a32d3bad69a64c6b7094451bbfaf65b9779d4fd635bae2b76805f4a4d31df0c74bc14f2b28d1a56bff56e726485b,
  BSMonomPM.mk 56 0x81f9156f2e367e9f7 0x8f127d7865cbcd0adada true 0x1f3e3e0089cacb946dd9e092975b7195b4bfd2e5b073305bd64202a83e9da9c60e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050f5b9544146a47e4bf841a21054a477bbd43ea4a77b07296829d99e7e48c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001475fd43d1d8f84ee9915fc73d4ad2cf9809e55a2649756050f9fa921c4e554b6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a51916e5c78172755258aba36b49d8d48c940fa583725ed424f7f5e1a7ff1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dda4672a3ed5cc2b6d7d20ebb94d982bc0b58cdf9693a356ed4b75d7c82b54c48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f0498502acfc9e6f0575e46d0c92bf3aeb3de6df45465f44121f813729794000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556c5ef257856371c82eea144bf8d26f65c9a1a96917a6e922d49734c5f66dc58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c261e88f3fbb2d006f316b48d2217b90d12b0e983e499cf4fa454f17c8605400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041db4f09fcf12d3a10b7c8586c3ff453945e62eb7f279a4b1fd6567c0d6eba2a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f1901421d4dd01e9a4ef4f7b5b188fb83e5e0ff7a24b46e2b75e9f157a94f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb64e5600ee2a23b4e661379d60acf16e9df8b21fcc5ca11925d67599685fea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b711fe866bf43552fdf174a7c0f324e2280d067027bae92eac925cbb903100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3e3ae234a31de48b193fe98c36f7b3fbe301994009eb40fdca0795b9725aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001abf44ebbf8f94b8ed0ffc7481028cbf3a82e9814bd0e77cba4fd84f23a478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002547c2697c63941bfc2726fafaec15af931456a7ab74b33123e150880a8ec400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741c33206a5505e9a580b291e4a7a3b7778a21956637b03a3e388e371786000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062eec05293adbc9ae78f2913d380526519a2a08b5f318d92664712b7f8f94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001688b8e9d1da809729dd243ea3b7e52d87404cb789da43265e9dbfeb786800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c45cb2974857bf340e125c8fe9ae27a8962d6665f44a694ec421966e1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033891eb90dbbd976d71a7725687d3f559d59efc6e1b87f0f2a348b70180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001290855f37d9b3ce752db8eca88cd7a06f4f6d5c9448bae8ed66ba9e3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058ad74eafd40ff49e15db220677070aeb1ceb58071ee79602eabaf8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b33ad2082f3c66988d26206f14db9ec333b8c52d6e610d00d70d4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749925e8de9e9e3fad0f57fcb8ed4946484d9782ba47fd9f63bd48880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cb816b5bba4e6567806afd8f046edff3605e4d75a28dcc4c3bad90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007670bbbcb26b66a1144514cc93a49e59735dcd594ad0d83838635000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2f243b5bda531a0a7d80ba94324f47e397343bd961ed7df972a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d9e2633e031bb9c56dc6ef862e490c424ee58e5f332fb329ec40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803414fb4adb25934241e3a005d2ee6d161d9ada2afcebf0c2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039cdac9404b3b5091e17ff02d3c12319d5045ebc0e35dd60418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003925736a29b8bb49a8df77a7c3415322fe9464b8c38e19e5b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be6ed614445a40dde4d0417889e92581ef7171c7eaf4978e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410358ce48372c1008f8859ab2c74449f27d21a0a0c852c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8192e2c7e1cf5642257d1b9cbb23bce06b09d93de5fba8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000585c85ea7d5657b3ebc6790efafe9eefbc1810051759de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000311c37049c94cbe318fcead4a96963a05e319e8535e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ec791ab94483ecb2fc5975f6d37bb1d854a408aeff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0925e77dd4073a81dd74bae9bdb0bbd16bd2e5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031e5e03fd72de76bb7f15caa1ca6442118651322300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e25ade4f033f01b7cd19dc7421b4e0b993ae88ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063c4bf6b2c1b121d7bf2414b6f6de2e087e08660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d9d6d05f3f8dfd8b10fa8e224873d82904e7d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000949feeba29f31fd262607a003a3b7b7286d0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ccaffa8630504bca367b28920bc70d59fde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2967a47596c2341864d88a7063adddcd3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006714676f927b80b96b8a4f97a42b39b470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008508a68dbb1ae0b6fb1a266e7183ffb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a839561e2cafae61122ecfed0c82e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d49b0bc6dca0819a9007f01613fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049fe426fb3167de874a0a8c2ad5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042c2a9501e026396ac668716ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033bfc7f90d030c0e760227d0c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022321e64be14c8b7a75595e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3c9a1ae36c7cdfd2ad79a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d07ee216ab3a762b6357 0x3e2b8c4a501a073e1af35f1b7d6df5ca4e74159a0ee7823a031c909d68cd1a30e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c741bf30b772817d997ea87e857aac4b24d29342ca047db5fee20c1da45d2360400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002912637c7342a071012921190674bfb167c0143a8e65595a81fd401fe755f1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027f9676d51eaa6c70ce1e32b427fe16c86385e99ba2749417d9cf2290faadbf76b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b615efb5caa3f367a9f65bb2bb30b1e030262e54f0f2f9bd7db3007685be360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eeecc7d87adb4c6ef6ca240b655e9871c257c387821f3b019e0c892c1c32605d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541eabea2031dd7de0d250d613a65f1179953db805dce2ee611485a63baf3fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005001c18a794d73ceffddcb7358de6beee54d2eb7e5653302f6decc7610a7694e88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075db901b1cbd07c570fbf867bc65e001381137e0fc971ef58ea803f5eeb3ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303878271354d5832b8371ce03d6cda8e4ae326fd48e8087a62b130073527b310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bfd649fcabfc7fa44348e65e78ad4471e14886489f4d793fdf2b831c5634d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e15e894eaaee0f2880ce14e51cc8536c6f2580c7e05f15fd2aae42de63ef990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cbe414f8e3e82a696e9db0bd1dea998d76fed3bcd427df9b0d725ae9b2c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000517824076b4856c0a3cb797d9991993af3c1811c3965b5768c0ceb92ca6eeb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8f604fa271785f84e7416133fdfd219d48c5cc0a24822d24b24fc742e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc42b88f900f549751fe51c599a53c57eb50c7dceef5bd0a887d4501c6d1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000353adfcaadff097dafae2944d271a4ff02e9dab0f9ec3cc22fb78ce3202800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002416013b25f14434ee079142f5a6df1894ae717a94b36a9b3a9397a34dc700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d69c868de304a06062ba7a225be6fb4911668d44d33bef7dcb568c31a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e66e08b5d0d8941a0ca254cf666a8f6115d73ade953d5484139db32abc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117e4d986d9e3906bfca4bfd6a48edc8bb9a280372ba13a169dff43030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052db30695f9ebaf836dea4d34fb71c5cdba241217619650d900d7f2950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a451488e6252767dc18f5be899239daf3f819620d186385aeeedaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005578a1d3d9541c7a7dd3f145f5c1ee23c316eef7320f4ca12390cc3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e537046674de5e56ea07e191e9783ef8b274178b18369875363bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450efdbe26f1b09ab87c72f4ac8521bcdaabcaa3ec7a924a4ad7c3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b27aff9cb302135b29c27263fb08d6d49d91210df68ab5688a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002becbbb107840c9c37f40dacfe2b12926fafb9e29c874b13f31f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f705878df08fccb84dd1e5ad81074394b07c5534cd7745f0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160af38e30dc6718406a15a9cb9107ae07c730506a862b9ef158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5abee4b89f9d8f5976c6ea9e9a9eaf503e44cb01fea6121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b9369c3add7c0ff45856c01694c54cfe5187a4ea0c5e577d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046a9eba2122afc0072e6f743c4e2d14e5fb6cf351ecd0cd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b6c37bb9777e6fba37bb72c0702262683f28a3d5b03d5b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001775244b0ffd0a7c495910378f592a3570b36942c407a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8e1ae2bbdb1b4e8285ae9c27824de09d89844a10b582000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604abedf4d126124a40ab9d72a83115e640eeae79e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc7380f6485bf013d88a6037f29eca979e86f134350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e4eddc93d1292b5bd5dc9bd033cc00774ac47bf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000491dedc09806689de457d50efe33d7e91a20c781900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cbcb94e78dda7e96e61bb275867e0975870e380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e79fe08f1e63cea90509b666bed49c04288a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e9bde04e9589a11f908333df83176cd6d78600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a19d8ba1cde2f4655b4c35af1db44fa88e1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006569ff63eb233197a0737c2881a5d80c4f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d571b4c262920036a487202d559c16c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628f5cf0d8744ffcaf344bbc4864905800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fda7b5c0493f7eb02528d4776d584e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051ee16ed2798657ce81cf837cf3fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f0be53ba71c2755b770a4b6d7f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040fac01cf1d21e5a4906934e1e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034499e262e318411b773a4236c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000219ca7f737541b9c0acd935d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104e9f03c52975f772168ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5dd46912b5b6062f99e 0x2089dc51bb545713214e793eb02db0db751cb1da64e2cc3fe2c5b1a1af9cc546dfbe9ea8ef184318912c05e821e9e1c8498c8c5a1 0x461b417daf68387f8daa46707d3c00f93cd9401b1c47f7b9a0339c76104ce3edaaf082e049ba504648571daec6b424a08cec9a2dc,
  BSMonomPM.mk 56 0x108b5f826056a89258 0x6d6814cee2d29f5d8ae4 true 0x528ea879f653ece9c6a48fe73a805b859e308a85935d0add69ad44f0e31df29cc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8ba9b0cd5c202b83c9dcddafdeab23e8048481ec570dd2342bd69bf113ceb007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012446432e0baf7346980395c36669f7d889352b2d0094639dd65e53a9f81130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037561ac5324ed3f71f8ebe84de16a8760408f84d5ecaf0fe011ae023ae3731a2fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b6ce58a650c8fa134197c6a04c112a040245d47cf95cb05830e84527194d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f93f803a5363949fd3d069f35e823cc551332925fff20e21355261a2ce6ef700800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd02e6452b728fe76e5379337874733b742f92d567a909242bb40f85a1dbb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000738023f23097185f6631a2544a47cd6c4630b5f7be50ad6d5cd2f329f08dfa48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174eef1876d189710b58616d820a5b7a08fff00d1555342fbad8def21ddcc6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004719ae278b7125a3bafeadcdd2877ca28b0e4ce37d845f4a31b130241f7866aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178a4efb74d91686d1ae902e325dc7e37fb62e48f6d912eeeed2c56c3908fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6fc4d4cb0f9d0e94ea6d583daee9517794c1370c8b6e00b176d20e5cb66e520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1761e9aaac7151eef4a0eee0d9fb5bb5764ea65f45ba8c09e4a98140f098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d5a5790efd7a13da63c1454a803675ca03e3029e40c81d88c28c697687ce280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575be5c43ad3c8ab1b85d6757db5578ac9c19578f93b9f4c648f7a1a24b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8dcace7c7b515a92040a140a528a540ca1bc25843522e99efd1a19f3cdd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173805223cd61716e1411cc38e5dd40f04479d6dd8ca33d9c3b5321c9710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f5fae52c8a501fcf2a486a29167d96dd3e8982c1ecfa150cbe381b4ef580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004685e0b21fd5108412cff6b55234f4bbc0749779d0022f10ffcb4ede000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006669de6b46378688af0b48229aaab5e02bb7f2e39b45936a8aeefa02e86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d7d845ad5625cb23cf820f22d1e2e0b76f89ac94cce2e7f4957961e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008af285b71d550cc73f02f6e3461e4a0c4917284ebcf3755099e73d9b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001081a06e729ce4eba28c5b94e9eebd6c73a6e121b8c81e57a0ff08a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092732e84c0f53799467c51c0100fe157d1a795f768edd35220810c610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151ad5a495484b44f1b7e86fcb49e1a39f029d129e01b1247795b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e305272ed9e18396ec4b66c1f3882868171dcd1078487a7213f240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cb6627ef5b2a69ef5cfe14440ddb9fd9b52c244ed40b4bdfbd90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e895da1e3e8ca9c2ac3139c92293f395a4098d7e9e12625e986900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe5a3776eb23b77586b29296d1924a3a4aa8b967e10257ebb580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283e439d5c1db2ee20870e8196d12d90d5d1a5eb3ebf87ce62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009763dad28d877fbe45fafc6651ad21465e367810820d35f7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010414634bc2bfb1ba35792a1a3bda9366151d2a65ccb09194e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000462c5662023b4091f2f3a5bb0a7cdab73e4ce912ed59fd9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528855f22cdc0b494ba9bd5f058852de82990eda145a8ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019421c82ada3e5d4171d4da04ebbebc847ff77a34b076400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001472b7a07f653c6ff467e4fef39c6730972a9fec6112660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007042308c493ecf9c7e453324fe2534cbc2748973f8300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb049f3066c753ba9aa325d5ab150772f932e4e4970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d481571208afeb53b472caa4c1ce40dde1a295f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092b0da67b1fc43c07f3b90e242faf6fe8daa7f1f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d0482e989f57c8db486c97669dc9589cdf45f9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001018e307e88dc95bcd8bb7b3df9ac604eb2d001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073d363af916661a04c9a4260f46b6d934fe54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c921646e94852f27356c0421de9d7bbdb90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0828fc6430c4584760b505f5b70bb53f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013706cc72e3e9cf3feae7f1f90d518d73f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a31ecd2040d38041f616b5063f57e5080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ba93ee35379c82b6e74a875c4f80e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081fed33ecd21d5d751573567f530b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ea60c7182a38f0506641f3940630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058a53e137a6b5d2b6276c5c6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000426340cb1065dbb7d2c7873584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028dd23cffed48e6ace5150cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb3722f3fbf94fdda5a13400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3ee7e3ee378a3097846 0x29ebae858010cd0cdae063e2d18eb13bf9e055e21f29120fe5ec6c981f704290460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c07b97402cd5cd923aef9435702e0c4abc86dcd36ed41c0a5b58b07094fbf0eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000933690ca199ecdccdfb64970265eceb37af83e16d8d6ee2242bc2326c86e29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005685b9ea50d02b055b1b1f24063ba8efaf93954a088736ee1a9c2847793c2df0c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060b090070113a791d205dc6d727c056762ba14860efd2d823f3423d387990d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a072dc8c68b810e9bf60060dd2a20e7ebc7c2104ad50e1623401a5ff97d9132c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012471ec38413cdd61171a6173e2ad2fe0f9aeb6e919913b4d08075c9f5cd6a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006014fc026389e19300f51ea62ba509e7dffa25c22fc774578f5c2f023b88cd7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019305c234e3e9c92a85282390d7cb1577f22b0c70e808dcd8f5f77b6e9812580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f41fc24919597b36be2c7ac1e8ec9ebf3cd4d99b551c36c03ad385508e8e6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001351b0bc51c0fed77029461d6378acc7e11abf966641b1a06bbc3e41bde65f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97ce7950ef9b95282a23bc5246c907ed0a5debafe9b89d71e8ae0f46d5b9e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093926aae0f5bca1ad773bcd1ccd5f33bbbaa37c266787c15b7629cdc471a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039faa6fe3d30db31df2263e154192180436ba4e1effebc1c97485b5f9da778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f137d8daee09a5be76cf3daf056d439d89dd68bdfaa67aedc34ccb8d5ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d33f93f01bebce1aa48d75219bb42a40b080a01b401a84c217269d3d88bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8797b2b28e84adcb38134dfa3f3b8b9db4878bf49e344e584ab2524fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ecfd3d0f8cb17dfd598dc31e18c4b07044d9af294c87f82b66a13865a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b56dd3b11964765d28aab4b873165dd2d97137343a88bea15385061240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ecc61ab19f1f9ec0744924b116da16161566efb48e74f4df8b1620c6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c9cdaa91c22626a256e5d81715103a7b50fc50a3f6ec2f44cac11a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c8ce9aae962d30b9d1d8be2b5728d9ae19b320aa690ceb0399d644000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d2c7112c529db1dc9d7e5893674f6ebaf70c8f5e15857f0860b90f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022486ff654e52923df715235d9233b40509c00b33f2d19a42150809a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005686cda6223130cfeca9eec798b49517493dc15db283c5ee9640ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191834504da5eb335b753f4524f4429d71f63e5798ab3b00781fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0c610029aac7ee9fc630bdaaf60d08cf7d210ab26d767692990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7a40384a3e490d8d2ecae3c8a1722665e957f2f66bcafcb2bb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329cbbf04b1fa0d91f7ebf5903148eadde3a701f6f9b83c19c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006968aead4eace06798833c8eb9b9cc459bdd777d282f92feca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a96a6b82ca2d9d9f0b0b9a91c87f9537b1e1fb67a08fa2a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c2c514fe84b1b467a8bbf750fb1737ce79f7a52874baf7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000addd4deff802ddac940b7462ec331e2951ccf33a7b2d5e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a992d99da9e996f7072e8e7e31e5c6df23080cf8f8d42c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003707e410fd0f9a9a299131a0d010dc3625aa702ca5d720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ffbe0a2663a3f01eaca340119c776e7ab88452e54280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d61f497fe50fa94311df13cc76b02766405a50638b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000634907846b11ee86442c006e030165f6da18d27ccc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278ac6dddf0a1477778d06d0ac63a427af28a0a360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9b975c120b3489b122a04ff591d07c9c962954400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575e69d725c48392208c5e9997edf6cc1a508a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013083412b04193f77d5c2e7f40e802cf91169c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008de690352f1ac714b3e0dc43f17781ff64ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ee9648fdbb9c14f61cb894ec4a415316800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7d8747afb91cc5ff6863b6da44f2e4b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b87ba06dd904b27bb0e1b19521fa63c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094fe43f3b4c310740e9848ad5f5cb9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6bcc3ad53fdd666ac956d146e41380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dad8b5073edbe0f2ab7a6caa577000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec01a06d1c7de7bccef241c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041995e7c6368a8dc45359512b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026eab5122b7a574114d08a370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001275f25b2cf137024da3edc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092b0494b6b4b23a2311e 0x5d52199703caee8314d2572dc212e2ca48a33fb65a354a09cfaa64408c5c71d2cfa2937d5e9e156437fb84b91ac57e7781937ae7a 0x2bb19ab829fe42e987891ccc3bb6f434fe9af04ee334d0e4fb705f518fb65895ced55a92d3009b4c92fb19816f0dc6f80c5595eea
]

private theorem c2_LL_3_hne :
    (bsSlice 12 4 raw_sep_bpL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LL_3_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice 12 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_3_r0) = true := by decide +kernel

private theorem c2_LL_3_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (12 + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_3_r1) = true := by decide +kernel

private theorem c2_LL_3_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (12 + 2) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_3_r2) = true := by decide +kernel

private theorem c2_LL_3_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice ((12 + 2) + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_3_r3) = true := by decide +kernel

private theorem c2_LL_3_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 12 4 raw_sep_bpL_cL_2a_uvs) c2_LL_3_pms = true := by decide +kernel

private theorem c2_LL_3_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 1218323710770088 = true := by decide +kernel

private theorem c2_LL_3_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 74043929286024 = true := by decide +kernel

private theorem c2_LL_3_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 73472084128 = true := by decide +kernel

private theorem c2_LL_3_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 22696631912 = true := by decide +kernel

private theorem c2_LL_3_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 3965053898 = true := by decide +kernel

private theorem c2_LL_3_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 346834462 = true := by decide +kernel

private theorem c2_LL_3_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 16731371 = true := by decide +kernel

private theorem c2_LL_3_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 2363256 = true := by decide +kernel

private theorem c2_LL_3_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 124498 = true := by decide +kernel

private theorem c2_LL_3_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3.1 400 = true := by decide +kernel

private theorem c2_LL_3_hj :
    bsCheckConv80JoinFast c2_LL_3_pms ((c2_LL_3_r0 ++ c2_LL_3_r1) ++ (c2_LL_3_r2 ++ c2_LL_3_r3)) st_LL_ccc3 (1218323710770088 + 74043929286024) (73472084128 + 22696631912) (3965053898 + 346834462) (16731371 + 2363256) (124498 + 400) = true := by decide +kernel

theorem cert_LL_ccc3 :
    bTube2DEq (fStageC2Chunk true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc3 = true :=
  cert_fStageC2Chunk_v10 true 12 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a
    c2_LL_3_r0 c2_LL_3_r1 c2_LL_3_r2 c2_LL_3_r3 c2_LL_3_pms st_LL_ccc3 1218323710770088 74043929286024 73472084128 22696631912 3965053898 346834462 16731371 2363256 124498 400
    eq_pURev_bpL_cL_2a c2_LL_3_hne c2_LL_3_hp0 c2_LL_3_hp1 c2_LL_3_hp2 c2_LL_3_hp3 c2_LL_3_hpm c2_LL_3_hs0 c2_LL_3_hs1 c2_LL_3_hs2 c2_LL_3_hs3 c2_LL_3_hs4 c2_LL_3_hs5 c2_LL_3_hs6 c2_LL_3_hs7 c2_LL_3_hs8 c2_LL_3_hs9 c2_LL_3_hj

end TruthMines.UnconditionalPrimeGaps
