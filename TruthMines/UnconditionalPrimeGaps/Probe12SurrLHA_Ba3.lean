import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 41118852162863, Int.negSucc 57343019320862, Int.ofNat 1917656456235, Int.ofNat 43591271257667, Int.negSucc 52046928007142, Int.ofNat 28153484684896, Int.ofNat 2778988728078, Int.negSucc 19551840980310,
    Int.ofNat 18714779747756, Int.negSucc 9569346733451, Int.ofNat 1770393954971, Int.ofNat 1371789022762, Int.negSucc 1416948074374, Int.ofNat 686626805974, Int.negSucc 224180856551, Int.ofNat 64081370460,
    Int.negSucc 19711490611, Int.ofNat 3399477724, Int.ofNat 1593331370, Int.negSucc 908956853, Int.negSucc 328468467, Int.ofNat 412779650, Int.ofNat 9922429, Int.negSucc 185338304,
    Int.ofNat 46643140, Int.ofNat 76399610, Int.negSucc 37693789, Int.negSucc 23077759, Int.ofNat 26309502, Int.ofNat 6166188, Int.negSucc 16842171, Int.negSucc 1326948,
    Int.ofNat 8590553, Int.negSucc 4597718, Int.negSucc 6305576, Int.ofNat 6870799, Int.ofNat 5704046, Int.negSucc 3859976, Int.negSucc 2645017, Int.ofNat 394673,
    Int.negSucc 171287, Int.ofNat 861949, Int.ofNat 479589, Int.negSucc 572468, Int.ofNat 286501, Int.negSucc 63736, Int.negSucc 425127, Int.ofNat 315405,
    Int.ofNat 51026, Int.negSucc 126553, Int.ofNat 101551, Int.negSucc 48437, Int.negSucc 13226, Int.ofNat 25735, Int.negSucc 18711, Int.ofNat 9541,
    Int.negSucc 1159, Int.negSucc 1216, Int.ofNat 1615, Int.negSucc 1144, Int.ofNat 510, Int.negSucc 243, Int.ofNat 73, Int.negSucc 25,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12636846379436, Int.negSucc 32686116333661, Int.ofNat 46928762381991, Int.negSucc 51995370193996, Int.ofNat 39376811663093, Int.negSucc 15333723323625, Int.negSucc 6047101313023, Int.ofNat 15262943271556,
    Int.negSucc 13061907630972, Int.ofNat 6387372208645, Int.negSucc 1209595998276, Int.negSucc 784468920152, Int.ofNat 810618075480, Int.negSucc 376829352297, Int.ofNat 115995954688, Int.negSucc 32470711279,
    Int.ofNat 10397445675, Int.negSucc 1532634302, Int.negSucc 1147782551, Int.ofNat 549842588, Int.ofNat 190048013, Int.negSucc 246339975, Int.ofNat 3534718, Int.ofNat 94410725,
    Int.negSucc 24520227, Int.negSucc 34126459, Int.ofNat 24794614, Int.ofNat 17904208, Int.negSucc 12066610, Int.ofNat 210737, Int.ofNat 3768853, Int.negSucc 8660060,
    Int.negSucc 4458231, Int.ofNat 427875, Int.ofNat 750450, Int.ofNat 4186113, Int.ofNat 4807506, Int.negSucc 34743, Int.negSucc 4761079, Int.negSucc 2670398,
    Int.ofNat 1573938, Int.ofNat 1131660, Int.ofNat 366223, Int.ofNat 492835, Int.negSucc 622843, Int.negSucc 424626, Int.ofNat 248000, Int.negSucc 79582,
    Int.ofNat 79486, Int.ofNat 122385, Int.negSucc 107694, Int.ofNat 10840, Int.ofNat 5601, Int.negSucc 19756, Int.ofNat 15950, Int.negSucc 4740,
    Int.ofNat 1722, Int.ofNat 1279, Int.negSucc 1255, Int.ofNat 683, Int.negSucc 471, Int.ofNat 129, Int.negSucc 70, Int.ofNat 14,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 81210942035363, Int.ofNat 117392959612755, Int.negSucc 16259416154585, Int.negSucc 69393149634694, Int.ofNat 90674472611186, Int.negSucc 54067381569357, Int.ofNat 2480696020050, Int.ofNat 27209101251276,
    Int.negSucc 27896554269492, Int.ofNat 14295635220281, Int.negSucc 2263759920949, Int.negSucc 2542798774495, Int.ofNat 2465477177580, Int.negSucc 1190379085992, Int.ofNat 389433245440, Int.negSucc 109185213450,
    Int.ofNat 32823348674, Int.negSucc 6190706384, Int.negSucc 2224719126, Int.ofNat 1477016350, Int.ofNat 421749748, Int.negSucc 642077846, Int.ofNat 8143622, Int.ofNat 263897435,
    Int.negSucc 68111478, Int.negSucc 103233901, Int.ofNat 62795904, Int.ofNat 42540134, Int.negSucc 37686209, Int.negSucc 5275390, Int.ofNat 18786189, Int.negSucc 10313536,
    Int.negSucc 13385159, Int.ofNat 4029982, Int.ofNat 6510228, Int.ofNat 327617, Int.ofNat 2005962, Int.ofNat 3010383, Int.negSucc 4520670, Int.negSucc 4062859,
    Int.ofNat 2215975, Int.ofNat 1147221, Int.ofNat 186075, Int.ofNat 810247, Int.negSucc 940465, Int.negSucc 422226, Int.ofNat 496882, Int.negSucc 275919,
    Int.ofNat 102395, Int.ofNat 202437, Int.negSucc 187881, Int.ofNat 43061, Int.ofNat 10892, Int.negSucc 36389, Int.ofNat 28854, Int.negSucc 10426,
    Int.ofNat 2606, Int.ofNat 2148, Int.negSucc 2258, Int.ofNat 1311, Int.negSucc 768, Int.ofNat 246, Int.negSucc 107, Int.ofNat 25,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 36397398176731, Int.ofNat 93883066577505, Int.negSucc 132870383231626, Int.ofNat 142353463249890, Int.negSucc 100044478950600, Int.ofNat 28698605544177, Int.ofNat 28740874144659, Int.negSucc 47494532829173,
    Int.ofNat 34627059573997, Int.negSucc 12964367291488, Int.negSucc 996543638149, Int.ofNat 4703574478382, Int.negSucc 3267491116512, Int.ofNat 1333811324944, Int.negSucc 382719336426, Int.ofNat 103964075848,
    Int.negSucc 32849989579, Int.ofNat 4229113893, Int.ofNat 4108138377, Int.negSucc 1769590658, Int.negSucc 907304043, Int.ofNat 887234944, Int.ofNat 102987730, Int.negSucc 422112804,
    Int.ofNat 72074233, Int.ofNat 182528338, Int.negSucc 74146576, Int.negSucc 61096033, Int.ofNat 56821335, Int.ofNat 18239162, Int.negSucc 38975826, Int.negSucc 4565532,
    Int.ofNat 21135653, Int.negSucc 9002947, Int.negSucc 14610020, Int.ofNat 14879266, Int.ofNat 12288192, Int.negSucc 9229657, Int.negSucc 5740227, Int.ofNat 1688256,
    Int.negSucc 140154, Int.ofNat 1456569, Int.ofNat 943057, Int.negSucc 1104071, Int.ofNat 499666, Int.negSucc 129880, Int.negSucc 789706, Int.ofNat 616078,
    Int.ofNat 95869, Int.negSucc 246334, Int.ofNat 190600, Int.negSucc 90289, Int.negSucc 26408, Int.ofNat 49545, Int.negSucc 34642, Int.ofNat 17157,
    Int.negSucc 1587, Int.negSucc 2505, Int.ofNat 2982, Int.negSucc 2053, Int.ofNat 873, Int.negSucc 410, Int.ofNat 116, Int.negSucc 40,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83941457226419, Int.negSucc 137229347233900, Int.ofNat 63163902441483, Int.ofNat 13618896291652, Int.negSucc 57735695745971, Int.ofNat 59783827690053, Int.negSucc 35475648070451, Int.ofNat 8401851206748,
    Int.ofNat 6853425253103, Int.negSucc 9380291445882, Int.ofNat 5734859160818, Int.negSucc 1928047488922, Int.ofNat 110467160800, Int.ofNat 242793790718, Int.negSucc 132482450000, Int.ofNat 36243978879,
    Int.negSucc 9037019735, Int.ofNat 4244400067, Int.negSucc 1379120683, Int.negSucc 322205885, Int.ofNat 432082202, Int.negSucc 35706048, Int.negSucc 149792809, Int.ofNat 55103666,
    Int.ofNat 52543029, Int.negSucc 35878532, Int.negSucc 6853840, Int.ofNat 26428048, Int.negSucc 1216686, Int.negSucc 8282168, Int.negSucc 298644, Int.negSucc 2708433,
    Int.negSucc 3742471, Int.negSucc 3044796, Int.ofNat 2231284, Int.ofNat 6757115, Int.ofNat 3271092, Int.negSucc 1934102, Int.negSucc 4083050, Int.negSucc 1993701,
    Int.ofNat 1402177, Int.ofNat 1440896, Int.ofNat 273928, Int.ofNat 49017, Int.negSucc 345885, Int.negSucc 366098, Int.ofNat 47934, Int.ofNat 100019,
    Int.ofNat 62055, Int.ofNat 35857, Int.negSucc 37620, Int.negSucc 17765, Int.ofNat 3822, Int.negSucc 4288, Int.ofNat 2857, Int.ofNat 2107,
    Int.negSucc 234, Int.ofNat 690, Int.negSucc 203, Int.negSucc 139, Int.negSucc 11, Int.negSucc 70, Int.ofNat 8, Int.negSucc 9,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 42096007007018, Int.negSucc 109373743201616, Int.ofNat 158095663680204, Int.negSucc 176619507777274, Int.ofNat 136165750374883, Int.negSucc 57136725886996, Int.negSucc 13989103045628, Int.ofNat 45690243909193,
    Int.negSucc 40027792208467, Int.ofNat 19392724202781, Int.negSucc 3185046084728, Int.negSucc 2969698492928, Int.ofNat 2859994524972, Int.negSucc 1315214199384, Int.ofNat 391853047194, Int.negSucc 99144634289,
    Int.ofNat 31214948144, Int.negSucc 6589909254, Int.negSucc 2572478745, Int.ofNat 1918606291, Int.ofNat 296408153, Int.negSucc 719594387, Int.ofNat 91780697, Int.ofNat 265046775,
    Int.negSucc 103172841, Int.negSucc 91507606, Int.ofNat 75127658, Int.ofNat 32057207, Int.negSucc 40114190, Int.negSucc 229428, Int.ofNat 15884441, Int.negSucc 12605208,
    Int.negSucc 10539614, Int.ofNat 5129612, Int.ofNat 6031267, Int.ofNat 1119439, Int.ofNat 1806705, Int.ofNat 1246593, Int.negSucc 4890376, Int.negSucc 2891811,
    Int.ofNat 2730900, Int.ofNat 784638, Int.ofNat 35011, Int.ofNat 865088, Int.negSucc 1069349, Int.negSucc 414449, Int.ofNat 622730, Int.negSucc 308875,
    Int.ofNat 87627, Int.ofNat 215623, Int.negSucc 211932, Int.ofNat 54200, Int.ofNat 13341, Int.negSucc 40642, Int.ofNat 33396, Int.negSucc 13015,
    Int.ofNat 3246, Int.ofNat 2235, Int.negSucc 2680, Int.ofNat 1629, Int.negSucc 943, Int.ofNat 334, Int.negSucc 137, Int.ofNat 36,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 81498175376864, Int.ofNat 147567758660653, Int.negSucc 104301634145752, Int.ofNat 43988915224387, Int.ofNat 14373952471283, Int.negSucc 50986899379537, Int.ofNat 57136604621577, Int.negSucc 40344641092103,
    Int.ofNat 17238256505942, Int.negSucc 1122742099770, Int.negSucc 4625420433697, Int.ofNat 3941502935036, Int.negSucc 1769058481850, Int.ofNat 455938022930, Int.negSucc 61796863222, Int.ofNat 16090430806,
    Int.negSucc 10530024914, Int.negSucc 187008310, Int.ofNat 3349373671, Int.negSucc 1034349924, Int.negSucc 688033354, Int.ofNat 571709895, Int.ofNat 71411476, Int.negSucc 269062423,
    Int.ofNat 53802980, Int.ofNat 111856529, Int.negSucc 46342691, Int.negSucc 32745509, Int.ofNat 33922504, Int.ofNat 8096433, Int.negSucc 26004240, Int.negSucc 2946282,
    Int.ofNat 12551345, Int.negSucc 6809031, Int.negSucc 6452006, Int.ofNat 12445117, Int.ofNat 7048845, Int.negSucc 7787611, Int.negSucc 4801981, Int.ofNat 1179433,
    Int.ofNat 769721, Int.ofNat 1310961, Int.ofNat 580811, Int.negSucc 837554, Int.ofNat 115418, Int.negSucc 96963, Int.negSucc 448279, Int.ofNat 409014,
    Int.ofNat 99944, Int.negSucc 165589, Int.ofNat 98236, Int.negSucc 52305, Int.negSucc 17967, Int.ofNat 30950, Int.negSucc 19908, Int.ofNat 10595,
    Int.negSucc 707, Int.negSucc 1594, Int.ofNat 1806, Int.negSucc 1324, Int.ofNat 532, Int.negSucc 265, Int.ofNat 73, Int.negSucc 25,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 35218852550473, Int.ofNat 93793332392313, Int.negSucc 140553563362969, Int.ofNat 163156296932864, Int.negSucc 133858476188434, Int.ofNat 67006366240428, Int.negSucc 1748423953656, Int.negSucc 32376977786209,
    Int.ofNat 33451918476135, Int.negSucc 18589292625513, Int.ofNat 4824585642022, Int.ofNat 1392014321039, Int.negSucc 2076422219996, Int.ofNat 1065895460098, Int.negSucc 327608166387, Int.ofNat 75211489624,
    Int.negSucc 22056445415, Int.ofNat 6355137755, Int.ofNat 889501083, Int.negSucc 1437016730, Int.negSucc 1467291, Int.ofNat 448035103, Int.negSucc 101917456, Int.negSucc 158902971,
    Int.ofNat 87273843, Int.ofNat 57321761, Int.negSucc 44604224, Int.negSucc 11972652, Int.ofNat 26413127, Int.ofNat 915968, Int.negSucc 20835807, Int.negSucc 1146542,
    Int.ofNat 9260844, Int.negSucc 6373800, Int.negSucc 3496194, Int.ofNat 12003520, Int.ofNat 4981430, Int.negSucc 7834393, Int.negSucc 4259750, Int.ofNat 1308123,
    Int.ofNat 1118631, Int.ofNat 1176876, Int.ofNat 270671, Int.negSucc 648927, Int.ofNat 88961, Int.negSucc 219132, Int.negSucc 296789, Int.ofNat 400800,
    Int.ofNat 37211, Int.negSucc 125105, Int.ofNat 82205, Int.negSucc 56026, Int.negSucc 6535, Int.ofNat 23662, Int.negSucc 16902, Int.ofNat 10377,
    Int.negSucc 1599, Int.negSucc 870, Int.ofNat 1369, Int.negSucc 1154, Int.ofNat 492, Int.negSucc 258, Int.ofNat 78, Int.negSucc 28,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p1 : List (List Int) := [
  [
    Int.ofNat 74302198535421, Int.negSucc 146114194176585, Int.ofNat 129684083665963, Int.negSucc 85958369726397, Int.ofNat 20356530616819, Int.ofNat 39922258221334, Int.negSucc 67846918383884, Int.ofNat 58886348125769,
    Int.negSucc 31020885915651, Int.ofNat 6301755117633, Int.ofNat 5105190073790, Int.negSucc 5925143423860, Int.ofNat 3135949170945, Int.negSucc 1006623770877, Int.ofNat 216768162255, Int.negSucc 59490969389,
    Int.ofNat 25921337729, Int.negSucc 2444977804, Int.negSucc 4915562201, Int.ofNat 1715233184, Int.ofNat 1027238066, Int.negSucc 852981734, Int.negSucc 144248006, Int.ofNat 393932129,
    Int.negSucc 33129508, Int.negSucc 170188746, Int.ofNat 65394509, Int.ofNat 70920252, Int.negSucc 48594953, Int.negSucc 20278757, Int.ofNat 23873148, Int.negSucc 3373292,
    Int.negSucc 17953162, Int.ofNat 3051918, Int.ofNat 15364842, Int.ofNat 1164900, Int.negSucc 5563351, Int.ofNat 969356, Int.negSucc 2379246, Int.negSucc 2626737,
    Int.ofNat 3091901, Int.ofNat 655181, Int.negSucc 421477, Int.ofNat 971745, Int.negSucc 1225190, Int.negSucc 426802, Int.ofNat 888064, Int.negSucc 391181,
    Int.ofNat 29516, Int.ofNat 264606, Int.negSucc 254609, Int.ofNat 65421, Int.ofNat 26922, Int.negSucc 51882, Int.ofNat 39619, Int.negSucc 14621,
    Int.ofNat 2368, Int.ofNat 3051, Int.negSucc 3287, Int.ofNat 1877, Int.negSucc 1001, Int.ofNat 354, Int.negSucc 131, Int.ofNat 35,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 19926985157103, Int.negSucc 56599329800649, Int.ofNat 93093464458617, Int.negSucc 119456602067883, Int.ofNat 113586125299794, Int.negSucc 76949840900207, Int.ofNat 30295613160346, Int.ofNat 4169819216520,
    Int.negSucc 17453755004773, Int.ofNat 14913370289530, Int.negSucc 7237644894093, Int.ofNat 1651565762614, Int.ofNat 381329409602, Int.negSucc 454365304512, Int.ofNat 148354015257, Int.negSucc 13656738449,
    Int.ofNat 2780686861, Int.negSucc 7152865016, Int.ofNat 2968653929, Int.ofNat 757803304, Int.negSucc 1038438080, Int.ofNat 124891120, Int.ofNat 323766950, Int.negSucc 165392988,
    Int.negSucc 76683980, Int.ofNat 102587095, Int.ofNat 14097364, Int.negSucc 47937522, Int.ofNat 8989605, Int.ofNat 19524299, Int.negSucc 20537595, Int.negSucc 9908683,
    Int.ofNat 12730637, Int.negSucc 192825, Int.negSucc 4605903, Int.ofNat 8751736, Int.ofNat 4881771, Int.negSucc 8059625, Int.negSucc 4691500, Int.ofNat 2730604,
    Int.ofNat 1597539, Int.ofNat 442844, Int.ofNat 322253, Int.negSucc 718234, Int.negSucc 169511, Int.ofNat 77460, Int.negSucc 226292, Int.ofNat 252028,
    Int.ofNat 115034, Int.negSucc 144224, Int.ofNat 40048, Int.negSucc 13018, Int.negSucc 19894, Int.ofNat 21437, Int.negSucc 8834, Int.ofNat 3823,
    Int.ofNat 1152, Int.negSucc 1473, Int.ofNat 928, Int.negSucc 628, Int.ofNat 162, Int.negSucc 84, Int.ofNat 12, Int.negSucc 3,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65602276716213, Int.ofNat 136823818499903, Int.negSucc 139402686579095, Int.ofNat 113365985750887, Int.negSucc 53529882863437, Int.negSucc 14911530539534, Int.ofNat 58120512998355, Int.negSucc 62130502421857,
    Int.ofNat 39707658348515, Int.negSucc 13902732658213, Int.negSucc 1003714246929, Int.ofNat 4545828950617, Int.negSucc 2916886928304, Int.ofNat 1020878993681, Int.negSucc 220745376071, Int.ofNat 60085803523,
    Int.negSucc 33782618454, Int.ofNat 8596329449, Int.ofNat 4045383869, Int.negSucc 3027099162, Int.negSucc 285991135, Int.ofNat 1023860603, Int.negSucc 226196505, Int.negSucc 329827685,
    Int.ofNat 201123729, Int.ofNat 94488104, Int.negSucc 105695603, Int.negSucc 12824043, Int.ofNat 52039621, Int.negSucc 12154019, Int.negSucc 31773969, Int.ofNat 12268764,
    Int.ofNat 12392897, Int.negSucc 12927324, Int.ofNat 528714, Int.ofNat 15395208, Int.negSucc 1186543, Int.negSucc 11078173, Int.negSucc 745113, Int.ofNat 3323367,
    Int.ofNat 365006, Int.ofNat 912936, Int.ofNat 47514, Int.negSucc 1018831, Int.ofNat 328521, Int.negSucc 103982, Int.negSucc 357858, Int.ofNat 516466,
    Int.negSucc 25907, Int.negSucc 189860, Int.ofNat 135721, Int.negSucc 72783, Int.negSucc 4561, Int.ofNat 33790, Int.negSucc 25854, Int.ofNat 14734,
    Int.negSucc 3076, Int.negSucc 1369, Int.ofNat 2059, Int.negSucc 1670, Int.ofNat 793, Int.negSucc 371, Int.ofNat 126, Int.negSucc 40,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 430469983900, Int.ofNat 7155469825337, Int.negSucc 29114963290489, Int.ofNat 57179373687342, Int.negSucc 77650905050996, Int.ofNat 78080812082856, Int.negSucc 57187019910517, Int.ofNat 26696202640816,
    Int.negSucc 2022150290941, Int.negSucc 8983870964638, Int.ofNat 8850870673346, Int.negSucc 4677467930330, Int.ofNat 1462317464907, Int.negSucc 239508730158, Int.ofNat 53107349353, Int.negSucc 54137691052,
    Int.ofNat 20929175082, Int.ofNat 6185743160, Int.negSucc 7452669896, Int.ofNat 839692574, Int.ofNat 1782183784, Int.negSucc 913218054, Int.negSucc 304973081, Int.ofNat 483519830,
    Int.negSucc 16181465, Int.negSucc 207000144, Int.ofNat 73430888, Int.ofNat 75122020, Int.negSucc 56836701, Int.negSucc 21997441, Int.ofNat 26306404, Int.negSucc 1395235,
    Int.negSucc 17609850, Int.ofNat 5974066, Int.ofNat 17455680, Int.negSucc 1795957, Int.negSucc 9068052, Int.ofNat 166141, Int.negSucc 418226, Int.negSucc 631880,
    Int.ofNat 2783508, Int.negSucc 10672, Int.negSucc 630272, Int.ofNat 682659, Int.negSucc 1022139, Int.negSucc 234105, Int.ofNat 806018, Int.negSucc 312317,
    Int.negSucc 11480, Int.ofNat 191612, Int.negSucc 201984, Int.ofNat 56998, Int.ofNat 23669, Int.negSucc 41199, Int.ofNat 32027, Int.negSucc 11757,
    Int.ofNat 1545, Int.ofNat 2501, Int.negSucc 2752, Int.ofNat 1518, Int.negSucc 784, Int.ofNat 277, Int.negSucc 95, Int.ofNat 25,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 50410627645688, Int.negSucc 109102372170352, Int.ofNat 120784774524855, Int.negSucc 110754653455899, Int.ofNat 69287039795951, Int.negSucc 13193714040486, Int.negSucc 29331025031072, Int.ofNat 42445226493619,
    Int.negSucc 31687623470093, Int.ofNat 13803525019075, Int.negSucc 1545080168391, Int.negSucc 2495639795186, Int.ofNat 1990220895364, Int.negSucc 739379540304, Int.ofNat 144429924630, Int.negSucc 34043656915,
    Int.ofNat 29633241312, Int.negSucc 13053268965, Int.negSucc 1052263939, Int.ofNat 3117644687, Int.negSucc 820448681, Int.negSucc 456709037, Int.ofNat 417148074, Int.negSucc 9306215,
    Int.negSucc 139362494, Int.ofNat 52666752, Int.ofNat 43557457, Int.negSucc 33409798, Int.negSucc 8359351, Int.ofNat 9943672, Int.negSucc 9738411, Int.negSucc 3055034,
    Int.ofNat 5527506, Int.ofNat 988867, Int.ofNat 4566685, Int.ofNat 4050448, Int.negSucc 4381556, Int.negSucc 5531786, Int.negSucc 145035, Int.ofNat 2694988,
    Int.ofNat 1237952, Int.negSucc 299254, Int.negSucc 65934, Int.negSucc 225999, Int.negSucc 504981, Int.ofNat 115111, Int.ofNat 241059, Int.negSucc 37183,
    Int.ofNat 46490, Int.negSucc 14631, Int.negSucc 61304, Int.ofNat 28827, Int.negSucc 4210, Int.negSucc 4672, Int.ofNat 9560, Int.negSucc 4437,
    Int.ofNat 1959, Int.negSucc 136, Int.negSucc 653, Int.ofNat 400, Int.negSucc 307, Int.ofNat 122, Int.negSucc 51, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 17931673354028, Int.ofNat 35276539255259, Int.negSucc 27640064440102, Int.ofNat 4495172799151, Int.ofNat 29871210637045, Int.negSucc 57447416501895, Int.ofNat 62214065480778, Int.negSucc 44565030438552,
    Int.ofNat 19184875050370, Int.negSucc 917973871226, Int.negSucc 5591226788294, Int.ofNat 4623447656724, Int.negSucc 2032734013787, Int.ofNat 561359917722, Int.negSucc 153883841470, Int.ofNat 83983379012,
    Int.negSucc 33621153629, Int.negSucc 3135525628, Int.ofNat 8845985425, Int.negSucc 2245004183, Int.negSucc 1475306542, Int.ofNat 1253517089, Int.negSucc 36594655, Int.negSucc 441995204,
    Int.ofNat 172061894, Int.ofNat 138044279, Int.negSucc 102867693, Int.negSucc 37443355, Int.ofNat 51430801, Int.negSucc 4729963, Int.negSucc 31573542, Int.ofNat 12078353,
    Int.ofNat 14636293, Int.negSucc 7527658, Int.negSucc 332402, Int.ofNat 8653958, Int.negSucc 3059336, Int.negSucc 9410782, Int.ofNat 1361042, Int.ofNat 4801136,
    Int.negSucc 598321, Int.ofNat 163555, Int.ofNat 165879, Int.negSucc 1439737, Int.ofNat 569537, Int.ofNat 287363, Int.negSucc 584059, Int.ofNat 546078,
    Int.negSucc 1164, Int.negSucc 296962, Int.ofNat 199236, Int.negSucc 67952, Int.negSucc 22124, Int.ofNat 50291, Int.negSucc 34144, Int.ofNat 15934,
    Int.negSucc 2375, Int.negSucc 2684, Int.ofNat 2846, Int.negSucc 2004, Int.ofNat 944, Int.negSucc 401, Int.ofNat 136, Int.negSucc 41,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 30730192750795, Int.ofNat 67382210598927, Int.negSucc 78958214259997, Int.ofNat 82714015826509, Int.negSucc 69060359003192, Int.ofNat 40354503633982, Int.negSucc 9133557630584, Int.negSucc 11619860818152,
    Int.ofNat 17353890228623, Int.negSucc 12791933080450, Int.ofNat 5834746846111, Int.negSucc 1385067013273, Int.negSucc 70766934034, Int.ofNat 114752361706, Int.ofNat 15094185804, Int.negSucc 15070717162,
    Int.negSucc 15259222342, Int.ofNat 14722191008, Int.negSucc 2454376409, Int.negSucc 2670588499, Int.ofNat 1855638737, Int.negSucc 139116907, Int.negSucc 584634385, Int.ofNat 355460222,
    Int.ofNat 109824718, Int.negSucc 188675680, Int.ofNat 11020234, Int.ofNat 74245845, Int.negSucc 29199585, Int.negSucc 33309327, Int.ofNat 18456363, Int.ofNat 12874934,
    Int.negSucc 14398195, Int.ofNat 567519, Int.ofNat 17936771, Int.negSucc 2543635, Int.negSucc 14231952, Int.ofNat 448910, Int.ofNat 4834956, Int.ofNat 105380,
    Int.ofNat 677688, Int.negSucc 231845, Int.negSucc 762680, Int.ofNat 494647, Int.negSucc 529538, Int.negSucc 229542, Int.ofNat 708568, Int.negSucc 189189,
    Int.negSucc 146289, Int.ofNat 166133, Int.negSucc 124212, Int.ofNat 21292, Int.ofNat 32832, Int.negSucc 32986, Int.ofNat 21018, Int.negSucc 5747,
    Int.negSucc 880, Int.ofNat 2374, Int.negSucc 2050, Int.ofNat 972, Int.negSucc 438, Int.ofNat 137, Int.negSucc 38, Int.ofNat 8,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26320564174550, Int.negSucc 56838958908319, Int.ofNat 59467914679281, Int.negSucc 43180077098955, Int.ofNat 5740828097504, Int.ofNat 34178922403521, Int.negSucc 53986977882669, Int.ofNat 47116863996287,
    Int.negSucc 25551225501367, Int.ofNat 6048968151532, Int.ofNat 3177110788058, Int.negSucc 4081288459616, Int.ofNat 2137725695886, Int.negSucc 682958613298, Int.ofNat 188349490239, Int.negSucc 87389692675,
    Int.ofNat 36623259126, Int.ofNat 302261807, Int.negSucc 8283663836, Int.ofNat 2727026239, Int.ofNat 1093634747, Int.negSucc 1216333127, Int.ofNat 207741838, Int.ofNat 363667820,
    Int.negSucc 215562982, Int.negSucc 80887045, Int.ofNat 110294385, Int.ofNat 3490941, Int.negSucc 52445636, Int.ofNat 2533795, Int.ofNat 21052931, Int.negSucc 4515067,
    Int.negSucc 9960993, Int.ofNat 12339340, Int.ofNat 11081763, Int.negSucc 11377817, Int.negSucc 8773346, Int.ofNat 4235413, Int.ofNat 2402131, Int.ofNat 178009,
    Int.ofNat 768761, Int.negSucc 823011, Int.negSucc 126571, Int.ofNat 192818, Int.negSucc 767679, Int.ofNat 339820, Int.ofNat 493554, Int.negSucc 371936,
    Int.ofNat 58044, Int.ofNat 79891, Int.negSucc 137618, Int.ofNat 73740, Int.negSucc 3157, Int.negSucc 22051, Int.ofNat 24112, Int.negSucc 12395,
    Int.ofNat 3515, Int.ofNat 595, Int.negSucc 1817, Int.ofNat 1265, Int.negSucc 713, Int.ofNat 302, Int.negSucc 110, Int.ofNat 34,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 11069127195701, Int.negSucc 23823111224199, Int.ofNat 29850552867110, Int.negSucc 39998040743516, Int.ofNat 48729048819741, Int.negSucc 47947616549666, Int.ofNat 34905179762093, Int.negSucc 15738503019182,
    Int.ofNat 160591492372, Int.ofNat 6573819935608, Int.negSucc 6138491386221, Int.ofNat 3265983883476, Int.negSucc 1156709103570, Int.ofNat 335688058833, Int.negSucc 131995388558, Int.ofNat 52316212946,
    Int.ofNat 132235074, Int.negSucc 12978853593, Int.ofNat 4789893792, Int.ofNat 1579820519, Int.negSucc 2136934759, Int.ofNat 644920484, Int.ofNat 500982175, Int.negSucc 532900013,
    Int.negSucc 9887326, Int.ofNat 252458002, Int.negSucc 74988744, Int.negSucc 100279515, Int.ofNat 58024835, Int.ofNat 20536065, Int.negSucc 36168870, Int.ofNat 5932739,
    Int.ofNat 22994722, Int.negSucc 3053611, Int.negSucc 10388746, Int.ofNat 2310055, Int.ofNat 775601, Int.negSucc 5681378, Int.ofNat 2661427, Int.ofNat 4278056,
    Int.negSucc 2087141, Int.negSucc 72256, Int.ofNat 292940, Int.negSucc 1513758, Int.ofNat 905170, Int.ofNat 427539, Int.negSucc 721708, Int.ofNat 507816,
    Int.negSucc 24206, Int.negSucc 299635, Int.ofNat 226491, Int.negSucc 67536, Int.negSucc 26372, Int.ofNat 53058, Int.negSucc 35425, Int.ofNat 14857,
    Int.negSucc 1716, Int.negSucc 3146, Int.ofNat 2970, Int.negSucc 1901, Int.ofNat 875, Int.negSucc 342, Int.ofNat 112, Int.negSucc 31,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 24765837041448, Int.ofNat 53935939257075, Int.negSucc 59996904494434, Int.ofNat 54067189979251, Int.negSucc 30955798744558, Int.ofNat 151251768389, Int.ofNat 22518120295122, Int.negSucc 28256763744596,
    Int.ofNat 20524506079998, Int.negSucc 9181129367694, Int.ofNat 1584698495223, Int.ofNat 984970250600, Int.negSucc 870360446099, Int.ofNat 320626218220, Int.negSucc 87328908536, Int.ofNat 47725669756,
    Int.negSucc 27239987617, Int.ofNat 3974228108, Int.ofNat 4599016966, Int.negSucc 2848989498, Int.ofNat 313193254, Int.ofNat 695171640, Int.negSucc 613906974, Int.ofNat 40782590,
    Int.ofNat 284260756, Int.negSucc 130051802, Int.negSucc 92541044, Int.ofNat 81718867, Int.ofNat 8989431, Int.negSucc 47066722, Int.ofNat 16686736, Int.ofNat 23777209,
    Int.negSucc 15693314, Int.negSucc 1960520, Int.ofNat 13770674, Int.negSucc 7740465, Int.negSucc 11911556, Int.ofNat 5844999, Int.ofNat 6125299, Int.negSucc 1963798,
    Int.negSucc 849171, Int.ofNat 189029, Int.negSucc 594668, Int.ofNat 196428, Int.ofNat 445, Int.negSucc 85780, Int.ofNat 353123, Int.negSucc 90529,
    Int.negSucc 157033, Int.ofNat 94209, Int.negSucc 27777, Int.negSucc 10040, Int.ofNat 24087, Int.negSucc 13485, Int.ofNat 5315, Int.ofNat 686,
    Int.negSucc 2191, Int.ofNat 1335, Int.negSucc 732, Int.ofNat 164, Int.negSucc 5, Int.negSucc 30, Int.ofNat 21, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3923609339165, Int.negSucc 9686162333494, Int.ofNat 9688531983348, Int.ofNat 1074300901132, Int.negSucc 21846476683308, Int.ofNat 40225167556808, Int.negSucc 43825254197013, Int.ofNat 31805899770974,
    Int.negSucc 14078540536365, Int.ofNat 1141969805659, Int.ofNat 3621744796199, Int.negSucc 3154848932744, Int.ofNat 1493598368745, Int.negSucc 504392458853, Int.ofNat 172909555442, Int.negSucc 67718287669,
    Int.ofNat 11618100647, Int.ofNat 9201101897, Int.negSucc 6315853362, Int.ofNat 221239522, Int.ofNat 1872399390, Int.negSucc 1249242462, Int.negSucc 69077841, Int.ofNat 641471652,
    Int.negSucc 237585926, Int.negSucc 217280503, Int.ofNat 164602034, Int.ofNat 41788338, Int.negSucc 89005117, Int.ofNat 6745763, Int.ofNat 45728071, Int.negSucc 15684868,
    Int.negSucc 15887348, Int.ofNat 21276572, Int.ofNat 2899542, Int.negSucc 20203321, Int.negSucc 1267704, Int.ofNat 11248714, Int.ofNat 374860, Int.negSucc 2881140,
    Int.ofNat 833885, Int.negSucc 557749, Int.negSucc 393783, Int.ofNat 640772, Int.negSucc 588412, Int.ofNat 183561, Int.ofNat 579997, Int.negSucc 509503,
    Int.ofNat 4071, Int.ofNat 194916, Int.negSucc 175469, Int.ofNat 74507, Int.ofNat 11809, Int.negSucc 37406, Int.ofNat 31782, Int.negSucc 15337,
    Int.ofNat 3182, Int.ofNat 1648, Int.negSucc 2626, Int.ofNat 1794, Int.negSucc 936, Int.ofNat 393, Int.negSucc 139, Int.ofNat 42,
    Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 18222991964133, Int.negSucc 39292494786020, Int.ofNat 44714617087553, Int.negSucc 45820313772504, Int.ofNat 37553159473795, Int.negSucc 21118276893072, Int.ofNat 3408048790487, Int.ofNat 8223813219873,
    Int.negSucc 11145933052393, Int.ofNat 8135257515263, Int.negSucc 3842842440238, Int.ofNat 1107231203733, Int.negSucc 145333994235, Int.ofNat 11264344223, Int.negSucc 13225462770, Int.negSucc 8064264479,
    Int.ofNat 17121706087, Int.negSucc 7691050217, Int.negSucc 996765507, Int.ofNat 2966088612, Int.negSucc 1709358334, Int.negSucc 81496488, Int.ofNat 959555752, Int.negSucc 480799418,
    Int.negSucc 268766183, Int.ofNat 318899845, Int.ofNat 4901161, Int.negSucc 143734899, Int.ofNat 41221823, Int.ofNat 48466215, Int.negSucc 29311058, Int.negSucc 7878583,
    Int.ofNat 24226949, Int.ofNat 505915, Int.negSucc 20095100, Int.negSucc 1628105, Int.ofNat 9705733, Int.negSucc 195168, Int.negSucc 1113146, Int.ofNat 1358911,
    Int.negSucc 1315993, Int.ofNat 20222, Int.ofNat 310456, Int.negSucc 1065105, Int.ofNat 772890, Int.ofNat 504280, Int.negSucc 705825, Int.ofNat 253895,
    Int.ofNat 81972, Int.negSucc 233936, Int.ofNat 161098, Int.negSucc 30291, Int.negSucc 33700, Int.ofNat 43741, Int.negSucc 25729, Int.ofNat 8474,
    Int.ofNat 347, Int.negSucc 3091, Int.ofNat 2416, Int.negSucc 1348, Int.ofNat 576, Int.negSucc 202, Int.ofNat 59, Int.negSucc 14,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14199487621375, Int.ofNat 33179605970314, Int.negSucc 38394076436345, Int.ofNat 28064044942301, Int.ofNat 344943591539, Int.negSucc 30954300328993, Int.ofNat 44780646572368, Int.negSucc 36991245515834,
    Int.ofNat 18307304233586, Int.negSucc 2617091367586, Int.negSucc 4038888193335, Int.ofNat 4012903823011, Int.negSucc 2034039498244, Int.ofNat 692121620728, Int.negSucc 209696862952, Int.ofNat 78777047020,
    Int.negSucc 21193153525, Int.negSucc 5714336947, Int.ofNat 7629332222, Int.negSucc 1831275492, Int.negSucc 1618886246, Int.ofNat 1793870626, Int.negSucc 361252575, Int.negSucc 658861040,
    Int.ofNat 447779199, Int.ofNat 112920982, Int.negSucc 226741390, Int.ofNat 21089490, Int.ofNat 78690248, Int.negSucc 27631211, Int.negSucc 13084547, Int.ofNat 18368424,
    Int.ofNat 3439782, Int.negSucc 8786596, Int.negSucc 7810840, Int.ofNat 1312072, Int.ofNat 4639697, Int.ofNat 909852, Int.ofNat 262214, Int.negSucc 653642,
    Int.negSucc 888091, Int.ofNat 547438, Int.negSucc 476140, Int.negSucc 311765, Int.ofNat 896162, Int.negSucc 174051, Int.negSucc 322989, Int.ofNat 296558,
    Int.negSucc 146407, Int.negSucc 56106, Int.ofNat 123870, Int.negSucc 70457, Int.ofNat 12327, Int.ofNat 18213, Int.negSucc 19454, Int.ofNat 10885,
    Int.negSucc 3620, Int.negSucc 414, Int.ofNat 1264, Int.negSucc 1013, Int.ofNat 551, Int.negSucc 237, Int.ofNat 86, Int.negSucc 26,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4562800430059, Int.ofNat 7353100216396, Int.negSucc 6965622617112, Int.ofNat 15423825536767, Int.negSucc 30744787194534, Int.ofNat 41171249868519, Int.negSucc 37214572977068, Int.ofNat 21232310653719,
    Int.negSucc 4067957026915, Int.negSucc 5580878006929, Int.ofNat 6945499070135, Int.negSucc 4382772112115, Int.ofNat 1851353370395, Int.negSucc 591324701698, Int.ofNat 176173071998, Int.negSucc 49250369263,
    Int.ofNat 406723431, Int.ofNat 9979781781, Int.negSucc 3527599253, Int.negSucc 2451981408, Int.ofNat 3227276409, Int.negSucc 802982652, Int.negSucc 1246939132, Int.ofNat 1042234861,
    Int.ofNat 147418516, Int.negSucc 544348699, Int.ofNat 121020964, Int.ofNat 190359658, Int.negSucc 113242519, Int.negSucc 32984904, Int.ofNat 70033537, Int.negSucc 9701183,
    Int.negSucc 31754927, Int.ofNat 12395080, Int.ofNat 8934361, Int.negSucc 12948977, Int.negSucc 1093063, Int.ofNat 11753796, Int.negSucc 1547050, Int.negSucc 5579188,
    Int.ofNat 2485871, Int.negSucc 327339, Int.negSucc 1022390, Int.ofNat 1785530, Int.negSucc 886193, Int.negSucc 311827, Int.ofNat 981482, Int.negSucc 721374,
    Int.negSucc 29865, Int.ofNat 378856, Int.negSucc 286380, Int.ofNat 88618, Int.ofNat 38894, Int.negSucc 66113, Int.ofNat 45554, Int.negSucc 18490,
    Int.ofNat 1593, Int.ofNat 3833, Int.negSucc 3850, Int.ofNat 2321, Int.negSucc 1077, Int.ofNat 411, Int.negSucc 132, Int.ofNat 36,
    Int.negSucc 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11996339648245, Int.negSucc 25329390597705, Int.ofNat 28316333400264, Int.negSucc 29828267187388, Int.ofNat 25869316116085, Int.negSucc 15010112638781, Int.ofNat 861947561173, Int.ofNat 10098417096542,
    Int.negSucc 13749884625095, Int.ofNat 11116260996339, Int.negSucc 6288798697669, Int.ofNat 2561478058712, Int.negSucc 754390827982, Int.ofNat 167175175714, Int.negSucc 25658023585, Int.negSucc 6909464981,
    Int.ofNat 8536297374, Int.negSucc 1119795381, Int.negSucc 3257061824, Int.ofNat 3010832514, Int.negSucc 514258694, Int.negSucc 1537073304, Int.ofNat 1334937086, Int.ofNat 140176668,
    Int.negSucc 787017606, Int.ofNat 270011421, Int.ofNat 248241366, Int.negSucc 216272644, Int.negSucc 15080167, Int.ofNat 110990153, Int.negSucc 37698703, Int.negSucc 40779824,
    Int.ofNat 40144339, Int.ofNat 4564551, Int.negSucc 35791221, Int.ofNat 7168121, Int.ofNat 23913809, Int.negSucc 8038521, Int.negSucc 8777270, Int.ofNat 5094342,
    Int.ofNat 68087, Int.negSucc 1126163, Int.ofNat 896375, Int.negSucc 972431, Int.ofNat 657193, Int.ofNat 579725, Int.negSucc 976286, Int.ofNat 299362,
    Int.ofNat 230091, Int.negSucc 309417, Int.ofNat 166563, Int.negSucc 10950, Int.negSucc 53947, Int.ofNat 52228, Int.negSucc 26360, Int.ofNat 5378,
    Int.ofNat 3015, Int.negSucc 4166, Int.ofNat 2616, Int.negSucc 1163, Int.ofNat 386, Int.negSucc 89, Int.ofNat 8, Int.ofNat 4,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1280063524154, Int.ofNat 3777819433245, Int.negSucc 5195023336688, Int.ofNat 2574786720778, Int.ofNat 5462033938467, Int.negSucc 15276603569528, Int.ofNat 21091249040149, Int.negSucc 19948226301942,
    Int.ofNat 13746820297640, Int.negSucc 6826771669189, Int.ofNat 2235044670321, Int.negSucc 309269223833, Int.negSucc 120710408580, Int.ofNat 107221936567, Int.negSucc 56691972772, Int.ofNat 21800215386,
    Int.ofNat 3831463, Int.negSucc 5955435405, Int.ofNat 2648917579, Int.ofNat 1115133364, Int.negSucc 2239136881, Int.ofNat 1062842222, Int.ofNat 617850029, Int.negSucc 1009692293,
    Int.ofNat 189873757, Int.ofNat 403724967, Int.negSucc 259310634, Int.negSucc 53126643, Int.ofNat 133589176, Int.negSucc 33047398, Int.negSucc 40701703, Int.ofNat 36599029,
    Int.ofNat 2621943, Int.negSucc 32800882, Int.ofNat 5757047, Int.ofNat 21628498, Int.negSucc 5651688, Int.negSucc 7423870, Int.ofNat 3756900, Int.negSucc 16340,
    Int.negSucc 1072430, Int.ofNat 744847, Int.negSucc 649103, Int.ofNat 301514, Int.ofNat 700220, Int.negSucc 623849, Int.negSucc 99106, Int.ofNat 305784,
    Int.negSucc 176632, Int.ofNat 13725, Int.ofNat 75001, Int.negSucc 68074, Int.ofNat 29148, Int.ofNat 3265, Int.negSucc 14869, Int.ofNat 11882,
    Int.negSucc 5683, Int.ofNat 951, Int.ofNat 914, Int.negSucc 1074, Int.ofNat 691, Int.negSucc 334, Int.ofNat 132, Int.negSucc 44,
    Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p3 : List (List Int) := [
  [
    Int.negSucc 11943845002600, Int.ofNat 26393852909559, Int.negSucc 29946359079417, Int.ofNat 27307816566571, Int.negSucc 16387170501549, Int.ofNat 2725616330673, Int.ofNat 6086611094581, Int.negSucc 7158936592781,
    Int.ofNat 3413961881132, Int.ofNat 473924766341, Int.negSucc 2062785637774, Int.ofNat 1722381480094, Int.negSucc 841179102894, Int.ofNat 264902929504, Int.negSucc 64837635326, Int.ofNat 26501627336,
    Int.negSucc 13260059015, Int.ofNat 1009583853, Int.ofNat 3897883188, Int.negSucc 2660439092, Int.ofNat 6054585, Int.ofNat 1388073005, Int.negSucc 994120117, Int.negSucc 154113495,
    Int.ofNat 603830346, Int.negSucc 220603901, Int.negSucc 156934691, Int.ofNat 158674186, Int.negSucc 6800216, Int.negSucc 44711417, Int.ofNat 25176226, Int.negSucc 2599971,
    Int.negSucc 18116528, Int.ofNat 4679673, Int.ofNat 8550583, Int.negSucc 465155, Int.negSucc 250465, Int.negSucc 253102, Int.negSucc 2325928, Int.ofNat 832553,
    Int.ofNat 1082579, Int.negSucc 1531312, Int.ofNat 377427, Int.ofNat 1139311, Int.negSucc 796600, Int.negSucc 171991, Int.ofNat 429944, Int.negSucc 282984,
    Int.ofNat 24898, Int.ofNat 129110, Int.negSucc 113969, Int.ofNat 44658, Int.ofNat 7070, Int.negSucc 23274, Int.ofNat 18791, Int.negSucc 9580,
    Int.ofNat 2121, Int.ofNat 1118, Int.negSucc 1654, Int.ofNat 1164, Int.negSucc 601, Int.ofNat 253, Int.negSucc 90, Int.ofNat 27,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10632891838896, Int.negSucc 26546260959396, Int.ofNat 32396761321663, Int.negSucc 21843868568269, Int.negSucc 6601265543511, Int.ofNat 34916588251972, Int.negSucc 43880116732825, Int.ofNat 31175490155461,
    Int.negSucc 10321519254119, Int.negSucc 4303305945228, Int.ofNat 8340716954958, Int.negSucc 6004279635442, Int.ofNat 2734209906679, Int.negSucc 883164417283, Int.ofNat 246975602987, Int.negSucc 77942675068,
    Int.ofNat 15872137738, Int.ofNat 7444781722, Int.negSucc 6107966227, Int.negSucc 873809446, Int.ofNat 3239859410, Int.negSucc 1328979194, Int.negSucc 960819962, Int.ofNat 1166231643,
    Int.negSucc 56821264, Int.negSucc 514659004, Int.ofNat 223317505, Int.ofNat 135469261, Int.negSucc 120815102, Int.negSucc 10264690, Int.ofNat 36379338, Int.negSucc 8833214,
    Int.negSucc 15076720, Int.ofNat 850493, Int.ofNat 14551297, Int.ofNat 2627980, Int.negSucc 10035601, Int.ofNat 281378, Int.ofNat 3710698, Int.negSucc 1628720,
    Int.negSucc 591723, Int.ofNat 337699, Int.ofNat 339893, Int.ofNat 457872, Int.negSucc 660742, Int.negSucc 34106, Int.ofNat 403237, Int.negSucc 332653,
    Int.ofNat 62047, Int.ofNat 145126, Int.negSucc 150939, Int.ofNat 59947, Int.ofNat 13496, Int.negSucc 33721, Int.ofNat 23212, Int.negSucc 9172,
    Int.ofNat 715, Int.ofNat 1906, Int.negSucc 1763, Int.ofNat 1006, Int.negSucc 438, Int.ofNat 154, Int.negSucc 44, Int.ofNat 9,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1357661865838, Int.ofNat 430619852067, Int.negSucc 2829276058431, Int.negSucc 6572667487017, Int.ofNat 26263951657314, Int.negSucc 41216078011377, Int.ofNat 38678709555986, Int.negSucc 20972755541980,
    Int.ofNat 1420434665484, Int.ofNat 9177173842392, Int.negSucc 9871133468778, Int.ofNat 6041584662886, Int.negSucc 2527639513143, Int.ofNat 787430155338, Int.negSucc 217738744543, Int.ofNat 59490215905,
    Int.negSucc 5590487559, Int.negSucc 6936844758, Int.ofNat 1630953564, Int.ofNat 3070678036, Int.negSucc 2170761013, Int.negSucc 767653935, Int.ofNat 1679218725, Int.negSucc 350107505,
    Int.negSucc 763636726, Int.ofNat 505979811, Int.ofNat 175369701, Int.negSucc 297528516, Int.ofNat 43618360, Int.ofNat 105680134, Int.negSucc 73529352, Int.negSucc 19894911,
    Int.ofNat 43893243, Int.negSucc 3715359, Int.negSucc 20376797, Int.ofNat 10603225, Int.ofNat 10335230, Int.negSucc 11767625, Int.negSucc 2720041, Int.ofNat 6906773,
    Int.negSucc 2268595, Int.negSucc 589631, Int.ofNat 1738269, Int.negSucc 1908010, Int.ofNat 878825, Int.ofNat 639233, Int.negSucc 1380716, Int.ofNat 772212,
    Int.ofNat 186596, Int.negSucc 540820, Int.ofNat 359037, Int.negSucc 71917, Int.negSucc 78737, Int.ofNat 94696, Int.negSucc 56093, Int.ofNat 17934,
    Int.ofNat 1428, Int.negSucc 6305, Int.ofNat 5008, Int.negSucc 2700, Int.ofNat 1143, Int.negSucc 397, Int.ofNat 114, Int.negSucc 27,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 9296864403951, Int.ofNat 19848943513609, Int.negSucc 23091612075367, Int.ofNat 25924163928410, Int.negSucc 24081761865313, Int.ofNat 14911278950314, Int.negSucc 1108486652747, Int.negSucc 10581655420501,
    Int.ofNat 15038601991795, Int.negSucc 12590822349401, Int.ofNat 7376742114085, Int.negSucc 3122796576983, Int.ofNat 960460548758, Int.negSucc 225799377023, Int.ofNat 46151498778, Int.negSucc 4006630878,
    Int.negSucc 4250108686, Int.ofNat 966431058, Int.ofNat 1907053466, Int.negSucc 1269087413, Int.negSucc 682041811, Int.ofNat 1368544707, Int.negSucc 317021359, Int.negSucc 746948339,
    Int.ofNat 580307626, Int.ofNat 145812469, Int.negSucc 362541823, Int.ofNat 102862078, Int.ofNat 120510580, Int.negSucc 122989670, Int.ofNat 350670, Int.ofNat 70532336,
    Int.negSucc 40933234, Int.negSucc 26442888, Int.ofNat 46617424, Int.ofNat 3987578, Int.negSucc 34158869, Int.ofNat 6403628, Int.ofNat 15335307, Int.negSucc 7627170,
    Int.negSucc 2206439, Int.ofNat 2739378, Int.negSucc 1226610, Int.ofNat 1307909, Int.negSucc 407560, Int.negSucc 1281288, Int.ofNat 1375925, Int.negSucc 249347,
    Int.negSucc 518744, Int.ofNat 530179, Int.negSucc 211593, Int.negSucc 34863, Int.ofNat 111849, Int.negSucc 85272, Int.ofNat 35381, Int.negSucc 3476,
    Int.negSucc 7431, Int.ofNat 7130, Int.negSucc 4009, Int.ofNat 1641, Int.negSucc 499, Int.ofNat 99, Int.negSucc 2, Int.negSucc 8,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6009817768986, Int.negSucc 16459450488969, Int.ofNat 22415675101370, Int.negSucc 16602653306480, Int.negSucc 4156406236699, Int.ofNat 28166340131565, Int.negSucc 40062863478652, Int.ofNat 34724306968171,
    Int.negSucc 19617483360716, Int.ofNat 5803330060080, Int.ofNat 1127400088241, Int.negSucc 2332063699326, Int.ofNat 1377502843164, Int.negSucc 510306467675, Int.ofNat 156176009066, Int.negSucc 51581920293,
    Int.ofNat 11146562539, Int.ofNat 3951708587, Int.negSucc 3025210300, Int.negSucc 1102924384, Int.ofNat 1948599246, Int.negSucc 211784264, Int.negSucc 1149367101, Int.ofNat 732247565,
    Int.ofNat 335944629, Int.negSucc 558642767, Int.ofNat 93049505, Int.ofNat 221552129, Int.negSucc 162620723, Int.negSucc 27415656, Int.ofNat 100727011, Int.negSucc 44790201,
    Int.negSucc 42286225, Int.ofNat 61317060, Int.ofNat 10070224, Int.negSucc 48435716, Int.ofNat 6292418, Int.ofNat 24355400, Int.negSucc 10010280, Int.negSucc 5970641,
    Int.ofNat 4836470, Int.negSucc 673704, Int.ofNat 642134, Int.ofNat 28365, Int.negSucc 1668634, Int.ofNat 1287753, Int.ofNat 210506, Int.negSucc 839151,
    Int.ofNat 518733, Int.negSucc 29003, Int.negSucc 190417, Int.ofNat 169556, Int.negSucc 70336, Int.negSucc 3445, Int.ofNat 27722, Int.negSucc 22624,
    Int.ofNat 10388, Int.negSucc 1978, Int.negSucc 1234, Int.ofNat 1527, Int.negSucc 959, Int.ofNat 447, Int.negSucc 169, Int.ofNat 54,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2079494912353, Int.negSucc 355568036325, Int.negSucc 3297137879005, Int.negSucc 5704569055699, Int.ofNat 26611638062675, Int.negSucc 43726947353689, Int.ofNat 42824613313630, Int.negSucc 25242953198759,
    Int.ofNat 4505167943075, Int.ofNat 7632781059647, Int.negSucc 9416661460618, Int.ofNat 6039695129028, Int.negSucc 2589605588898, Int.ofNat 808970435295, Int.negSucc 218408369137, Int.ofNat 61616857993,
    Int.negSucc 10006997978, Int.negSucc 4863319233, Int.ofNat 2441427975, Int.ofNat 1407700324, Int.negSucc 1217307768, Int.negSucc 609579815, Int.ofNat 985876543, Int.ofNat 104872650,
    Int.negSucc 719022832, Int.ofNat 270413135, Int.ofNat 283239143, Int.negSucc 305815489, Int.ofNat 4163629, Int.ofNat 163787095, Int.negSucc 95818347, Int.negSucc 50384692,
    Int.ofNat 99583306, Int.negSucc 16837, Int.negSucc 74049316, Int.ofNat 20879311, Int.ofNat 37763477, Int.negSucc 22859025, Int.negSucc 8650038, Int.ofNat 10745737,
    Int.negSucc 2135709, Int.ofNat 838164, Int.ofNat 89591, Int.negSucc 3090811, Int.ofNat 2832174, Int.ofNat 131973, Int.negSucc 1856030, Int.ofNat 1349211,
    Int.negSucc 125836, Int.negSucc 516371, Int.ofNat 474109, Int.negSucc 184864, Int.negSucc 26484, Int.ofNat 90311, Int.negSucc 69232, Int.ofNat 30121,
    Int.negSucc 4435, Int.negSucc 4898, Int.ofNat 5304, Int.negSucc 3221, Int.ofNat 1469, Int.negSucc 542, Int.ofNat 167, Int.negSucc 43,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3023111669783, Int.ofNat 4635774265145, Int.negSucc 4343354843101, Int.ofNat 10662790860269, Int.negSucc 20903397294613, Int.ofNat 25282849907688, Int.negSucc 17847121869256, Int.ofNat 3125435089509,
    Int.ofNat 9012029741998, Int.negSucc 12839900981551, Int.ofNat 9982260027747, Int.negSucc 5300417989569, Int.ofNat 2015712484914, Int.negSucc 567013175052, Int.ofNat 134669662893, Int.negSucc 33693239784,
    Int.ofNat 5579633172, Int.ofNat 2277821529, Int.negSucc 1528288336, Int.negSucc 299051014, Int.ofNat 484109236, Int.ofNat 57791041, Int.negSucc 28513532, Int.negSucc 273410775,
    Int.ofNat 156160588, Int.ofNat 174644691, Int.negSucc 259611577, Int.ofNat 51929217, Int.ofNat 144114629, Int.negSucc 139741014, Int.negSucc 7211485, Int.ofNat 113283988,
    Int.negSucc 50024492, Int.negSucc 60311334, Int.ofNat 57192653, Int.ofNat 15107473, Int.negSucc 40163329, Int.ofNat 9065364, Int.ofNat 14047980, Int.negSucc 9709591,
    Int.ofNat 1977597, Int.ofNat 686358, Int.negSucc 2777289, Int.ofNat 3440392, Int.negSucc 1282090, Int.negSucc 1371942, Int.ofNat 1971117, Int.negSucc 808560,
    Int.negSucc 334088, Int.ofNat 624850, Int.negSucc 364091, Int.ofNat 56602, Int.ofNat 86988, Int.negSucc 94559, Int.ofNat 51119, Int.negSucc 13149,
    Int.negSucc 4033, Int.ofNat 6815, Int.negSucc 4483, Int.ofNat 2034, Int.negSucc 691, Int.ofNat 170, Int.negSucc 23, Int.negSucc 3,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3555773795451, Int.ofNat 8785353827879, Int.negSucc 9283255726059, Int.ofNat 2062293385251, Int.ofNat 10476292220150, Int.negSucc 17787903133693, Int.ofNat 12899018171072, Int.ofNat 122905063633,
    Int.negSucc 11242745705662, Int.ofNat 14376683380227, Int.negSucc 10943638966921, Int.ofNat 5792661185080, Int.negSucc 2198283649284, Int.ofNat 605700164295, Int.negSucc 137203194147, Int.ofNat 36937007174,
    Int.negSucc 9325587072, Int.negSucc 1744644776, Int.ofNat 2623056893, Int.negSucc 2990552, Int.negSucc 1166112361, Int.ofNat 552934367, Int.ofNat 227123717, Int.negSucc 384839773,
    Int.ofNat 167544218, Int.ofNat 17369550, Int.negSucc 80696540, Int.ofNat 85621773, Int.negSucc 72081247, Int.negSucc 1517175, Int.ofNat 91069284, Int.negSucc 66808507,
    Int.negSucc 30906238, Int.ofNat 71690979, Int.negSucc 22275911, Int.negSucc 40151067, Int.ofNat 35392881, Int.ofNat 6758311, Int.negSucc 20040687, Int.ofNat 6499498,
    Int.ofNat 3110920, Int.negSucc 3259338, Int.ofNat 2111759, Int.negSucc 1449866, Int.negSucc 253484, Int.ofNat 1502194, Int.negSucc 1046079, Int.ofNat 14601,
    Int.ofNat 450896, Int.negSucc 351388, Int.ofNat 110339, Int.ofNat 40451, Int.negSucc 77134, Int.ofNat 50365, Int.negSucc 14664, Int.negSucc 4487,
    Int.ofNat 7838, Int.negSucc 4746, Int.ofNat 1593, Int.negSucc 83, Int.negSucc 280, Int.ofNat 222, Int.negSucc 111, Int.ofNat 43,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p4 : List (List Int) := [
  [
    Int.ofNat 8250941988570, Int.negSucc 19980922920993, Int.ofNat 22996038560224, Int.negSucc 13727501053816, Int.negSucc 6847481169831, Int.ofNat 23853620033130, Int.negSucc 24450670803755, Int.ofNat 10577032341410,
    Int.ofNat 5176240029721, Int.negSucc 12759733904576, Int.ofNat 11535202548632, Int.negSucc 6694406729315, Int.ofNat 2718505979182, Int.negSucc 804964711879, Int.ofNat 203290885606, Int.negSucc 58877422472,
    Int.ofNat 12891122826, Int.ofNat 3933767598, Int.negSucc 3570081707, Int.negSucc 698831268, Int.ofNat 1713370332, Int.negSucc 204466592, Int.negSucc 873126087, Int.ofNat 510657882,
    Int.ofNat 237576165, Int.negSucc 407943593, Int.ofNat 104864630, Int.ofNat 114296581, Int.negSucc 110312746, Int.ofNat 54778134, Int.ofNat 3098216, Int.negSucc 43656702,
    Int.ofNat 48065239, Int.negSucc 18524978, Int.negSucc 30267188, Int.ofNat 38518563, Int.negSucc 379940, Int.negSucc 20876660, Int.ofNat 8909091, Int.ofNat 3039313,
    Int.negSucc 2499688, Int.ofNat 968579, Int.negSucc 1879557, Int.ofNat 934097, Int.ofNat 970920, Int.negSucc 1232234, Int.ofNat 415800, Int.ofNat 169645,
    Int.negSucc 299265, Int.ofNat 215687, Int.negSucc 75140, Int.negSucc 32143, Int.ofNat 61932, Int.negSucc 39195, Int.ofNat 9401, Int.ofNat 5259,
    Int.negSucc 6686, Int.ofNat 3539, Int.negSucc 929, Int.negSucc 152, Int.ofNat 325, Int.negSucc 216, Int.ofNat 101, Int.negSucc 38,
    Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5066836200062, Int.ofNat 13796219711568, Int.negSucc 17207731775192, Int.ofNat 8144686200854, Int.ofNat 12773927818120, Int.negSucc 30525592468639, Int.ofNat 31549437434279, Int.negSucc 17095088237998,
    Int.negSucc 238851726238, Int.ofNat 9737404664391, Int.negSucc 10063014377705, Int.ofNat 6142435003144, Int.negSucc 2579003741042, Int.ofNat 798264505922, Int.negSucc 215125108478, Int.ofNat 60965630914,
    Int.negSucc 9729440055, Int.negSucc 5315508603, Int.ofNat 2808190725, Int.ofNat 1341300669, Int.negSucc 1447603271, Int.negSucc 267258066, Int.ofNat 827012657, Int.negSucc 58536918,
    Int.negSucc 540117355, Int.ofNat 269599029, Int.ofNat 208059712, Int.negSucc 275065581, Int.ofNat 64534775, Int.ofNat 115501763, Int.negSucc 119680524, Int.ofNat 17650845,
    Int.ofNat 47188314, Int.negSucc 44398362, Int.ofNat 6199892, Int.ofNat 21374206, Int.negSucc 11056715, Int.negSucc 7226652, Int.ofNat 3996109, Int.ofNat 5613090,
    Int.negSucc 3130932, Int.negSucc 3351208, Int.ofNat 3311896, Int.negSucc 256214, Int.negSucc 997806, Int.ofNat 975127, Int.negSucc 705591, Int.ofNat 181833,
    Int.ofNat 330177, Int.negSucc 438333, Int.ofNat 221053, Int.ofNat 6748, Int.negSucc 94737, Int.ofNat 77924, Int.negSucc 34369, Int.ofNat 5139,
    Int.ofNat 5346, Int.negSucc 5731, Int.ofNat 3396, Int.negSucc 1483, Int.ofNat 503, Int.negSucc 128, Int.ofNat 20, Int.ofNat 1,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3508549783129, Int.ofNat 6638640076428, Int.negSucc 7576166194521, Int.ofNat 12262471313660, Int.negSucc 17989948004469, Int.ofNat 18439469296783, Int.negSucc 10858835393083, Int.negSucc 461674295625,
    Int.ofNat 8560055948427, Int.negSucc 10209211083173, Int.ofNat 7356502614296, Int.negSucc 3704015189824, Int.ofNat 1357903249120, Int.negSucc 384484728339, Int.ofNat 98324938442, Int.negSucc 22457200010,
    Int.negSucc 369271321, Int.ofNat 3148187940, Int.negSucc 34336699, Int.negSucc 1302666200, Int.ofNat 390417059, Int.ofNat 500699068, Int.negSucc 281406057, Int.negSucc 294806836,
    Int.ofNat 259356100, Int.ofNat 158736119, Int.negSucc 277294578, Int.ofNat 58047417, Int.ofNat 165805380, Int.negSucc 159277935, Int.negSucc 5963869, Int.ofNat 104656082,
    Int.negSucc 67707157, Int.negSucc 25779334, Int.ofNat 60536883, Int.negSucc 7641084, Int.negSucc 35872288, Int.ofNat 12972187, Int.ofNat 18027352, Int.negSucc 11338761,
    Int.negSucc 5475444, Int.ofNat 6219327, Int.negSucc 793694, Int.negSucc 523653, Int.ofNat 511818, Int.negSucc 1217984, Int.ofNat 1111586, Int.negSucc 55894,
    Int.negSucc 665736, Int.ofNat 594124, Int.negSucc 196695, Int.negSucc 78866, Int.ofNat 143570, Int.negSucc 96950, Int.ofNat 36687, Int.negSucc 1661,
    Int.negSucc 9158, Int.ofNat 8179, Int.negSucc 4569, Int.ofNat 1923, Int.negSucc 633, Int.ofNat 158, Int.negSucc 24, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8275217794853, Int.negSucc 21802537404746, Int.ofNat 28837610665976, Int.negSucc 22130788218293, Int.negSucc 1590981522129, Int.ofNat 28337916319229, Int.negSucc 40698140199637, Int.ofNat 33811101027920,
    Int.negSucc 17003428784411, Int.ofNat 2724628030637, Int.ofNat 3481064189178, Int.negSucc 3610938670629, Int.ofNat 1877174160923, Int.negSucc 647994847551, Int.ofNat 185279369137, Int.negSucc 60653765763,
    Int.ofNat 15379156159, Int.ofNat 3550627158, Int.negSucc 4277355142, Int.negSucc 145833700, Int.ofNat 1732879828, Int.negSucc 528250559, Int.negSucc 683556380, Int.ofNat 466643231,
    Int.ofNat 301383805, Int.negSucc 392545775, Int.negSucc 36665611, Int.ofNat 284559139, Int.negSucc 143433274, Int.negSucc 103942274, Int.ofNat 155435791, Int.negSucc 32413469,
    Int.negSucc 82654305, Int.ofNat 73205163, Int.ofNat 23564117, Int.negSucc 62405153, Int.ofNat 5602164, Int.ofNat 37706539, Int.negSucc 15201753, Int.negSucc 13382914,
    Int.ofNat 10550155, Int.ofNat 2177, Int.negSucc 1520306, Int.ofNat 926192, Int.negSucc 1894224, Int.ofNat 1508195, Int.ofNat 264779, Int.negSucc 1192102,
    Int.ofNat 802892, Int.negSucc 94555, Int.negSucc 250670, Int.ofNat 239031, Int.negSucc 108319, Int.ofNat 9740, Int.ofNat 26373, Int.negSucc 24561,
    Int.ofNat 12484, Int.negSucc 3558, Int.negSucc 199, Int.ofNat 927, Int.negSucc 655, Int.ofNat 313, Int.negSucc 118, Int.ofNat 37,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4219570697807, Int.ofNat 15864245354034, Int.negSucc 23871699317676, Int.ofNat 8917882083555, Int.ofNat 29244279841246, Int.negSucc 63451206692851, Int.ofNat 67507041682369, Int.negSucc 41696641791770,
    Int.ofNat 8280212643133, Int.ofNat 12171759734301, Int.negSucc 15624796327108, Int.ofNat 10211848222471, Int.negSucc 4440832528367, Int.ofNat 1401208582817, Int.negSucc 381216938154, Int.ofNat 110680343377,
    Int.negSucc 19818168233, Int.negSucc 8835177177, Int.ofNat 5543139506, Int.ofNat 2040434571, Int.negSucc 2852687969, Int.negSucc 14775163, Int.ofNat 1348898132, Int.negSucc 324371827,
    Int.negSucc 613980128, Int.ofNat 302852602, Int.ofNat 301329619, Int.negSucc 294689382, Int.negSucc 98873327, Int.ofNat 243690688, Int.negSucc 52296369, Int.negSucc 145638691,
    Int.ofNat 123158518, Int.ofNat 54586182, Int.negSucc 125370116, Int.ofNat 8720791, Int.ofNat 83269219, Int.negSucc 34437519, Int.negSucc 30142979, Int.ofNat 23820882,
    Int.ofNat 648018, Int.negSucc 3071580, Int.ofNat 997101, Int.negSucc 4315555, Int.ofNat 4248216, Int.ofNat 440336, Int.negSucc 3285375, Int.ofNat 2240853,
    Int.negSucc 92483, Int.negSucc 924278, Int.ofNat 777266, Int.negSucc 277762, Int.negSucc 56416, Int.ofNat 146799, Int.negSucc 106150, Int.ofNat 43454,
    Int.negSucc 5038, Int.negSucc 7798, Int.ofNat 7723, Int.negSucc 4482, Int.ofNat 1968, Int.negSucc 699, Int.ofNat 205, Int.negSucc 49,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2710488786110, Int.ofNat 2220590927078, Int.negSucc 472728016945, Int.ofNat 11809300439509, Int.negSucc 32713678740029, Int.ofNat 45173506279111, Int.negSucc 36378275529287, Int.ofNat 12297648162066,
    Int.ofNat 9907657903652, Int.negSucc 18823406854483, Int.ofNat 15805724670070, Int.negSucc 8746918238379, Int.ofNat 3441277530158, Int.negSucc 1015979470880, Int.ofNat 262383209587, Int.negSucc 68110458813,
    Int.ofNat 7905030874, Int.ofNat 6425483248, Int.negSucc 2167315721, Int.negSucc 2082792706, Int.ofNat 1481123673, Int.ofNat 576873901, Int.negSucc 873917564, Int.negSucc 67574600,
    Int.ofNat 434855221, Int.negSucc 40606466, Int.negSucc 237261371, Int.ofNat 52042081, Int.ofNat 157397264, Int.negSucc 81274928, Int.negSucc 93782255, Int.ofNat 120986133,
    Int.ofNat 23318627, Int.negSucc 132147368, Int.ofNat 42044935, Int.ofNat 89374464, Int.negSucc 64527090, Int.negSucc 26446386, Int.ofNat 37703927, Int.negSucc 4093003,
    Int.negSucc 4167015, Int.negSucc 316993, Int.negSucc 4474598, Int.ofNat 7813145, Int.negSucc 2063319, Int.negSucc 4192046, Int.ofNat 4429443, Int.negSucc 1207697,
    Int.negSucc 1134238, Int.ofNat 1438003, Int.negSucc 725123, Int.ofNat 50768, Int.ofNat 228394, Int.negSucc 215450, Int.ofNat 108637, Int.negSucc 25039,
    Int.negSucc 10430, Int.ofNat 15319, Int.negSucc 9981, Int.ofNat 4648, Int.negSucc 1691, Int.ofNat 487, Int.negSucc 106, Int.ofNat 14,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4926120157385, Int.negSucc 12983282193838, Int.ofNat 19159795282400, Int.negSucc 21142003880984, Int.ofNat 13530789476449, Int.ofNat 2124530609636, Int.negSucc 17823473553244, Int.ofNat 25448826627313,
    Int.negSucc 23005293729121, Int.ofNat 14890439260387, Int.negSucc 6991723142311, Int.ofNat 2288953605568, Int.negSucc 463780407429, Int.ofNat 30451462116, Int.ofNat 19441250109, Int.negSucc 15506049324,
    Int.ofNat 6290393922, Int.ofNat 523379832, Int.negSucc 1682996980, Int.ofNat 320135436, Int.ofNat 610832681, Int.negSucc 442421133, Int.negSucc 165627336, Int.ofNat 297970415,
    Int.ofNat 6947707, Int.negSucc 163165348, Int.ofNat 20125669, Int.ofNat 103116012, Int.negSucc 28823799, Int.negSucc 77372082, Int.ofNat 66687894, Int.ofNat 35230806,
    Int.negSucc 102377608, Int.ofNat 29623866, Int.ofNat 81640311, Int.negSucc 62597221, Int.negSucc 25708596, Int.ofNat 39925002, Int.negSucc 4101240, Int.negSucc 5309102,
    Int.negSucc 1151097, Int.negSucc 3936365, Int.ofNat 8904220, Int.negSucc 2822655, Int.negSucc 4632945, Int.ofNat 5017811, Int.negSucc 1261850, Int.negSucc 1344796,
    Int.ofNat 1561729, Int.negSucc 720601, Int.ofNat 3193, Int.ofNat 266105, Int.negSucc 230641, Int.ofNat 105352, Int.negSucc 13519, Int.negSucc 20725,
    Int.ofNat 20428, Int.negSucc 10812, Int.ofNat 3627, Int.negSucc 500, Int.negSucc 289, Int.ofNat 275, Int.negSucc 139, Int.ofNat 53,
    Int.negSucc 16, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1651642764227, Int.ofNat 9686432397480, Int.negSucc 18509385199589, Int.ofNat 11564201574946, Int.ofNat 14559495212011, Int.negSucc 42992377385320, Int.ofNat 53609471241948, Int.negSucc 41867113859295,
    Int.ofNat 19841089774860, Int.negSucc 2355716435593, Int.negSucc 4733113080389, Int.ofNat 4530552158662, Int.negSucc 2309579434354, Int.ofNat 811258459094, Int.negSucc 242293856404, Int.ofNat 74595179737,
    Int.negSucc 13639099994, Int.negSucc 5827175048, Int.ofNat 3626201285, Int.ofNat 1313905455, Int.negSucc 1825570652, Int.negSucc 4529703, Int.ofNat 889236193, Int.negSucc 273495432,
    Int.negSucc 379789959, Int.ofNat 245599011, Int.ofNat 133202368, Int.negSucc 148231967, Int.negSucc 48165598, Int.ofNat 97651620, Int.ofNat 11870282, Int.negSucc 102486545,
    Int.ofNat 46239202, Int.ofNat 83519011, Int.negSucc 85954123, Int.negSucc 24398958, Int.ofNat 61491703, Int.negSucc 12025472, Int.negSucc 13182340, Int.ofNat 3806339,
    Int.negSucc 5061232, Int.ofNat 11094300, Int.negSucc 2788662, Int.negSucc 8360905, Int.ofNat 7922005, Int.negSucc 601290, Int.negSucc 3605749, Int.ofNat 2838732,
    Int.negSucc 577875, Int.negSucc 676624, Int.ofNat 757775, Int.negSucc 374170, Int.ofNat 40046, Int.ofNat 99589, Int.negSucc 99938, Int.ofNat 53266,
    Int.negSucc 14605, Int.negSucc 2959, Int.ofNat 6354, Int.negSucc 4537, Int.ofNat 2293, Int.negSucc 928, Int.ofNat 315, Int.negSucc 91,
    Int.ofNat 23, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p5 : List (List Int) := [
  [
    Int.negSucc 2860569779692, Int.ofNat 1199935746575, Int.ofNat 2847913902016, Int.ofNat 8508966651950, Int.negSucc 33310480460410, Int.ofNat 51662061456862, Int.negSucc 47067086037248, Int.ofNat 23210368202287,
    Int.ofNat 2046890909647, Int.negSucc 14821247314927, Int.ofNat 14507814977060, Int.negSucc 8608127631355, Int.ofNat 3537400036270, Int.negSucc 1074064305035, Int.ofNat 283082667982, Int.negSucc 77679846104,
    Int.ofNat 11864338409, Int.ofNat 6529864895, Int.negSucc 3291741776, Int.negSucc 1732200493, Int.ofNat 1804014412, Int.ofNat 284867432, Int.negSucc 944581908, Int.ofNat 92586333,
    Int.ofNat 474762599, Int.negSucc 182830241, Int.negSucc 190455791, Int.ofNat 145377264, Int.ofNat 46001347, Int.negSucc 70697771, Int.negSucc 29003346, Int.ofNat 65930590,
    Int.ofNat 25054410, Int.negSucc 92349258, Int.ofNat 22157196, Int.ofNat 61516344, Int.negSucc 45474274, Int.negSucc 3361550, Int.ofNat 15845188, Int.negSucc 13209847,
    Int.ofNat 13281010, Int.negSucc 3990882, Int.negSucc 10201560, Int.ofNat 12419161, Int.negSucc 3063951, Int.negSucc 4852202, Int.ofNat 5273993, Int.negSucc 1785780,
    Int.negSucc 899826, Int.ofNat 1474250, Int.negSucc 870767, Int.ofNat 169892, Int.ofNat 181044, Int.negSucc 218757, Int.ofNat 127598, Int.negSucc 39611,
    Int.negSucc 4185, Int.ofNat 14304, Int.negSucc 10777, Int.ofNat 5531, Int.negSucc 2220, Int.ofNat 727, Int.negSucc 196, Int.ofNat 42,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3725362284423, Int.negSucc 8435401172174, Int.ofNat 12270050507794, Int.negSucc 18404298125369, Int.ofNat 21344905217848, Int.negSucc 14798339174097, Int.negSucc 476947488263, Int.ofNat 15845904207279,
    Int.negSucc 22726295780718, Int.ofNat 19816056117830, Int.negSucc 12224752718792, Int.ofNat 5510807528821, Int.negSucc 1815843970072, Int.ofNat 443350076287, Int.negSucc 89942481876, Int.ofNat 17012250490,
    Int.negSucc 204959469, Int.negSucc 2047363948, Int.ofNat 234416798, Int.ofNat 842148828, Int.negSucc 358095375, Int.negSucc 347639785, Int.ofNat 241835955, Int.ofNat 168602408,
    Int.negSucc 177648349, Int.negSucc 55135793, Int.ofNat 126457198, Int.negSucc 31702367, Int.negSucc 36518303, Int.ofNat 18128575, Int.ofNat 16418148, Int.ofNat 9829501,
    Int.negSucc 55533858, Int.ofNat 25582609, Int.ofNat 41711089, Int.negSucc 49170082, Int.ofNat 9700433, Int.ofNat 15873167, Int.negSucc 20389073, Int.ofNat 16428596,
    Int.negSucc 3158377, Int.negSucc 11636745, Int.ofNat 13436540, Int.negSucc 3571033, Int.negSucc 4887220, Int.ofNat 5597122, Int.negSucc 2082050, Int.negSucc 763964,
    Int.ofNat 1484965, Int.negSucc 947393, Int.ofNat 229189, Int.ofNat 169873, Int.negSucc 234430, Int.ofNat 140484, Int.negSucc 40204, Int.negSucc 9831,
    Int.ofNat 19031, Int.negSucc 12401, Int.ofNat 5149, Int.negSucc 1317, Int.ofNat 31, Int.ofNat 178, Int.negSucc 118, Int.ofNat 50,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 85940957437, Int.ofNat 4959793220628, Int.negSucc 12552522532753, Int.ofNat 8501573746264, Int.ofNat 10721251832209, Int.negSucc 33163430608619, Int.ofNat 43224713352799, Int.negSucc 36057428686359,
    Int.ofNat 19663850559566, Int.negSucc 5338540365358, Int.negSucc 1558536688224, Int.ofNat 2567965965193, Int.negSucc 1474328830382, Int.ofNat 546641765422, Int.negSucc 169146929651, Int.ofNat 54508435299,
    Int.negSucc 11072426101, Int.negSucc 3968087609, Int.ofNat 2976925465, Int.ofNat 690521354, Int.negSucc 1366264867, Int.ofNat 137715726, Int.ofNat 628245970, Int.negSucc 257683315,
    Int.negSucc 279746562, Int.ofNat 246710983, Int.ofNat 51621244, Int.negSucc 130449829, Int.ofNat 17724101, Int.ofNat 47078060, Int.ofNat 814601, Int.negSucc 63941927,
    Int.ofNat 32506533, Int.ofNat 56023815, Int.negSucc 69346242, Int.ofNat 3687767, Int.ofNat 37424326, Int.negSucc 27517908, Int.ofNat 9377983, Int.ofNat 3224072,
    Int.negSucc 14497000, Int.ofNat 14619098, Int.negSucc 1832498, Int.negSucc 8537740, Int.ofNat 7422493, Int.negSucc 946374, Int.negSucc 2737037, Int.ofNat 2375446,
    Int.negSucc 682561, Int.negSucc 380440, Int.ofNat 565961, Int.negSucc 331424, Int.ofNat 71940, Int.ofNat 59891, Int.negSucc 77363, Int.ofNat 46272,
    Int.negSucc 14985, Int.negSucc 915, Int.ofNat 4818, Int.negSucc 3765, Int.ofNat 1992, Int.negSucc 834, Int.ofNat 292, Int.negSucc 87,
    Int.ofNat 22, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4073968258382, Int.ofNat 4232938185419, Int.negSucc 62379957774, Int.ofNat 7691144907466, Int.negSucc 26080805786062, Int.ofNat 40014754938701, Int.negSucc 36565069773372, Int.ofNat 18283264883997,
    Int.ofNat 1204116230388, Int.negSucc 11164386998888, Int.ofNat 11043468239387, Int.negSucc 6575825602126, Int.ofNat 2707442406273, Int.negSucc 825534920523, Int.ofNat 220798225341, Int.negSucc 61926212903,
    Int.ofNat 9498962685, Int.ofNat 5391783765, Int.negSucc 2705547559, Int.negSucc 1440656937, Int.ofNat 1511199652, Int.ofNat 203677015, Int.negSucc 750285314, Int.ofNat 56119550,
    Int.ofNat 402214875, Int.negSucc 146824226, Int.negSucc 180785417, Int.ofNat 154316199, Int.ofNat 19497170, Int.negSucc 63608897, Int.negSucc 10081381, Int.ofNat 41637226,
    Int.ofNat 24621712, Int.negSucc 76498328, Int.ofNat 26487634, Int.ofNat 48276872, Int.negSucc 52805792, Int.ofNat 11252546, Int.ofNat 16858003, Int.negSucc 22108221,
    Int.ofNat 15241211, Int.negSucc 903677, Int.negSucc 11094069, Int.ofNat 10945598, Int.negSucc 2351604, Int.negSucc 4166695, Int.ofNat 4460213, Int.negSucc 1590302,
    Int.negSucc 671856, Int.ofNat 1217669, Int.negSucc 752022, Int.ofNat 165437, Int.ofNat 141998, Int.negSucc 182765, Int.ofNat 108966, Int.negSucc 34784,
    Int.negSucc 2797, Int.ofNat 11796, Int.negSucc 9034, Int.ofNat 4678, Int.negSucc 1894, Int.ofNat 628, Int.negSucc 172, Int.ofNat 38,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3493782249561, Int.negSucc 7678514730250, Int.ofNat 9897126643320, Int.negSucc 12627393901707, Int.ofNat 12463831937192, Int.negSucc 6423653476233, Int.negSucc 3944221250427, Int.ofNat 12974209379257,
    Int.negSucc 15950202929197, Int.ofNat 12941750751478, Int.negSucc 7586742706252, Int.ofNat 3267690562351, Int.negSucc 1029595743565, Int.ofNat 242516878245, Int.negSucc 48792126977, Int.ofNat 8301946085,
    Int.ofNat 1056067162, Int.negSucc 1380210768, Int.negSucc 200120981, Int.ofNat 708303620, Int.negSucc 160709939, Int.negSucc 303457926, Int.ofNat 134389484, Int.ofNat 151017033,
    Int.negSucc 94516389, Int.negSucc 93436910, Int.ofNat 117465556, Int.negSucc 17078687, Int.negSucc 44520851, Int.ofNat 26819392, Int.negSucc 660542, Int.ofNat 19564568,
    Int.negSucc 43677975, Int.ofNat 12589124, Int.ofNat 42546835, Int.negSucc 49884057, Int.ofNat 11603298, Int.ofNat 20727816, Int.negSucc 26198233, Int.ofNat 14856068,
    Int.ofNat 1452074, Int.negSucc 12249437, Int.ofNat 10978275, Int.negSucc 2251697, Int.negSucc 4193233, Int.ofNat 4562735, Int.negSucc 1762384, Int.negSucc 551229,
    Int.ofNat 1207233, Int.negSucc 806047, Int.ofNat 211236, Int.ofNat 131862, Int.negSucc 191901, Int.ofNat 115911, Int.negSucc 33740, Int.negSucc 7140,
    Int.ofNat 14807, Int.negSucc 9731, Int.ofNat 4101, Int.negSucc 1110, Int.ofNat 84, Int.ofNat 105, Int.negSucc 76, Int.ofNat 33,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 736375489983, Int.ofNat 2000767190542, Int.negSucc 7180728738634, Int.ofNat 4605977724176, Int.ofNat 8064967477615, Int.negSucc 22803243843401, Int.ofNat 29201806767392, Int.negSucc 24119036463569,
    Int.ofNat 12999830628065, Int.negSucc 3404927353099, Int.negSucc 1149097983384, Int.ofNat 1764511812633, Int.negSucc 1001115801558, Int.ofNat 369892398064, Int.negSucc 114559536486, Int.ofNat 36768731179,
    Int.negSucc 7270951645, Int.negSucc 2765422242, Int.ofNat 1975785615, Int.ofNat 511233444, Int.negSucc 927527103, Int.ofNat 90637731, Int.ofNat 396827891, Int.negSucc 130711851,
    Int.negSucc 212989166, Int.ofNat 161809789, Int.ofNat 52496936, Int.negSucc 107997322, Int.ofNat 30288986, Int.ofNat 17423953, Int.ofNat 6539686, Int.negSucc 34396168,
    Int.ofNat 4000354, Int.ofNat 51825025, Int.negSucc 51201071, Int.negSucc 2300363, Int.ofNat 35804056, Int.negSucc 27008397, Int.ofNat 6553744, Int.ofNat 7606443,
    Int.negSucc 14083086, Int.ofNat 10223962, Int.ofNat 359218, Int.negSucc 6900745, Int.ofNat 5192076, Int.negSucc 417380, Int.negSucc 2050304, Int.ofNat 1695276,
    Int.negSucc 469960, Int.negSucc 288306, Int.ofNat 416204, Int.negSucc 239586, Int.ofNat 47168, Int.ofNat 48034, Int.negSucc 58006, Int.ofNat 33419,
    Int.negSucc 10118, Int.negSucc 1233, Int.ofNat 3758, Int.negSucc 2810, Int.ofNat 1456, Int.negSucc 601, Int.ofNat 208, Int.negSucc 61,
    Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3736975075926, Int.ofNat 5130551428196, Int.negSucc 2187557905615, Int.ofNat 5287423941081, Int.negSucc 14280489433446, Int.ofNat 21409679855271, Int.negSucc 19786737391184, Int.ofNat 10428261820671,
    Int.negSucc 231844367366, Int.negSucc 5188183211506, Int.ofNat 5398472955177, Int.negSucc 3273407397403, Int.ofNat 1364704510534, Int.negSucc 423878930628, Int.ofNat 116978126023, Int.negSucc 33187827682,
    Int.ofNat 4684922738, Int.ofNat 3017021097, Int.negSucc 1289837296, Int.negSucc 894853424, Int.ofNat 801930721, Int.ofNat 139096878, Int.negSucc 386031850, Int.ofNat 3831056,
    Int.ofNat 204688811, Int.negSucc 39750508, Int.negSucc 128879969, Int.ofNat 93610427, Int.ofNat 11857743, Int.negSucc 39997568, Int.ofNat 7513389, Int.ofNat 3323081,
    Int.ofNat 27820259, Int.negSucc 41255307, Int.ofNat 1015256, Int.ofNat 41009308, Int.negSucc 34754571, Int.ofNat 2673685, Int.ofNat 16495542, Int.negSucc 17448608,
    Int.ofNat 9168477, Int.ofNat 2050332, Int.negSucc 8914612, Int.ofNat 7067556, Int.negSucc 715394, Int.negSucc 3293573, Int.ofNat 3022587, Int.negSucc 901918,
    Int.negSucc 597860, Int.ofNat 879950, Int.negSucc 502996, Int.ofNat 85858, Int.ofNat 116479, Int.negSucc 132398, Int.ofNat 74970, Int.negSucc 22258,
    Int.negSucc 3211, Int.ofNat 8779, Int.negSucc 6513, Int.ofNat 3354, Int.negSucc 1368, Int.ofNat 463, Int.negSucc 132, Int.ofNat 31,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2815100332607, Int.negSucc 6032373825335, Int.ofNat 7048580427854, Int.negSucc 7729726596265, Int.ofNat 6373500284489, Int.negSucc 2071894553406, Int.negSucc 3734951455671, Int.ofNat 8038219178760,
    Int.negSucc 8853750831645, Int.ofNat 6728229961293, Int.negSucc 3736726292217, Int.ofNat 1522161104649, Int.negSucc 448171931289, Int.ofNat 96876725596, Int.negSucc 17850086532, Int.ofNat 2491812554,
    Int.ofNat 828444562, Int.negSucc 571757512, Int.negSucc 195810429, Int.ofNat 345143341, Int.negSucc 43715051, Int.negSucc 167278499, Int.ofNat 72355658, Int.ofNat 54965697,
    Int.negSucc 15938000, Int.negSucc 64783079, Int.ofNat 55496607, Int.ofNat 6021811, Int.negSucc 38794981, Int.ofNat 29636530, Int.negSucc 13170101, Int.ofNat 12994495,
    Int.negSucc 12540936, Int.negSucc 9743601, Int.ofNat 32933222, Int.negSucc 25861708, Int.negSucc 1107889, Int.ofNat 18312082, Int.negSucc 17364357, Int.ofNat 6889977,
    Int.ofNat 4091561, Int.negSucc 9122696, Int.ofNat 6333396, Int.negSucc 281804, Int.negSucc 3252361, Int.ofNat 2894193, Int.negSucc 897291, Int.negSucc 534757,
    Int.ofNat 844911, Int.negSucc 509643, Int.ofNat 101430, Int.ofNat 111174, Int.negSucc 133560, Int.ofNat 74711, Int.negSucc 19263, Int.negSucc 6332,
    Int.ofNat 10260, Int.negSucc 6503, Int.ofNat 2738, Int.negSucc 778, Int.ofNat 97, Int.ofNat 43, Int.negSucc 38, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 223450405540, Int.ofNat 1362180401123, Int.negSucc 4138443410568, Int.ofNat 2993945296349, Int.ofNat 3525977848088, Int.negSucc 11555136437576, Int.ofNat 15644313351302, Int.negSucc 13722890967540,
    Int.ofNat 8196927897543, Int.negSucc 2956115955241, Int.ofNat 115003283045, Int.ofNat 602928257153, Int.negSucc 421039441367, Int.ofNat 170591571509, Int.negSucc 55725545075, Int.ofNat 17883697749,
    Int.negSucc 3348995165, Int.negSucc 1336378766, Int.ofNat 847897187, Int.ofNat 291329754, Int.negSucc 432575813, Int.ofNat 46447590, Int.ofNat 161719388, Int.negSucc 43875725,
    Int.negSucc 93953920, Int.ofNat 54203305, Int.ofNat 45628655, Int.negSucc 63700712, Int.ofNat 22331526, Int.ofNat 5221366, Int.negSucc 3433081, Int.negSucc 1596237,
    Int.negSucc 12318194, Int.ofNat 29375477, Int.negSucc 18509147, Int.negSucc 10433576, Int.ofNat 23085597, Int.negSucc 14059768, Int.ofNat 758712, Int.ofNat 7409871,
    Int.negSucc 9267793, Int.ofNat 4828023, Int.ofNat 1782152, Int.negSucc 4607590, Int.ofNat 2736840, Int.ofNat 187423, Int.negSucc 1393231, Int.ofNat 989104,
    Int.negSucc 210538, Int.negSucc 220942, Int.ofNat 267149, Int.negSucc 142871, Int.ofNat 21574, Int.ofNat 34430, Int.negSucc 37550, Int.ofNat 20765,
    Int.negSucc 5936, Int.negSucc 1032, Int.ofNat 2471, Int.negSucc 1804, Int.ofNat 928, Int.negSucc 382, Int.ofNat 132, Int.negSucc 39,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2143634990104, Int.ofNat 3047502415554, Int.negSucc 1334325073651, Int.ofNat 2514510056479, Int.negSucc 6805465400305, Int.ofNat 10640324161540, Int.negSucc 10511856741252, Int.ofNat 6477847072182,
    Int.negSucc 1572395920519, Int.negSucc 1423722170522, Int.ofNat 2007603741313, Int.negSucc 1334045574850, Int.ofNat 585796503402, Int.negSucc 189686099001, Int.ofNat 54284397120, Int.negSucc 15659896230,
    Int.ofNat 2239516957, Int.ofNat 1359330421, Int.negSucc 563274366, Int.negSucc 415411870, Int.ofNat 360525878, Int.ofNat 63564319, Int.negSucc 180740257, Int.ofNat 19896640,
    Int.ofNat 70825458, Int.negSucc 2982328, Int.negSucc 62523406, Int.ofNat 38547633, Int.ofNat 13438606, Int.negSucc 29510766, Int.ofNat 15537728, Int.negSucc 5469875,
    Int.ofNat 10356961, Int.negSucc 9479489, Int.negSucc 8611359, Int.ofNat 22122418, Int.negSucc 13950648, Int.negSucc 2835238, Int.ofNat 11125567, Int.negSucc 9515584,
    Int.ofNat 3330845, Int.ofNat 2959546, Int.negSucc 5503115, Int.ofNat 3348794, Int.ofNat 345691, Int.negSucc 2152816, Int.ofNat 1624121, Int.negSucc 329625,
    Int.negSucc 453640, Int.ofNat 529957, Int.negSucc 272283, Int.ofNat 27336, Int.ofNat 80574, Int.negSucc 81505, Int.ofNat 44133, Int.negSucc 12320,
    Int.negSucc 2566, Int.ofNat 5626, Int.negSucc 4122, Int.ofNat 2141, Int.negSucc 892, Int.ofNat 311, Int.negSucc 93, Int.ofNat 24,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1791607955535, Int.negSucc 3605765201066, Int.ofNat 3790231358574, Int.negSucc 4063329848877, Int.ofNat 3724879253424, Int.negSucc 2061177939939, Int.negSucc 608698371879, Int.ofNat 2945533293742,
    Int.negSucc 3790327556250, Int.ofNat 3132859139257, Int.negSucc 1855582656077, Int.ofNat 803503216055, Int.negSucc 253147812653, Int.ofNat 59510895970, Int.negSucc 12497563331, Int.ofNat 2680548727,
    Int.negSucc 31264039, Int.negSucc 354183796, Int.ofNat 34121660, Int.ofNat 146469879, Int.negSucc 52798035, Int.negSucc 76138667, Int.ofNat 64753290, Int.ofNat 2838861,
    Int.negSucc 11148089, Int.negSucc 14256980, Int.ofNat 13600685, Int.ofNat 9994445, Int.negSucc 25014049, Int.ofNat 19719025, Int.negSucc 5768928, Int.negSucc 2121896,
    Int.ofNat 4787446, Int.negSucc 10064775, Int.ofNat 13569714, Int.negSucc 7078527, Int.negSucc 4493242, Int.ofNat 10414906, Int.negSucc 7991418, Int.ofNat 1574409,
    Int.ofNat 3787217, Int.negSucc 5094123, Int.ofNat 2641222, Int.ofNat 593042, Int.negSucc 2024221, Int.ofNat 1487675, Int.negSucc 319101, Int.negSucc 411297,
    Int.ofNat 509989, Int.negSucc 279758, Int.ofNat 38260, Int.ofNat 77931, Int.negSucc 83751, Int.ofNat 45689, Int.negSucc 11840, Int.negSucc 3764,
    Int.ofNat 6384, Int.negSucc 4261, Int.ofNat 1965, Int.negSucc 678, Int.ofNat 168, Int.negSucc 21, Int.negSucc 5, Int.ofNat 4,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 344697901030, Int.ofNat 1396896028095, Int.negSucc 2506899680945, Int.ofNat 2078060697438, Int.ofNat 637671667461, Int.negSucc 4285415178852, Int.ofNat 6610080091494, Int.negSucc 6432041739885,
    Int.ofNat 4407384907784, Int.negSucc 2094375368720, Int.ofNat 581618710926, Int.ofNat 10603002185, Int.negSucc 97135721154, Int.ofNat 52553680886, Int.negSucc 19248026898, Int.ofNat 6264463192,
    Int.negSucc 1152771144, Int.negSucc 423183710, Int.ofNat 245468727, Int.ofNat 106803326, Int.negSucc 137685339, Int.ofNat 19882763, Int.ofNat 47636632, Int.negSucc 19949304,
    Int.negSucc 18509321, Int.ofNat 5656036, Int.ofNat 23097189, Int.negSucc 24192189, Int.ofNat 7012178, Int.ofNat 5636315, Int.negSucc 8372830, Int.ofNat 6817407,
    Int.negSucc 7794244, Int.ofNat 8604496, Int.negSucc 1840408, Int.negSucc 7858392, Int.ofNat 10010984, Int.negSucc 4653055, Int.negSucc 1406375, Int.ofNat 4604925,
    Int.negSucc 4413334, Int.ofNat 1519582, Int.ofNat 1555643, Int.negSucc 2385198, Int.ofNat 1163421, Int.ofNat 253727, Int.negSucc 744862, Int.ofNat 496608,
    Int.negSucc 104997, Int.negSucc 109921, Int.ofNat 137419, Int.negSucc 78658, Int.ofNat 17350, Int.ofNat 13598, Int.negSucc 17872, Int.ofNat 10879,
    Int.negSucc 3756, Int.ofNat 64, Int.ofNat 927, Int.negSucc 773, Int.ofNat 421, Int.negSucc 180, Int.ofNat 64, Int.negSucc 19,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 663691843323, Int.ofNat 735859024736, Int.ofNat 117729492261, Int.ofNat 383374439128, Int.negSucc 2524332650381, Int.ofNat 4790453300632, Int.negSucc 5417527280073, Int.ofNat 4071995475434,
    Int.negSucc 1898511897716, Int.ofNat 236256718375, Int.ofNat 425893218776, Int.negSucc 409505373892, Int.ofNat 209418177413, Int.negSucc 74671728886, Int.ofNat 22655957880, Int.negSucc 6649125950,
    Int.ofNat 992924884, Int.ofNat 529952368, Int.negSucc 228630502, Int.negSucc 151228996, Int.ofNat 131224392, Int.ofNat 28031527, Int.negSucc 76761282, Int.ofNat 18393742,
    Int.ofNat 21079943, Int.negSucc 1898460, Int.negSucc 19113316, Int.ofNat 8606811, Int.ofNat 10830661, Int.negSucc 15777699, Int.ofNat 8275654, Int.negSucc 902168,
    Int.negSucc 339482, Int.ofNat 979590, Int.negSucc 5538180, Int.ofNat 7950751, Int.negSucc 3376521, Int.negSucc 3056922, Int.ofNat 5393223, Int.negSucc 3700988,
    Int.ofNat 550423, Int.ofNat 2014736, Int.negSucc 2599398, Int.ofNat 1251384, Int.ofNat 446342, Int.negSucc 1110567, Int.ofNat 735812, Int.negSucc 99727,
    Int.negSucc 248178, Int.ofNat 261916, Int.negSucc 130345, Int.ofNat 12200, Int.ofNat 39411, Int.negSucc 40230, Int.ofNat 22456, Int.negSucc 6844,
    Int.negSucc 819, Int.ofNat 2650, Int.negSucc 2068, Int.ofNat 1123, Int.negSucc 488, Int.ofNat 178, Int.negSucc 56, Int.ofNat 15,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 772399282271, Int.negSucc 1386401187116, Int.ofNat 1196602554178, Int.negSucc 1396431539222, Int.ofNat 1862991431347, Int.negSucc 1978507631352, Int.ofNat 1355649675993, Int.negSucc 292698588225,
    Int.negSucc 560599036055, Int.ofNat 834416148595, Int.negSucc 650862803450, Int.ofNat 343825523416, Int.negSucc 130273514938, Int.ofNat 37442185559, Int.negSucc 9689255153, Int.ofNat 2567091767,
    Int.negSucc 295418634, Int.negSucc 244250891, Int.ofNat 88265854, Int.ofNat 67029089, Int.negSucc 44542707, Int.negSucc 29476761, Int.ofNat 38572474, Int.negSucc 2333881,
    Int.negSucc 14245028, Int.ofNat 4803945, Int.ofNat 1309971, Int.ofNat 4556429, Int.negSucc 10064636, Int.ofNat 6986442, Int.ofNat 701803, Int.negSucc 5256993,
    Int.ofNat 4977174, Int.negSucc 3721332, Int.ofNat 2911316, Int.negSucc 562802, Int.negSucc 2854336, Int.ofNat 4260182, Int.negSucc 2629831, Int.negSucc 203345,
    Int.ofNat 2104923, Int.negSucc 2185250, Int.ofNat 910799, Int.ofNat 478918, Int.negSucc 1026541, Int.ofNat 713656, Int.negSucc 129044, Int.negSucc 235020,
    Int.ofNat 280354, Int.negSucc 155848, Int.ofNat 24747, Int.ofNat 40857, Int.negSucc 47279, Int.ofNat 28269, Int.negSucc 9427, Int.negSucc 502,
    Int.ofNat 3160, Int.negSucc 2584, Int.ofNat 1422, Int.negSucc 615, Int.ofNat 219, Int.negSucc 66, Int.ofNat 16, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 350962374024, Int.ofNat 840727992157, Int.negSucc 1070423968496, Int.ofNat 992129250048, Int.negSucc 361884378794, Int.negSucc 638488962520, Int.ofNat 1498944056570, Int.negSucc 1787943270652,
    Int.ofNat 1479244448749, Int.negSucc 896666523624, Int.ofNat 393371275552, Int.negSucc 115607582898, Int.ofNat 16694960724, Int.ofNat 2460982998, Int.negSucc 2273037023, Int.ofNat 877620816,
    Int.negSucc 193122967, Int.negSucc 33568836, Int.ofNat 24974310, Int.ofNat 9431510, Int.negSucc 14797896, Int.ofNat 6295799, Int.ofNat 5867323, Int.negSucc 9034246,
    Int.ofNat 4308467, Int.negSucc 3195450, Int.ofNat 5190969, Int.negSucc 4012465, Int.ofNat 120619, Int.ofNat 3453016, Int.negSucc 4970532, Int.ofNat 3966298,
    Int.negSucc 2076498, Int.ofNat 454427, Int.ofNat 1528427, Int.negSucc 3219503, Int.ofNat 2934442, Int.negSucc 941898, Int.negSucc 1061289, Int.ofNat 1989725,
    Int.negSucc 1617524, Int.ofNat 376311, Int.ofNat 742852, Int.negSucc 987321, Int.ofNat 505074, Int.ofNat 56827, Int.negSucc 297120, Int.ofNat 244893,
    Int.negSucc 96293, Int.negSucc 13592, Int.ofNat 52334, Int.negSucc 43504, Int.ofNat 20295, Int.negSucc 2898, Int.negSucc 4083, Int.ofNat 4343,
    Int.negSucc 2489, Int.ofNat 938, Int.negSucc 187, Int.negSucc 40, Int.ofNat 60, Int.negSucc 34, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 91864669531, Int.negSucc 5568063002, Int.ofNat 282190208065, Int.negSucc 118464224179, Int.negSucc 617764656204, Int.ofNat 1472872375184, Int.negSucc 1848196482225, Int.ofNat 1550409916249,
    Int.negSucc 883282739092, Int.ofNat 288079811211, Int.ofNat 16517789567, Int.negSucc 81514563789, Int.ofNat 52250280608, Int.negSucc 20678609024, Int.ofNat 6610706571, Int.negSucc 1978787738,
    Int.ofNat 311355521, Int.ofNat 149438813, Int.negSucc 71692537, Int.negSucc 35911789, Int.ofNat 33412661, Int.ofNat 8907613, Int.negSucc 23460059, Int.ofNat 7449606,
    Int.ofNat 5942671, Int.negSucc 2827957, Int.negSucc 2521418, Int.ofNat 41370, Int.ofNat 4656749, Int.negSucc 5202422, Int.ofNat 2121864, Int.ofNat 981731,
    Int.negSucc 1836964, Int.ofNat 1571309, Int.negSucc 1911638, Int.ofNat 1857283, Int.negSucc 254936, Int.negSucc 1539817, Int.ofNat 1936968, Int.negSucc 1100342,
    Int.negSucc 60076, Int.ofNat 874137, Int.negSucc 969789, Int.ofNat 441745, Int.ofNat 170316, Int.negSucc 416712, Int.ofNat 296601, Int.negSucc 69793,
    Int.negSucc 69723, Int.ofNat 92959, Int.negSucc 56459, Int.ofNat 15279, Int.ofNat 7209, Int.negSucc 11920, Int.ofNat 8166, Int.negSucc 3398,
    Int.ofNat 538, Int.ofNat 462, Int.negSucc 519, Int.ofNat 321, Int.negSucc 150, Int.ofNat 58, Int.negSucc 19, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p7 : List (List Int) := [
  [
    Int.ofNat 175617515882, Int.negSucc 270091539288, Int.ofNat 158406511666, Int.negSucc 235430553157, Int.ofNat 510397205525, Int.negSucc 745111758800, Int.ofNat 712371708637, Int.negSucc 425441631908,
    Int.ofNat 91589325953, Int.ofNat 106120338902, Int.negSucc 140083257372, Int.ofNat 91478503634, Int.negSucc 39917080927, Int.ofNat 12930567968, Int.negSucc 3678463020, Int.ofNat 1018448270,
    Int.negSucc 125454871, Int.negSucc 92837799, Int.ofNat 35444060, Int.ofNat 23047662, Int.negSucc 16227519, Int.negSucc 8491954, Int.ofNat 11538914, Int.ofNat 1015604,
    Int.negSucc 7264076, Int.ofNat 3646659, Int.negSucc 262022, Int.ofNat 1167021, Int.negSucc 2347477, Int.ofNat 945916, Int.ofNat 1573340, Int.negSucc 2678062,
    Int.ofNat 1872741, Int.negSucc 684334, Int.ofNat 87209, Int.ofNat 475183, Int.negSucc 1213447, Int.ofNat 1354516, Int.negSucc 616900, Int.negSucc 337711,
    Int.ofNat 845296, Int.negSucc 757576, Int.ofNat 292952, Int.ofNat 183801, Int.negSucc 386521, Int.ofNat 290279, Int.negSucc 77853, Int.negSucc 71289,
    Int.ofNat 104885, Int.negSucc 67570, Int.ofNat 19457, Int.ofNat 8629, Int.negSucc 15163, Int.ofNat 10710, Int.negSucc 4597, Int.ofNat 780,
    Int.ofNat 620, Int.negSucc 731, Int.ofNat 465, Int.negSucc 223, Int.ofNat 88, Int.negSucc 29, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 49884916875, Int.ofNat 97954473014, Int.negSucc 95065084786, Int.ofNat 92418690045, Int.negSucc 82598013625, Int.ofNat 56301415116, Int.negSucc 16596113145, Int.negSucc 19666367571,
    Int.ofNat 36783382463, Int.negSucc 33518842128, Int.ofNat 20699431560, Int.negSucc 9287913592, Int.ofNat 3182969551, Int.negSucc 929405759, Int.ofNat 246535454, Int.negSucc 27500773,
    Int.negSucc 22520208, Int.ofNat 7828320, Int.ofNat 5968427, Int.negSucc 4075700, Int.negSucc 1358891, Int.ofNat 1246521, Int.ofNat 2365807, Int.negSucc 3770742,
    Int.ofNat 2156096, Int.negSucc 543533, Int.ofNat 204967, Int.ofNat 32851, Int.negSucc 903990, Int.ofNat 1735257, Int.negSucc 1727836, Int.ofNat 904723,
    Int.ofNat 47254, Int.negSucc 618857, Int.ofNat 902493, Int.negSucc 997220, Int.ofNat 697229, Int.negSucc 34158, Int.negSucc 555360, Int.ofNat 724677,
    Int.negSucc 488661, Int.ofNat 78697, Int.ofNat 246621, Int.negSucc 334946, Int.ofNat 214724, Int.negSucc 34714, Int.negSucc 78102, Int.ofNat 95090,
    Int.negSucc 57488, Int.ofNat 14557, Int.ofNat 9538, Int.negSucc 14597, Int.ofNat 10121, Int.negSucc 4329, Int.ofNat 716, Int.ofNat 623,
    Int.negSucc 731, Int.ofNat 470, Int.negSucc 229, Int.ofNat 91, Int.negSucc 31, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1184148115, Int.negSucc 1920845717, Int.ofNat 636648923, Int.ofNat 1443798795, Int.negSucc 4274002804, Int.ofNat 7309901791, Int.negSucc 9322255525, Int.ofNat 9219964965,
    Int.negSucc 7109568741, Int.ofNat 4255302138, Int.negSucc 1966962121, Int.ofNat 711366530, Int.negSucc 214152263, Int.ofNat 55419974, Int.negSucc 6396496, Int.negSucc 3972903,
    Int.ofNat 430562, Int.ofNat 2677686, Int.negSucc 2232692, Int.ofNat 1063200, Int.negSucc 1049390, Int.ofNat 1616253, Int.negSucc 1458424, Int.ofNat 494416,
    Int.ofNat 399196, Int.negSucc 802706, Int.ofNat 1000547, Int.negSucc 1174145, Int.ofNat 1118006, Int.negSucc 673224, Int.negSucc 4636, Int.ofNat 585834,
    Int.negSucc 841136, Int.ofNat 792897, Int.negSucc 547104, Int.ofNat 140896, Int.ofNat 311401, Int.negSucc 575147, Int.ofNat 521352, Int.negSucc 240228,
    Int.negSucc 75224, Int.ofNat 264645, Int.negSucc 268421, Int.ofNat 141519, Int.ofNat 2416, Int.negSucc 80634, Int.ofNat 82991, Int.negSucc 46289,
    Int.ofNat 9252, Int.ofNat 10399, Int.negSucc 13778, Int.ofNat 9281, Int.negSucc 3908, Int.ofNat 595, Int.ofNat 629, Int.negSucc 719,
    Int.ofNat 465, Int.negSucc 229, Int.ofNat 93, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1233786172, Int.negSucc 2481067614, Int.ofNat 2509604238, Int.negSucc 2520577562, Int.ofNat 2460478957, Int.negSucc 2258324596, Int.ofNat 1867831277, Int.negSucc 1332694320,
    Int.ofNat 789578498, Int.negSucc 377625452, Int.ofNat 144607410, Int.negSucc 45857144, Int.ofNat 12564430, Int.negSucc 2528304, Int.ofNat 483840, Int.negSucc 1131099,
    Int.ofNat 1594842, Int.negSucc 1277609, Int.ofNat 774902, Int.negSucc 473419, Int.ofNat 254237, Int.ofNat 113910, Int.negSucc 584349, Int.ofNat 913700,
    Int.negSucc 974638, Int.ofNat 851724, Int.negSucc 622525, Int.ofNat 284937, Int.ofNat 133634, Int.negSucc 510170, Int.ofNat 706311, Int.negSucc 660351,
    Int.ofNat 422555, Int.negSucc 102073, Int.negSucc 209743, Int.ofNat 425445, Int.negSucc 456397, Int.ofNat 294954, Int.negSucc 44167, Int.negSucc 162540,
    Int.ofNat 243406, Int.negSucc 194605, Int.ofNat 76589, Int.ofNat 30369, Int.negSucc 78115, Int.ofNat 69138, Int.negSucc 34797, Int.ofNat 4093,
    Int.ofNat 11011, Int.negSucc 12703, Int.ofNat 8241, Int.negSucc 3372, Int.ofNat 433, Int.ofNat 637, Int.negSucc 696, Int.ofNat 449,
    Int.negSucc 223, Int.ofNat 91, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 284474923, Int.ofNat 559036957, Int.negSucc 528854774, Int.ofNat 477671953, Int.negSucc 405737752, Int.ofNat 316667610, Int.negSucc 220200160, Int.ofNat 131848182,
    Int.negSucc 65923569, Int.ofNat 27176194, Int.negSucc 9529723, Int.ofNat 3155026, Int.negSucc 1130772, Int.ofNat 609259, Int.negSucc 527467, Int.ofNat 408462,
    Int.negSucc 130225, Int.negSucc 162194, Int.ofNat 387045, Int.negSucc 551647, Int.ofNat 674352, Int.negSucc 739179, Int.ofNat 684102, Int.negSucc 506182,
    Int.ofNat 247575, Int.ofNat 28746, Int.negSucc 284805, Int.ofNat 478265, Int.negSucc 557256, Int.ofNat 491788, Int.negSucc 300014, Int.ofNat 45768,
    Int.ofNat 188187, Int.negSucc 337577, Int.ofNat 368297, Int.negSucc 274891, Int.ofNat 97541, Int.ofNat 82191, Int.negSucc 188969, Int.ofNat 194819,
    Int.negSucc 122520, Int.ofNat 24592, Int.ofNat 47614, Int.negSucc 70750, Int.ofNat 54401, Int.negSucc 23840, Int.negSucc 435, Int.ofNat 11214,
    Int.negSucc 11393, Int.ofNat 7064, Int.negSucc 2767, Int.ofNat 248, Int.ofNat 641, Int.negSucc 662, Int.ofNat 424, Int.negSucc 212,
    Int.ofNat 88, Int.negSucc 31, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 38845273, Int.negSucc 75373512, Int.ofNat 68646509, Int.negSucc 58245169, Int.ofNat 45407492, Int.negSucc 31877411, Int.ofNat 19632915, Int.negSucc 10321899,
    Int.ofNat 4537597, Int.negSucc 1658768, Int.ofNat 482814, Int.negSucc 31647, Int.negSucc 159347, Int.ofNat 272316, Int.negSucc 371029, Int.ofNat 473802,
    Int.negSucc 541478, Int.ofNat 560485, Int.negSucc 523588, Int.ofNat 440997, Int.negSucc 312334, Int.ofNat 144207, Int.ofNat 45948, Int.negSucc 224966,
    Int.ofNat 359086, Int.negSucc 426113, Int.ofNat 413559, Int.negSucc 320310, Int.ofNat 162536, Int.ofNat 22204, Int.negSucc 185695, Int.ofNat 284572,
    Int.negSucc 296217, Int.ofNat 225398, Int.negSucc 99121, Int.negSucc 38707, Int.ofNat 138741, Int.negSucc 169656, Int.ofNat 133666, Int.negSucc 60311,
    Int.negSucc 11933, Int.ofNat 54372, Int.negSucc 59614, Int.ofNat 39839, Int.negSucc 14147, Int.negSucc 3977, Int.ofNat 10926, Int.negSucc 9895,
    Int.ofNat 5823, Int.negSucc 2140, Int.ofNat 62, Int.ofNat 637, Int.negSucc 618, Int.ofNat 392, Int.negSucc 196, Int.ofNat 82,
    Int.negSucc 29, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3835932, Int.ofNat 7354910, Int.negSucc 6461300, Int.ofNat 5147542, Int.negSucc 3648509, Int.ofNat 2216466, Int.negSucc 1068416, Int.ofNat 297684,
    Int.ofNat 120979, Int.negSucc 315691, Int.ofNat 388730, Int.negSucc 417740, Int.ofNat 412375, Int.negSucc 395440, Int.ofNat 352798, Int.negSucc 293457,
    Int.ofNat 205549, Int.negSucc 102886, Int.negSucc 11684, Int.ofNat 125058, Int.negSucc 225734, Int.ofNat 301690, Int.negSucc 336578, Int.ofNat 324588,
    Int.negSucc 262709, Int.ofNat 161592, Int.negSucc 36540, Int.negSucc 89003, Int.ofNat 188864, Int.negSucc 240730, Int.ofNat 233459, Int.negSucc 171709,
    Int.ofNat 75387, Int.ofNat 26750, Int.negSucc 105539, Int.ofNat 139669, Int.negSucc 124344, Int.ofNat 73824, Int.negSucc 13441, Int.negSucc 32913,
    Int.ofNat 52373, Int.negSucc 46346, Int.ofNat 26507, Int.negSucc 6251, Int.negSucc 6345, Int.ofNat 10148, Int.negSucc 8283, Int.ofNat 4591,
    Int.negSucc 1538, Int.negSucc 107, Int.ofNat 621, Int.negSucc 565, Int.ofNat 353, Int.negSucc 177, Int.ofNat 74, Int.negSucc 27,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 171273, Int.negSucc 309605, Int.ofNat 226611, Int.negSucc 106057, Int.negSucc 16217, Int.ofNat 122298, Int.negSucc 187541, Int.ofNat 217024,
    Int.negSucc 210780, Int.ofNat 187127, Int.negSucc 146792, Int.ofNat 99898, Int.negSucc 43329, Int.negSucc 16304, Int.ofNat 79718, Int.negSucc 140962,
    Int.ofNat 195633, Int.negSucc 237923, Int.ofNat 261057, Int.negSucc 262097, Int.ofNat 236152, Int.negSucc 185487, Int.ofNat 112263, Int.negSucc 26605,
    Int.negSucc 60468, Int.ofNat 134683, Int.negSucc 183362, Int.ofNat 197230, Int.negSucc 173348, Int.ofNat 117491, Int.negSucc 43060, Int.negSucc 31578,
    Int.ofNat 88298, Int.negSucc 114525, Int.ofNat 106788, Int.negSucc 72019, Int.ofNat 25341, Int.ofNat 16180, Int.negSucc 40485, Int.ofNat 44318,
    Int.negSucc 32754, Int.ofNat 15258, Int.negSucc 425, Int.negSucc 7530, Int.ofNat 8961, Int.negSucc 6647, Int.ofNat 3436, Int.negSucc 998,
    Int.negSucc 245, Int.ofNat 592, Int.negSucc 505, Int.ofNat 311, Int.negSucc 155, Int.ofNat 65, Int.negSucc 24, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p8 : List (List Int) := [
  [
    Int.negSucc 22501, Int.ofNat 42098, Int.negSucc 42633, Int.ofNat 40127, Int.negSucc 45106, Int.ofNat 51450, Int.negSucc 67148, Int.ofNat 84516,
    Int.negSucc 108125, Int.ofNat 130762, Int.negSucc 155027, Int.ofNat 175659, Int.negSucc 192833, Int.ofNat 203237, Int.negSucc 204705, Int.ofNat 196168,
    Int.negSucc 174539, Int.ofNat 141746, Int.negSucc 96341, Int.ofNat 43581, Int.ofNat 14383, Int.negSucc 69734, Int.ofNat 116989, Int.negSucc 148595,
    Int.ofNat 159792, Int.negSucc 148065, Int.ofNat 114758, Int.negSucc 65535, Int.ofNat 9455, Int.ofNat 42354, Int.negSucc 79577, Int.ofNat 95249,
    Int.negSucc 87914, Int.ofNat 62051, Int.negSucc 26778, Int.negSucc 6936, Int.ofNat 30005, Int.negSucc 38259, Int.ofNat 33207, Int.negSucc 20424,
    Int.ofNat 6604, Int.ofNat 3329, Int.negSucc 7675, Int.ofNat 7502, Int.negSucc 5081, Int.ofNat 2412, Int.negSucc 546, Int.negSucc 343,
    Int.ofNat 550, Int.negSucc 441, Int.ofNat 266, Int.negSucc 132, Int.ofNat 56, Int.negSucc 20, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 80259, Int.negSucc 159384, Int.ofNat 160733, Int.negSucc 159790, Int.ofNat 161186, Int.negSucc 159878, Int.ofNat 160089, Int.negSucc 156481,
    Int.ofNat 152846, Int.negSucc 144008, Int.ofNat 133388, Int.negSucc 116567, Int.ofNat 96569, Int.negSucc 70496, Int.ofNat 41091, Int.negSucc 7759,
    Int.negSucc 26810, Int.ofNat 60600, Int.negSucc 90964, Int.ofNat 114091, Int.negSucc 127995, Int.ofNat 129219, Int.negSucc 117802, Int.ofNat 93373,
    Int.negSucc 59323, Int.ofNat 19588, Int.ofNat 19667, Int.negSucc 52397, Int.ofNat 73214, Int.negSucc 79012, Int.ofNat 69777, Int.negSucc 48791,
    Int.ofNat 21901, Int.ofNat 4040, Int.negSucc 23069, Int.ofNat 31813, Int.negSucc 30345, Int.ofNat 21720, Int.negSucc 10447, Int.ofNat 660,
    Int.ofNat 5252, Int.negSucc 7031, Int.ofNat 5933, Int.negSucc 3670, Int.ofNat 1558, Int.negSucc 197, Int.negSucc 398, Int.ofNat 495,
    Int.negSucc 375, Int.ofNat 222, Int.negSucc 110, Int.ofNat 47, Int.negSucc 17, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 31534, Int.ofNat 62397, Int.negSucc 59768, Int.ofNat 55700, Int.negSucc 49665, Int.ofNat 41930, Int.negSucc 32269, Int.ofNat 20624,
    Int.negSucc 7333, Int.negSucc 7943, Int.ofNat 24078, Int.negSucc 41554, Int.ofNat 58366, Int.negSucc 74935, Int.ofNat 88582, Int.negSucc 99514,
    Int.ofNat 104994, Int.negSucc 105125, Int.ofNat 98106, Int.negSucc 84428, Int.ofNat 64240, Int.negSucc 39070, Int.ofNat 11350, Int.ofNat 16221,
    Int.negSucc 39977, Int.ofNat 57159, Int.negSucc 65193, Int.ofNat 63353, Int.negSucc 52320, Int.ofNat 34653, Int.negSucc 14096, Int.negSucc 5134,
    Int.ofNat 19400, Int.negSucc 26527, Int.ofNat 26317, Int.negSucc 20447, Int.ofNat 11780, Int.negSucc 3304, Int.negSucc 2814, Int.ofNat 5742,
    Int.negSucc 5895, Int.ofNat 4409, Int.negSucc 2473, Int.ofNat 889, Int.ofNat 48, Int.negSucc 414, Int.ofNat 431, Int.negSucc 311,
    Int.ofNat 181, Int.negSucc 89, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 28429, Int.ofNat 56316, Int.negSucc 58742, Int.ofNat 60013, Int.negSucc 64053, Int.ofNat 66717, Int.negSucc 71691, Int.ofNat 74901,
    Int.negSucc 79618, Int.ofNat 82021, Int.negSucc 84740, Int.ofNat 84516, Int.negSucc 83153, Int.ofNat 78362, Int.negSucc 71098, Int.ofNat 60454,
    Int.negSucc 46781, Int.ofNat 30769, Int.negSucc 12629, Int.negSucc 5567, Int.ofNat 23343, Int.negSucc 38055, Int.ofNat 49026, Int.negSucc 54294,
    Int.ofNat 53689, Int.negSucc 47049, Int.ofNat 35530, Int.negSucc 20926, Int.ofNat 5590, Int.ofNat 7984, Int.negSucc 17756, Int.ofNat 22524,
    Int.negSucc 22221, Int.ofNat 17874, Int.negSucc 11267, Int.ofNat 4402, Int.ofNat 1083, Int.negSucc 4314, Int.ofNat 5265, Int.negSucc 4553,
    Int.ofNat 3052, Int.negSucc 1522, Int.ofNat 402, Int.ofNat 201, Int.negSucc 397, Int.ofNat 364, Int.negSucc 251, Int.ofNat 143,
    Int.negSucc 70, Int.ofNat 30, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33721, Int.negSucc 66412, Int.ofNat 66774, Int.negSucc 64996, Int.ofNat 64486, Int.negSucc 61623, Int.ofNat 59786, Int.negSucc 55329,
    Int.ofNat 51560, Int.negSucc 44997, Int.ofNat 38769, Int.negSucc 29867, Int.ofNat 21073, Int.negSucc 10250, Int.negSucc 365, Int.ofNat 11710,
    Int.negSucc 22262, Int.ofNat 31712, Int.negSucc 39355, Int.ofNat 44046, Int.negSucc 45925, Int.ofNat 43839, Int.negSucc 38720, Int.ofNat 30248,
    Int.negSucc 19961, Int.ofNat 8623, Int.ofNat 2072, Int.negSucc 10932, Int.ofNat 16844, Int.negSucc 19293, Int.ofNat 18373, Int.negSucc 14785,
    Int.ofNat 9663, Int.negSucc 4287, Int.negSucc 229, Int.ofNat 3195, Int.negSucc 4442, Int.ofNat 4268, Int.negSucc 3235, Int.ofNat 1939,
    Int.negSucc 818, Int.ofNat 78, Int.ofNat 276, Int.negSucc 357, Int.ofNat 296, Int.negSucc 196, Int.ofNat 110, Int.negSucc 53,
    Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6865, Int.ofNat 13316, Int.negSucc 12422, Int.ofNat 10696, Int.negSucc 8499, Int.ofNat 5474, Int.negSucc 2025, Int.negSucc 2186,
    Int.ofNat 6687, Int.negSucc 11760, Int.ofNat 16835, Int.negSucc 22098, Int.ofNat 26893, Int.negSucc 31283, Int.ofNat 34593, Int.negSucc 36793,
    Int.ofNat 37332, Int.negSucc 36187, Int.ofNat 33126, Int.negSucc 28284, Int.ofNat 21909, Int.negSucc 14406, Int.ofNat 6487, Int.ofNat 1228,
    Int.negSucc 7864, Int.ofNat 12873, Int.negSucc 15705, Int.ofNat 16276, Int.negSucc 14723, Int.ofNat 11574, Int.negSucc 7539, Int.ofNat 3418,
    Int.ofNat 87, Int.negSucc 2512, Int.ofNat 3697, Int.negSucc 3782, Int.ofNat 3110, Int.negSucc 2096, Int.ofNat 1098, Int.negSucc 339,
    Int.negSucc 110, Int.ofNat 293, Int.negSucc 303, Int.ofNat 233, Int.negSucc 149, Int.ofNat 82, Int.negSucc 39, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12142, Int.ofNat 23916, Int.negSucc 24800, Int.ofNat 24915, Int.negSucc 26221, Int.ofNat 26664, Int.negSucc 28157, Int.ofNat 28646,
    Int.negSucc 29936, Int.ofNat 30065, Int.negSucc 30630, Int.ofNat 29912, Int.negSucc 29183, Int.ofNat 27168, Int.negSucc 24718, Int.ofNat 21193,
    Int.negSucc 17003, Int.ofNat 12220, Int.negSucc 6912, Int.ofNat 1734, Int.ofNat 3421, Int.negSucc 7660, Int.ofNat 11128, Int.negSucc 13132,
    Int.ofNat 13852, Int.negSucc 13101, Int.ofNat 11192, Int.negSucc 8429, Int.ofNat 5271, Int.negSucc 2198, Int.negSucc 382, Int.ofNat 2190,
    Int.negSucc 3125, Int.ofNat 3260, Int.negSucc 2807, Int.ofNat 2037, Int.negSucc 1211, Int.ofNat 516, Int.negSucc 45, Int.negSucc 200,
    Int.ofNat 273, Int.negSucc 245, Int.ofNat 177, Int.negSucc 110, Int.ofNat 59, Int.negSucc 28, Int.ofNat 12, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12330, Int.negSucc 24096, Int.ofNat 24426, Int.negSucc 23609, Int.ofNat 23641, Int.negSucc 22483, Int.ofNat 22080, Int.negSucc 20453,
    Int.ofNat 19439, Int.negSucc 17226, Int.ofNat 15456, Int.negSucc 12628, Int.ofNat 10077, Int.negSucc 6778, Int.ofNat 3652, Int.negSucc 257,
    Int.negSucc 2951, Int.ofNat 5850, Int.negSucc 8424, Int.ofNat 10173, Int.negSucc 11398, Int.ofNat 11544, Int.negSucc 11073, Int.ofNat 9661,
    Int.negSucc 7792, Int.ofNat 5477, Int.negSucc 3123, Int.ofNat 927, Int.ofNat 851, Int.negSucc 2078, Int.ofNat 2701, Int.negSucc 2774,
    Int.ofNat 2428, Int.negSucc 1838, Int.ofNat 1179, Int.negSucc 590, Int.ofNat 153, Int.ofNat 109, Int.negSucc 222, Int.ofNat 232,
    Int.negSucc 188, Int.ofNat 130, Int.negSucc 78, Int.ofNat 42, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p9 : List (List Int) := [
  [
    Int.negSucc 4136, Int.ofNat 8009, Int.negSucc 7887, Int.ofNat 7243, Int.negSucc 6729, Int.ofNat 5709, Int.negSucc 4800, Int.ofNat 3431,
    Int.negSucc 2160, Int.ofNat 525, Int.ofNat 1003, Int.negSucc 2735, Int.ofNat 4317, Int.negSucc 5883, Int.ofNat 7215, Int.negSucc 8289,
    Int.ofNat 9028, Int.negSucc 9313, Int.ofNat 9201, Int.negSucc 8567, Int.ofNat 7576, Int.negSucc 6176, Int.ofNat 4597, Int.negSucc 2882,
    Int.ofNat 1260, Int.ofNat 183, Int.negSucc 1293, Int.ofNat 2028, Int.negSucc 2357, Int.ofNat 2331, Int.negSucc 2030, Int.ofNat 1565,
    Int.negSucc 1048, Int.ofNat 573, Int.negSucc 201, Int.negSucc 43, Int.ofNat 169, Int.negSucc 204, Int.ofNat 183, Int.negSucc 139,
    Int.ofNat 92, Int.negSucc 54, Int.ofNat 28, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1925, Int.ofNat 3767, Int.negSucc 4041, Int.ofNat 4139, Int.negSucc 4583, Int.ofNat 4826, Int.negSucc 5389, Int.ofNat 5709,
    Int.negSucc 6299, Int.ofNat 6600, Int.negSucc 7085, Int.ofNat 7242, Int.negSucc 7468, Int.ofNat 7355, Int.negSucc 7183, Int.ofNat 6710,
    Int.negSucc 6076, Int.ofNat 5240, Int.negSucc 4218, Int.ofNat 3141, Int.negSucc 1953, Int.ofNat 874, Int.ofNat 165, Int.negSucc 969,
    Int.ofNat 1587, Int.negSucc 1928, Int.ofNat 2032, Int.negSucc 1916, Int.ofNat 1637, Int.negSucc 1264, Int.ofNat 863, Int.negSucc 494,
    Int.ofNat 196, Int.ofNat 10, Int.negSucc 128, Int.ofNat 173, Int.negSucc 168, Int.ofNat 137, Int.negSucc 97, Int.ofNat 62,
    Int.negSucc 36, Int.ofNat 18, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3283, Int.negSucc 6351, Int.ofNat 6567, Int.negSucc 6346, Int.ofNat 6542, Int.negSucc 6294, Int.ofNat 6427, Int.negSucc 6116,
    Int.ofNat 6126, Int.negSucc 5712, Int.ofNat 5538, Int.negSucc 4994, Int.ofNat 4593, Int.negSucc 3921, Int.ofNat 3299, Int.negSucc 2545,
    Int.ofNat 1776, Int.negSucc 1034, Int.ofNat 260, Int.ofNat 349, Int.negSucc 954, Int.ofNat 1322, Int.negSucc 1627, Int.ofNat 1702,
    Int.negSucc 1682, Int.ofNat 1507, Int.negSucc 1262, Int.ofNat 962, Int.negSucc 658, Int.ofNat 381, Int.negSucc 156, Int.negSucc 4,
    Int.ofNat 102, Int.negSucc 144, Int.ofNat 147, Int.negSucc 127, Int.ofNat 96, Int.negSucc 66, Int.ofNat 41, Int.negSucc 23,
    Int.ofNat 12, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2078, Int.ofNat 3992, Int.negSucc 4088, Int.ofNat 3857, Int.negSucc 3874, Int.ofNat 3573, Int.negSucc 3495, Int.ofNat 3120,
    Int.negSucc 2930, Int.ofNat 2485, Int.negSucc 2179, Int.ofNat 1686, Int.negSucc 1284, Int.ofNat 786, Int.negSucc 338, Int.negSucc 101,
    Int.ofNat 515, Int.negSucc 830, Int.ofNat 1124, Int.negSucc 1266, Int.ofNat 1380, Int.negSucc 1341, Int.ofNat 1271, Int.negSucc 1095,
    Int.ofNat 904, Int.negSucc 674, Int.ofNat 457, Int.negSucc 258, Int.ofNat 99, Int.ofNat 17, Int.negSucc 88, Int.ofNat 122,
    Int.negSucc 127, Int.ofNat 113, Int.negSucc 89, Int.ofNat 64, Int.negSucc 42, Int.ofNat 26, Int.negSucc 14, Int.ofNat 7,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 632, Int.negSucc 1207, Int.ofNat 1211, Int.negSucc 1101, Int.ofNat 1049, Int.negSucc 891, Int.ofNat 783, Int.negSucc 587,
    Int.ofNat 428, Int.negSucc 209, Int.ofNat 16, Int.ofNat 199, Int.negSucc 399, Int.ofNat 581, Int.negSucc 749, Int.ofNat 865,
    Int.negSucc 963, Int.ofNat 990, Int.negSucc 993, Int.ofNat 929, Int.negSucc 843, Int.ofNat 713, Int.negSucc 571, Int.ofNat 418,
    Int.negSucc 274, Int.ofNat 144, Int.negSucc 40, Int.negSucc 36, Int.ofNat 83, Int.negSucc 105, Int.ofNat 108, Int.negSucc 97,
    Int.ofNat 79, Int.negSucc 59, Int.ofNat 41, Int.negSucc 26, Int.ofNat 15, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 145, Int.negSucc 277, Int.ofNat 313, Int.negSucc 321, Int.ofNat 377, Int.negSucc 402, Int.ofNat 473, Int.negSucc 507,
    Int.ofNat 584, Int.negSucc 616, Int.ofNat 683, Int.negSucc 702, Int.ofNat 744, Int.negSucc 738, Int.ofNat 740, Int.negSucc 702,
    Int.ofNat 657, Int.negSucc 589, Int.ofNat 504, Int.negSucc 416, Int.ofNat 312, Int.negSucc 222, Int.ofNat 127, Int.negSucc 54,
    Int.negSucc 10, Int.ofNat 52, Int.negSucc 80, Int.ofNat 92, Int.negSucc 91, Int.ofNat 81, Int.negSucc 67, Int.ofNat 52,
    Int.negSucc 37, Int.ofNat 25, Int.negSucc 15, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 336, Int.ofNat 635, Int.negSucc 674, Int.ofNat 639, Int.negSucc 678, Int.ofNat 644, Int.negSucc 678, Int.ofNat 640,
    Int.negSucc 662, Int.ofNat 618, Int.negSucc 620, Int.ofNat 567, Int.negSucc 544, Int.ofNat 483, Int.negSucc 434, Int.ofNat 368,
    Int.negSucc 300, Int.ofNat 236, Int.negSucc 161, Int.ofNat 107, Int.negSucc 42, Int.ofNat 4, Int.ofNat 38, Int.negSucc 57,
    Int.ofNat 75, Int.negSucc 77, Int.ofNat 75, Int.negSucc 66, Int.ofNat 55, Int.negSucc 43, Int.ofNat 32, Int.negSucc 22,
    Int.ofNat 14, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 264, Int.negSucc 497, Int.ofNat 525, Int.negSucc 488, Int.ofNat 510, Int.negSucc 469, Int.ofNat 482, Int.negSucc 436,
    Int.ofNat 436, Int.negSucc 386, Int.ofNat 370, Int.negSucc 318, Int.ofNat 285, Int.negSucc 234, Int.ofNat 190, Int.negSucc 144,
    Int.ofNat 95, Int.negSucc 59, Int.ofNat 15, Int.ofNat 7, Int.negSucc 37, Int.ofNat 46, Int.negSucc 60, Int.ofNat 59,
    Int.negSucc 58, Int.ofNat 51, Int.negSucc 43, Int.ofNat 34, Int.negSucc 26, Int.ofNat 18, Int.negSucc 12, Int.ofNat 8,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bxc3_M : List (List Int) := st_LHA_bxc3_p0 ++ st_LHA_bxc3_p1 ++ st_LHA_bxc3_p2 ++ st_LHA_bxc3_p3 ++ st_LHA_bxc3_p4 ++ st_LHA_bxc3_p5 ++ st_LHA_bxc3_p6 ++ st_LHA_bxc3_p7 ++ st_LHA_bxc3_p8 ++ st_LHA_bxc3_p9
def st_LHA_bxc3 : List (List Int) × Nat := (st_LHA_bxc3_M, 7278060530299398)
private def bx_LHA_3_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 1926968224164247200, Int.negSucc 1704058381381815160, Int.ofNat 12275802838967576867, Int.negSucc 16267036575929505257, Int.ofNat 8893804159913855222, Int.ofNat 3681022127619390567, Int.negSucc 11675782518210910958, Int.ofNat 11019952304958287572,
    Int.negSucc 5141569604793105160, Int.negSucc 286405336778709358, Int.ofNat 2481431183306354662, Int.negSucc 2148300867744694193, Int.ofNat 1103642636566867272, Int.negSucc 389767299964821957, Int.ofNat 106545883282835730, Int.negSucc 29365172951909250,
    Int.ofNat 7987722209414736, Int.negSucc 60693648222937, Int.negSucc 1266087750917850, Int.ofNat 190995487271160, Int.ofNat 410852326219806, Int.negSucc 190752190086870, Int.negSucc 122651141153534, Int.ofNat 120460777267699,
    Int.ofNat 26329605818679, Int.negSucc 65027958691903, Int.ofNat 3772555557938, Int.ofNat 31645670650641, Int.negSucc 11086468201784, Int.negSucc 13233856738973, Int.ofNat 10221435932744, Int.ofNat 4354492984130,
    Int.negSucc 7749915664764, Int.negSucc 973871088124, Int.ofNat 6058569286969, Int.negSucc 598760645612, Int.negSucc 4019312089331, Int.ofNat 1623541579197, Int.ofNat 1400009057863, Int.negSucc 1492208906898,
    Int.ofNat 192447417715, Int.ofNat 464509593120, Int.negSucc 177797795444, Int.ofNat 256644859634, Int.negSucc 355374820322, Int.negSucc 212186043143, Int.ofNat 424638221924, Int.negSucc 54809814265,
    Int.negSucc 113901590573, Int.ofNat 74532352014, Int.negSucc 68146122354, Int.ofNat 22380086286, Int.ofNat 31062924975, Int.negSucc 24297140118, Int.ofNat 8097905165, Int.negSucc 4539470431,
    Int.negSucc 852300389, Int.ofNat 2420859021, Int.negSucc 964413978, Int.ofNat 712184583, Int.negSucc 285342786, Int.ofNat 57367238, Int.negSucc 37124504, Int.ofNat 440189,
    Int.negSucc 1654065, Int.negSucc 49257, Int.ofNat 90462, Int.ofNat 12735, Int.ofNat 14361, Int.ofNat 1482, Int.ofNat 749, Int.ofNat 66,
    Int.ofNat 21, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1704058381381815160, Int.ofNat 12504010543296413458, Int.negSucc 28917881870974468724, Int.ofNat 32344790290036447894, Int.negSucc 15400224521096707987, Int.negSucc 9445760030797072898, Int.ofNat 24013988731131096873, Int.negSucc 21599835264227774023,
    Int.ofNat 9578007859335879847, Int.ofNat 1004326409322176880, Int.negSucc 5062299028643796820, Int.ofNat 4236160759705214710, Int.negSucc 2133881185917121576, Int.ofNat 740614182690150290, Int.negSucc 199891158273128156, Int.ofNat 55334919450925568,
    Int.negSucc 15032880054816896, Int.negSucc 157952558242147, Int.ofNat 2541194345055424, Int.negSucc 337376336254375, Int.negSucc 831850515695953, Int.ofNat 369384770102883, Int.ofNat 252769258898698, Int.negSucc 237892226157728,
    Int.negSucc 55906896950924, Int.ofNat 129219443663720, Int.negSucc 5660340753262, Int.negSucc 63588081264829, Int.ofNat 20596748022228, Int.ofNat 26957759749118, Int.negSucc 20423777609390, Int.negSucc 9318396330267,
    Int.ofNat 16100358379798, Int.ofNat 2320061250230, Int.negSucc 11951625553773, Int.ofNat 1708554304157, Int.ofNat 7765796030861, Int.negSucc 3859447237332, Int.negSucc 2950475594277, Int.ofNat 2672200014263,
    Int.negSucc 494677181963, Int.negSucc 47674167441, Int.ofNat 1090898178613, Int.negSucc 1073808375284, Int.negSucc 166170507145, Int.ofNat 438051396281, Int.negSucc 315132230135, Int.ofNat 328126682908,
    Int.ofNat 62437444649, Int.negSucc 322181440657, Int.ofNat 129885431901, Int.ofNat 22583187801, Int.negSucc 28953830277, Int.ofNat 41280353697, Int.negSucc 31265122160, Int.ofNat 2774952072,
    Int.ofNat 2759050287, Int.negSucc 2455554602, Int.ofNat 3181189318, Int.negSucc 1159848646, Int.ofNat 465015233, Int.negSucc 226484015, Int.ofNat 18025280, Int.negSucc 18603808,
    Int.negSucc 455235, Int.negSucc 113135, Int.ofNat 27597, Int.ofNat 90017, Int.ofNat 10178, Int.ofNat 7069, Int.ofNat 677, Int.ofNat 265,
    Int.ofNat 21, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12275802838967576867, Int.negSucc 28917881870974468724, Int.ofNat 34471995551305170952, Int.negSucc 28028187368566423602, Int.ofNat 7339970739619330247, Int.ofNat 15244886905684342107, Int.negSucc 25377244241993605437, Int.ofNat 19977621628231544140,
    Int.negSucc 7457619000392466457, Int.negSucc 2199511438888493901, Int.ofNat 5286045801651013108, Int.negSucc 4030381931605145182, Int.ofNat 1915989725049145843, Int.negSucc 630766136264721344, Int.ofNat 164143247762869694, Int.negSucc 46406460689264417,
    Int.ofNat 12507139918256490, Int.ofNat 912381785899555, Int.negSucc 2542143489503047, Int.ofNat 204462297660670, Int.ofNat 857042707757475, Int.negSucc 329855819478756, Int.negSucc 272905782137096, Int.ofNat 227500852107155,
    Int.ofNat 67955531213253, Int.negSucc 128046055135900, Int.ofNat 129437080164, Int.ofNat 64263826070746, Int.negSucc 18939156367355, Int.negSucc 27882214361796, Int.ofNat 19233666662842, Int.ofNat 9887183903395,
    Int.negSucc 15136129530137, Int.negSucc 2797802295448, Int.ofNat 12099153075524, Int.negSucc 634166388806, Int.negSucc 8193290888148, Int.ofNat 2957454195554, Int.ofNat 2971903569716, Int.negSucc 2921448623738,
    Int.ofNat 316897980888, Int.ofNat 967691756011, Int.negSucc 380027357742, Int.ofNat 484055563786, Int.negSucc 676389191291, Int.negSucc 427682346798, Int.ofNat 846886776167, Int.negSucc 101586231194,
    Int.negSucc 241351267054, Int.ofNat 150441193563, Int.negSucc 129396952139, Int.ofNat 41645677235, Int.ofNat 62485410833, Int.negSucc 48637889517, Int.ofNat 15482747337, Int.negSucc 8460319545,
    Int.negSucc 1798002683, Int.ofNat 4849123991, Int.negSucc 1906488200, Int.ofNat 1378332318, Int.negSucc 555129496, Int.ofNat 107406772, Int.negSucc 70896102, Int.ofNat 587037,
    Int.negSucc 3019213, Int.negSucc 91087, Int.ofNat 184002, Int.ofNat 25211, Int.ofNat 27502, Int.ofNat 2827, Int.ofNat 1402, Int.ofNat 124,
    Int.ofNat 38, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16267036575929505257, Int.ofNat 32344790290036447894, Int.negSucc 28028187368566423602, Int.ofNat 14256773748912554090, Int.ofNat 6236312616028674868, Int.negSucc 22532646023442247171, Int.ofNat 25591566971980164217, Int.negSucc 16479942338056020029,
    Int.ofNat 4033724592555870336, Int.ofNat 3836251920887394561, Int.negSucc 5428473127187127077, Int.ofNat 3623423291232147934, Int.negSucc 1567278553360384270, Int.ofNat 471099340030723191, Int.negSucc 116411204619491453, Int.ofNat 35116771738310475,
    Int.negSucc 9118024745421399, Int.negSucc 1928456488566798, Int.ofNat 2462536624139993, Int.ofNat 20432737141469, Int.negSucc 885282327409896, Int.ofNat 261770628208162, Int.ofNat 303438047224690, Int.negSucc 208252111953350,
    Int.negSucc 85535805887845, Int.ofNat 123793356133073, Int.ofNat 9132727031863, Int.negSucc 65000569668349, Int.ofNat 14014887991332, Int.ofNat 29590368233960, Int.negSucc 17905817725044, Int.negSucc 11535802536265,
    Int.ofNat 15307546742370, Int.ofNat 3970684438452, Int.negSucc 11824352853382, Int.ofNat 548986077661, Int.ofNat 7965330507770, Int.negSucc 3255923212583, Int.negSucc 3259891532135, Int.ofNat 2536045881502,
    Int.negSucc 300220162975, Int.negSucc 81670525423, Int.ofNat 1067867883745, Int.negSucc 1087592646612, Int.negSucc 207613139445, Int.ofNat 505752550390, Int.negSucc 300954138153, Int.ofNat 281818681069,
    Int.ofNat 72938587347, Int.negSucc 317611876783, Int.ofNat 125533611248, Int.ofNat 30107986349, Int.negSucc 32426275152, Int.ofNat 39506668282, Int.negSucc 29777064013, Int.ofNat 2146561163,
    Int.ofNat 3234387556, Int.negSucc 2459361111, Int.ofNat 3061506846, Int.negSucc 1114039877, Int.ofNat 422651049, Int.negSucc 210607510, Int.ofNat 14579482, Int.negSucc 16448986,
    Int.negSucc 476426, Int.negSucc 14575, Int.ofNat 31121, Int.ofNat 85346, Int.ofNat 9520, Int.ofNat 6312, Int.ofNat 600, Int.ofNat 226,
    Int.ofNat 18, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8893804159913855222, Int.negSucc 15400224521096707987, Int.ofNat 7339970739619330247, Int.ofNat 6236312616028674868, Int.negSucc 20252094089646770699, Int.ofNat 26858039519255235717, Int.negSucc 22350892399300491865, Int.ofNat 10738546322763989619,
    Int.ofNat 160953846711314014, Int.negSucc 5353577345469493039, Int.ofNat 5222197212754439120, Int.negSucc 2977328866016033507, Int.ofNat 1127908737248789657, Int.negSucc 295950594247592232, Int.ofNat 70718411700209826, Int.negSucc 24947824714450406,
    Int.ofNat 5561159625717001, Int.ofNat 2956010262880977, Int.negSucc 2217328618551669, Int.negSucc 324140694689312, Int.ofNat 893243391417479, Int.negSucc 160038623102387, Int.negSucc 336999792159120, Int.ofNat 176765132135955,
    Int.ofNat 109461214724056, Int.negSucc 116685831185535, Int.negSucc 21654477435384, Int.ofNat 64806288399576, Int.negSucc 8804413020679, Int.negSucc 31184356332455, Int.ofNat 15121049585819, Int.ofNat 13101380464758,
    Int.negSucc 13682396376257, Int.negSucc 5264338622335, Int.ofNat 11797238514278, Int.ofNat 1062092185006, Int.negSucc 8510366662335, Int.ofNat 2047301057183, Int.ofNat 3429164287671, Int.negSucc 2693781595341,
    Int.ofNat 120569250368, Int.ofNat 1067795759430, Int.negSucc 451878937827, Int.ofNat 395068515656, Int.negSucc 567752018768, Int.negSucc 433905080045, Int.ofNat 832282393386, Int.negSucc 77720738077,
    Int.negSucc 278815676920, Int.ofNat 153661297068, Int.negSucc 108533760351, Int.ofNat 32353919212, Int.ofNat 63027642483, Int.negSucc 48487934170, Int.ofNat 13407185830, Int.negSucc 6659694913,
    Int.negSucc 2044748519, Int.ofNat 4840025006, Int.negSucc 1836902618, Int.ofNat 1244153210, Int.negSucc 509957878, Int.ofNat 87337679, Int.negSucc 61501334, Int.negSucc 129910,
    Int.negSucc 2248850, Int.negSucc 67662, Int.ofNat 188544, Int.ofNat 24244, Int.ofNat 24016, Int.ofNat 2439, Int.ofNat 1141, Int.ofNat 99,
    Int.ofNat 29, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3681022127619390567, Int.negSucc 9445760030797072898, Int.ofNat 15244886905684342107, Int.negSucc 22532646023442247171, Int.ofNat 26858039519255235717, Int.negSucc 24211684671165224105, Int.ofNat 14845238174319333486, Int.negSucc 3616030197477845241,
    Int.negSucc 4012337241560870993, Int.ofNat 6085693416906561275, Int.negSucc 4477973735405743264, Int.ofNat 2134591118321002675, Int.negSucc 673485796104237178, Int.ofNat 145810009092698627, Int.negSucc 38981841895736645, Int.ofNat 17741504518445721,
    Int.negSucc 2142066001088553, Int.negSucc 3758689016630015, Int.ofNat 1733614189124373, Int.ofNat 675290002398132, Int.negSucc 852461913092511, Int.ofNat 27438593241190, Int.ofNat 364675093631661, Int.negSucc 130606719451928,
    Int.negSucc 134444299774760, Int.ofNat 102814845387562, Int.ofNat 37054591583419, Int.negSucc 63096856421726, Int.ofNat 301938743899, Int.ofNat 32890432041753, Int.negSucc 12001052818749, Int.negSucc 15252376208792,
    Int.ofNat 13011831856483, Int.ofNat 7059125031244, Int.negSucc 11080066876048, Int.negSucc 1771883085379, Int.ofNat 8074798160234, Int.negSucc 1965163109879, Int.negSucc 3758952863980, Int.ofNat 2196702800753,
    Int.ofNat 75937572501, Int.negSucc 137519129150, Int.ofNat 1003798622433, Int.negSucc 1098371537863, Int.negSucc 282974375418, Int.ofNat 630200053693, Int.negSucc 269981586677, Int.ofNat 187257143170,
    Int.ofNat 92220423609, Int.negSucc 303711312165, Int.ofNat 115829021020, Int.ofNat 43563782650, Int.negSucc 38644879259, Int.ofNat 35761728157, Int.negSucc 26678675920, Int.ofNat 1022784119,
    Int.ofNat 4055796122, Int.negSucc 2444775434, Int.ofNat 2813515688, Int.negSucc 1024077521, Int.ofNat 345530013, Int.negSucc 181200523, Int.ofNat 8936412, Int.negSucc 12686923,
    Int.negSucc 472536, Int.ofNat 135418, Int.ofNat 36691, Int.ofNat 75523, Int.ofNat 8237, Int.ofNat 4986, Int.ofNat 466, Int.ofNat 164,
    Int.ofNat 13, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11675782518210910958, Int.ofNat 24013988731131096873, Int.negSucc 25377244241993605437, Int.ofNat 25591566971980164217, Int.negSucc 22350892399300491865, Int.ofNat 14845238174319333486, Int.negSucc 5187847004561009479, Int.negSucc 2731150402864727865,
    Int.ofNat 6224531105701568087, Int.negSucc 5612264286494422079, Int.ofNat 3246646063461659820, Int.negSucc 1248016166333530741, Int.ofNat 299249941736996304, Int.negSucc 51910611859707412, Int.ofNat 24979660066548074, Int.negSucc 12667899416234376,
    Int.negSucc 1157650853994166, Int.ofNat 4095916201178897, Int.negSucc 985667779932740, Int.negSucc 1004687037377965, Int.ofNat 731280539128244, Int.ofNat 129755902308130, Int.negSucc 372919181407556, Int.ofNat 68260916178037,
    Int.ofNat 158090707398950, Int.negSucc 82386052913899, Int.negSucc 53560573937170, Int.ofNat 58000241577443, Int.ofNat 8336174204941, Int.negSucc 33305561774291, Int.ofNat 7097248210728, Int.ofNat 17135716702699,
    Int.negSucc 10196224307502, Int.negSucc 8914626309082, Int.ofNat 10498560850068, Int.ofNat 3798501475903, Int.negSucc 8537211110183, Int.ofNat 448145513370, Int.ofNat 3976778223280, Int.negSucc 2202128975279,
    Int.negSucc 171208490869, Int.ofNat 1180949546007, Int.negSucc 566266129340, Int.ofNat 245443748464, Int.negSucc 371323428819, Int.negSucc 432461436851, Int.ofNat 784136424850, Int.negSucc 39188609323,
    Int.negSucc 329958224351, Int.ofNat 156070337620, Int.negSucc 73806250870, Int.ofNat 17209419184, Int.ofNat 62277444936, Int.negSucc 47359047062, Int.ofNat 10190616938, Int.negSucc 3865652000,
    Int.negSucc 2354352051, Int.ofNat 4731053038, Int.negSucc 1714428660, Int.ofNat 1035001881, Int.negSucc 439718128, Int.ofNat 59748039, Int.negSucc 47911528, Int.negSucc 876652,
    Int.negSucc 1247105, Int.negSucc 28491, Int.ofNat 184006, Int.ofNat 22121, Int.ofNat 18829, Int.ofNat 1876, Int.ofNat 797, Int.ofNat 68,
    Int.ofNat 18, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11019952304958287572, Int.negSucc 21599835264227774023, Int.ofNat 19977621628231544140, Int.negSucc 16479942338056020029, Int.ofNat 10738546322763989619, Int.negSucc 3616030197477845241, Int.negSucc 2731150402864727865, Int.ofNat 6166008182747221244,
    Int.negSucc 6173172654283141653, Int.ofNat 4100436722079955764, Int.negSucc 1859424863309208461, Int.ofNat 526920506471186211, Int.negSucc 75433018867325514, Int.ofNat 19223725244799444, Int.negSucc 22163536562819630, Int.ofNat 7286580150228825,
    Int.ofNat 4144364855441424, Int.negSucc 3697989108137747, Int.ofNat 33413109605418, Int.ofNat 1217484208417390, Int.negSucc 512129031186682, Int.negSucc 288047041197609, Int.ofNat 347903733777999, Int.ofNat 7917599367160,
    Int.negSucc 172106042047744, Int.ofNat 52018537866893, Int.ofNat 69451428773729, Int.negSucc 49342023501256, Int.negSucc 19263590545757, Int.ofNat 32634102525709, Int.negSucc 1912797123351, Int.negSucc 18599499921998,
    Int.ofNat 8127392541774, Int.ofNat 10821813241711, Int.negSucc 8836573737521, Int.negSucc 5035158278565, Int.ofNat 7516405499812, Int.ofNat 64132457708, Int.negSucc 4177417256924, Int.ofNat 1558550998576,
    Int.ofNat 583399350694, Int.negSucc 195332442097, Int.ofNat 870154937070, Int.negSucc 1071170230813, Int.negSucc 375415991597, Int.ofNat 784261367516, Int.negSucc 218685130912, Int.ofNat 45032294336,
    Int.ofNat 116627791977, Int.negSucc 272345764392, Int.ofNat 99165710808, Int.ofNat 59573629215, Int.negSucc 46095086903, Int.ofNat 29865106120, Int.negSucc 21846076468, Int.negSucc 345757952,
    Int.ofNat 4976871662, Int.negSucc 2377415077, Int.ofNat 2431165568, Int.negSucc 894445942, Int.ofNat 248004629, Int.negSucc 142662169, Int.ofNat 3069506, Int.negSucc 8242693,
    Int.negSucc 393021, Int.ofNat 267521, Int.ofNat 41292, Int.ofNat 60731, Int.ofNat 6451, Int.ofNat 3418, Int.ofNat 311, Int.ofNat 98,
    Int.ofNat 7, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 5141569604793105160, Int.ofNat 9578007859335879847, Int.negSucc 7457619000392466457, Int.ofNat 4033724592555870336, Int.ofNat 160953846711314014, Int.negSucc 4012337241560870993, Int.ofNat 6224531105701568087, Int.negSucc 6173172654283141653,
    Int.ofNat 4417156077617710792, Int.negSucc 2257127115736918485, Int.ofNat 745184712535521133, Int.negSucc 112748628961423411, Int.ofNat 3093486021604023, Int.negSucc 23227044464973475, Int.ofNat 19011087519262764, Int.negSucc 390878754379217,
    Int.negSucc 5963399904529541, Int.ofNat 2403171364658189, Int.ofNat 925905176505369, Int.negSucc 1205676247143476, Int.ofNat 204344601762994, Int.ofNat 416433490629690, Int.negSucc 278748613955130, Int.negSucc 90002928638493,
    Int.ofNat 170953481128039, Int.negSucc 14749961083886, Int.negSucc 80849955843980, Int.ofNat 35000051383501, Int.ofNat 28830205711683, Int.negSucc 29117439224055, Int.negSucc 4857259027069, Int.ofNat 19402856304501,
    Int.negSucc 3760312052940, Int.negSucc 12513043398630, Int.ofNat 7233890242952, Int.ofNat 7069097323370, Int.negSucc 7545682355907, Int.negSucc 1764199332498, Int.ofNat 4252065849230, Int.negSucc 1347623430322,
    Int.negSucc 478138092987, Int.ofNat 1229907816851, Int.negSucc 712239094126, Int.ofNat 42676387984, Int.negSucc 76141129084, Int.negSucc 408081080745, Int.ofNat 671645044149, Int.ofNat 10751613234,
    Int.negSucc 376242524582, Int.ofNat 153575754596, Int.negSucc 27337535764, Int.negSucc 2728337363, Int.ofNat 58278220673, Int.negSucc 44156347571, Int.ofNat 6274393817, Int.negSucc 451822238,
    Int.negSucc 2608309192, Int.ofNat 4418422465, Int.negSucc 1535449627, Int.ofNat 775982787, Int.negSucc 352010021, Int.ofNat 31640730, Int.negSucc 32735135, Int.negSucc 1261377,
    Int.negSucc 316300, Int.ofNat 18281, Int.ofNat 162074, Int.ofNat 18481, Int.ofNat 12929, Int.ofNat 1253, Int.ofNat 465, Int.ofNat 38,
    Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 286405336778709358, Int.ofNat 1004326409322176880, Int.negSucc 2199511438888493901, Int.ofNat 3836251920887394561, Int.negSucc 5353577345469493039, Int.ofNat 6085693416906561275, Int.negSucc 5612264286494422079, Int.ofNat 4100436722079955764,
    Int.negSucc 2257127115736918485, Int.ofNat 836462175340231623, Int.negSucc 143922073888812402, Int.negSucc 12782203720753504, Int.negSucc 15751962536358890, Int.ofNat 29019172320281747, Int.negSucc 9114299013908625, Int.negSucc 6033146475793738,
    Int.ofNat 5541389914960127, Int.negSucc 455963187650730, Int.negSucc 1570519162306432, Int.ofNat 913669229578495, Int.ofNat 136714863922584, Int.negSucc 472082551947371, Int.ofNat 163745035862296, Int.ofNat 164335719396088,
    Int.negSucc 147021719529542, Int.negSucc 28558561964152, Int.ofNat 84759124917541, Int.negSucc 16844197855134, Int.negSucc 37582873576488, Int.ofNat 23341008804673, Int.ofNat 11025948350930, Int.negSucc 18316416831900,
    Int.ofNat 148417615991, Int.ofNat 13487074404352, Int.negSucc 4229011214697, Int.negSucc 8413346301162, Int.ofNat 5553450687396, Int.ofNat 2614996934495, Int.negSucc 4089717066993, Int.ofNat 588252754019,
    Int.ofNat 1098905600128, Int.negSucc 241010686221, Int.ofNat 644015617285, Int.negSucc 952826423363, Int.negSucc 457371895003, Int.ofNat 917201131646, Int.negSucc 145844662394, Int.negSucc 133331547149,
    Int.ofNat 140431815537, Int.negSucc 215381684585, Int.ofNat 74157056094, Int.ofNat 73003551794, Int.negSucc 52468626935, Int.ofNat 22015471878, Int.negSucc 15371331975, Int.negSucc 1637787480,
    Int.ofNat 5672620905, Int.negSucc 2226838296, Int.ofNat 1928760095, Int.negSucc 733979554, Int.ofNat 148759021, Int.negSucc 100790053, Int.negSucc 1175926, Int.negSucc 4126015,
    Int.negSucc 233064, Int.ofNat 326398, Int.ofNat 41316, Int.ofNat 42923, Int.ofNat 4424, Int.ofNat 1973, Int.ofNat 172, Int.ofNat 46,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2481431183306354662, Int.negSucc 5062299028643796820, Int.ofNat 5286045801651013108, Int.negSucc 5428473127187127077, Int.ofNat 5222197212754439120, Int.negSucc 4477973735405743264, Int.ofNat 3246646063461659820, Int.negSucc 1859424863309208461,
    Int.ofNat 745184712535521133, Int.negSucc 143922073888812402, Int.negSucc 19135228619365481, Int.negSucc 7882174218506901, Int.ofNat 34444518052380462, Int.negSucc 18631738949430984, Int.negSucc 3522545992500047, Int.ofNat 8402534602942034,
    Int.negSucc 2826234304949099, Int.negSucc 1361956970365283, Int.ofNat 1610721385119982, Int.negSucc 396986445245521, Int.negSucc 419243699923645, Int.ofNat 428017850032424, Int.negSucc 18395684769169, Int.negSucc 211607311183126,
    Int.ofNat 98618125617948, Int.ofNat 68691142917063, Int.negSucc 76794983652397, Int.negSucc 5780614781174, Int.ofNat 41746879280907, Int.negSucc 14031942763821, Int.negSucc 17354486718041, Int.ofNat 16244863510487,
    Int.ofNat 5184419857255, Int.negSucc 13706887625181, Int.ofNat 1436720056198, Int.ofNat 9584587526766, Int.negSucc 4788596546993, Int.negSucc 4109834732214, Int.ofNat 3772047490696, Int.negSucc 150248968678,
    Int.negSucc 664722367041, Int.ofNat 1130053918178, Int.negSucc 864771037800, Int.negSucc 187846579704, Int.ofNat 306364507167, Int.negSucc 345775634223, Int.ofNat 466106041776, Int.ofNat 65570513264,
    Int.negSucc 391626925351, Int.ofNat 141402839596, Int.ofNat 24571806783, Int.negSucc 25074046133, Int.ofNat 49453360687, Int.negSucc 37856806918, Int.ofNat 2332183924, Int.ofNat 2991733687,
    Int.negSucc 2702978073, Int.ofNat 3827286548, Int.negSucc 1303799132, Int.ofNat 504457199, Int.negSucc 257031596, Int.ofNat 9519180, Int.negSucc 18703259, Int.negSucc 1126682,
    Int.ofNat 309820, Int.ofNat 56272, Int.ofNat 123418, Int.ofNat 13525, Int.ofNat 7509, Int.ofNat 699, Int.ofNat 217, Int.ofNat 16,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2148300867744694193, Int.ofNat 4236160759705214710, Int.negSucc 4030381931605145182, Int.ofNat 3623423291232147934, Int.negSucc 2977328866016033507, Int.ofNat 2134591118321002675, Int.negSucc 1248016166333530741, Int.ofNat 526920506471186211,
    Int.negSucc 112748628961423411, Int.negSucc 12782203720753504, Int.negSucc 7882174218506901, Int.ofNat 35926656889924626, Int.negSucc 24709933145462292, Int.negSucc 186261560395567, Int.ofNat 10195896380643530, Int.negSucc 5568938684093106,
    Int.negSucc 561417318356946, Int.ofNat 2154010747684023, Int.negSucc 1034424426128786, Int.negSucc 154733446760255, Int.ofNat 549217011561557, Int.negSucc 281202544730953, Int.negSucc 126993673781135, Int.ofNat 215211289129618,
    Int.negSucc 30230696987796, Int.negSucc 98723805672290, Int.ofNat 56116141187449, Int.ofNat 27060195823867, Int.negSucc 40529776427434, Int.ofNat 2961227425725, Int.ofNat 21118217109033, Int.negSucc 11045801807610,
    Int.negSucc 9211504613904, Int.ofNat 12351407797971, Int.ofNat 2621422653522, Int.negSucc 10192008187788, Int.ofNat 1749444504346, Int.ofNat 4928684512249, Int.negSucc 3047720813430, Int.negSucc 549380542836,
    Int.ofNat 1418981321843, Int.negSucc 289803044943, Int.ofNat 330229784456, Int.negSucc 680469319883, Int.negSucc 493264861939, Int.ofNat 952699250448, Int.negSucc 56421586853, Int.negSucc 315827923134,
    Int.ofNat 156230216856, Int.negSucc 130443167822, Int.ofNat 40861678948, Int.ofNat 77882287853, Int.negSucc 54926850162, Int.ofNat 13124683809, Int.negSucc 7806787418, Int.negSucc 2553271480,
    Int.ofNat 5821826773, Int.negSucc 1981368307, Int.ofNat 1355858483, Int.negSucc 556561328, Int.ofNat 66269352, Int.negSucc 61719834, Int.negSucc 2893001, Int.negSucc 1108066,
    Int.negSucc 48227, Int.ofNat 297721, Int.ofNat 34840, Int.ofNat 25623, Int.ofNat 2538, Int.ofNat 916, Int.ofNat 74, Int.ofNat 16,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1103642636566867272, Int.negSucc 2133881185917121576, Int.ofNat 1915989725049145843, Int.negSucc 1567278553360384270, Int.ofNat 1127908737248789657, Int.negSucc 673485796104237178, Int.ofNat 299249941736996304, Int.negSucc 75433018867325514,
    Int.ofNat 3093486021604023, Int.negSucc 15751962536358890, Int.ofNat 34444518052380462, Int.negSucc 24709933145462292, Int.ofNat 1341009472920284, Int.ofNat 10903962957273943, Int.negSucc 7751792303976685, Int.ofNat 513837890341684,
    Int.ofNat 2483293429397677, Int.negSucc 1668020393041180, Int.ofNat 199822155181811, Int.ofNat 519858597627835, Int.negSucc 488801703807529, Int.ofNat 73812252948156, Int.ofNat 229811232161116, Int.negSucc 165329365760224,
    Int.negSucc 45268792832926, Int.ofNat 106683751714171, Int.negSucc 23578675327099, Int.negSucc 45154877513164, Int.ofNat 32279427410208, Int.ofNat 9351778922424, Int.negSucc 22490397436932, Int.ofNat 5482704189444,
    Int.ofNat 13227210659174, Int.negSucc 9762578536039, Int.negSucc 5856738056841, Int.ofNat 9310537251311, Int.negSucc 168384888648, Int.negSucc 5536019015878, Int.ofNat 2186291816855, Int.ofNat 1109590095116,
    Int.negSucc 593338555121, Int.ofNat 837949847172, Int.negSucc 967088395522, Int.negSucc 398508000875, Int.ofNat 714656649750, Int.negSucc 238991722536, Int.ofNat 162762587223, Int.ofNat 115340084345,
    Int.negSucc 349142918926, Int.ofNat 115503780065, Int.ofNat 70403407032, Int.negSucc 45734317118, Int.ofNat 35754636755, Int.negSucc 28077171254, Int.negSucc 861473634, Int.ofNat 5717456525,
    Int.negSucc 2590639949, Int.ofNat 2965433018, Int.negSucc 1033577119, Int.ofNat 264025327, Int.negSucc 166310655, Int.negSucc 2952718, Int.negSucc 7949558, Int.negSucc 629976,
    Int.ofNat 551439, Int.ofNat 70329, Int.ofNat 78069, Int.ofNat 8222, Int.ofNat 3513, Int.ofNat 306, Int.ofNat 76, Int.ofNat 5,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 389767299964821957, Int.ofNat 740614182690150290, Int.negSucc 630766136264721344, Int.ofNat 471099340030723191, Int.negSucc 295950594247592232, Int.ofNat 145810009092698627, Int.negSucc 51910611859707412, Int.ofNat 19223725244799444,
    Int.negSucc 23227044464973475, Int.ofNat 29019172320281747, Int.negSucc 18631738949430984, Int.negSucc 186261560395567, Int.ofNat 10903962957273943, Int.negSucc 8579617046762001, Int.ofNat 1290074894701594, Int.ofNat 2619129902606383,
    Int.negSucc 2197811030894095, Int.ofNat 542148671766941, Int.ofNat 424161567650557, Int.negSucc 589653778753523, Int.ofNat 281589204753749, Int.ofNat 129433418679701, Int.negSucc 257434556712980, Int.ofNat 71691276089248,
    Int.ofNat 105775861749401, Int.negSucc 88312549269494, Int.negSucc 13963226148244, Int.ofNat 51886019262671, Int.negSucc 17169780812181, Int.negSucc 19702148373090, Int.ofNat 19570587215841, Int.ofNat 2780369068301,
    Int.negSucc 14928485635961, Int.ofNat 5411790083057, Int.ofNat 9353110578469, Int.negSucc 8241715672979, Int.negSucc 3199407584716, Int.ofNat 5692363443764, Int.negSucc 949107409958, Int.negSucc 1404651426521,
    Int.ofNat 1337489247460, Int.negSucc 399193242134, Int.negSucc 23043886414, Int.negSucc 211145121202, Int.negSucc 449760422392, Int.ofNat 805527500441, Int.ofNat 36012797550, Int.negSucc 446527201300,
    Int.ofNat 156271140786, Int.negSucc 27697128812, Int.ofNat 2164535624, Int.ofNat 69729636024, Int.negSucc 50852124194, Int.ofNat 4834243721, Int.negSucc 296870134, Int.negSucc 2930544131,
    Int.ofNat 5232107451, Int.negSucc 1653565606, Int.ofNat 796946547, Int.negSucc 380168149, Int.ofNat 12873742, Int.negSucc 30566831, Int.negSucc 2443438, Int.ofNat 511171,
    Int.ofNat 83080, Int.ofNat 210329, Int.ofNat 23547, Int.ofNat 12269, Int.ofNat 1141, Int.ofNat 318, Int.ofNat 23, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 106545883282835730, Int.negSucc 199891158273128156, Int.ofNat 164143247762869694, Int.negSucc 116411204619491453, Int.ofNat 70718411700209826, Int.negSucc 38981841895736645, Int.ofNat 24979660066548074, Int.negSucc 22163536562819630,
    Int.ofNat 19011087519262764, Int.negSucc 9114299013908625, Int.negSucc 3522545992500047, Int.ofNat 10195896380643530, Int.negSucc 7751792303976685, Int.ofNat 1290074894701594, Int.ofNat 2647044149008243, Int.negSucc 2508996578507913,
    Int.ofNat 795746179340631, Int.ofNat 337017476434142, Int.negSucc 617590725749636, Int.ofNat 422309086172125, Int.negSucc 21395025475933, Int.negSucc 259869123197914, Int.ofNat 195690875175848, Int.ofNat 39963479457643,
    Int.negSucc 131937531568911, Int.ofNat 44419426007395, Int.ofNat 46520608938983, Int.negSucc 46698774203208, Int.negSucc 957936134966, Int.ofNat 25821599072917, Int.negSucc 12747973212328, Int.negSucc 8984648941957,
    Int.ofNat 14296225446418, Int.negSucc 197101239445, Int.negSucc 11077196140031, Int.ofNat 4648173362127, Int.ofNat 4863365903509, Int.negSucc 4745373008530, Int.negSucc 241634322978, Int.ofNat 1871788980923,
    Int.negSucc 266564645195, Int.ofNat 406561292529, Int.negSucc 908883024757, Int.negSucc 527515325705, Int.ofNat 1015037197054, Int.negSucc 98657236775, Int.negSucc 191078958920, Int.ofNat 148603030347,
    Int.negSucc 235709774294, Int.ofNat 74618354206, Int.ofNat 95734365889, Int.negSucc 59248367660, Int.ofNat 19530788679, Int.negSucc 15676825918, Int.negSucc 2730774413, Int.ofNat 7024305773,
    Int.negSucc 2294198506, Int.ofNat 1953905093, Int.negSucc 748160448, Int.ofNat 91263523, Int.negSucc 90563703, Int.negSucc 6217036, Int.negSucc 1433203, Int.negSucc 108630,
    Int.ofNat 490331, Int.ofNat 58423, Int.ofNat 39057, Int.ofNat 3874, Int.ofNat 1228, Int.ofNat 95, Int.ofNat 17, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29365172951909250, Int.ofNat 55334919450925568, Int.negSucc 46406460689264417, Int.ofNat 35116771738310475, Int.negSucc 24947824714450406, Int.ofNat 17741504518445721, Int.negSucc 12667899416234376, Int.ofNat 7286580150228825,
    Int.negSucc 390878754379217, Int.negSucc 6033146475793738, Int.ofNat 8402534602942034, Int.negSucc 5568938684093106, Int.ofNat 513837890341684, Int.ofNat 2619129902606383, Int.negSucc 2508996578507913, Int.ofNat 891251797583278,
    Int.ofNat 292451267180203, Int.negSucc 621775838307396, Int.ofNat 490499486335655, Int.negSucc 150351683815005, Int.negSucc 195935541805278, Int.ofNat 274157352447556, Int.negSucc 66631991386716, Int.negSucc 127734710624953,
    Int.ofNat 108375163903424, Int.ofNat 11624009414926, Int.negSucc 63026872415492, Int.ofNat 27267514409511, Int.ofNat 19090405825881, Int.negSucc 25393890410438, Int.ofNat 3327671475566, Int.ofNat 14993878139993,
    Int.negSucc 11083933516112, Int.negSucc 5352691802103, Int.ofNat 11348223649705, Int.negSucc 1865490855563, Int.negSucc 6852453395528, Int.ofNat 3760741736444, Int.ofNat 1488794375629, Int.negSucc 1413600772958,
    Int.ofNat 824659556522, Int.negSucc 618521469301, Int.negSucc 334402759159, Int.ofNat 415247509154, Int.negSucc 313305575914, Int.ofNat 430291363027, Int.ofNat 111265922326, Int.negSucc 459821486730,
    Int.ofNat 134692276912, Int.ofNat 67001196954, Int.negSucc 35318146498, Int.ofNat 48811006986, Int.negSucc 39121324494, Int.negSucc 1046169171, Int.ofNat 5588608452, Int.negSucc 2819415718,
    Int.ofNat 3964507281, Int.negSucc 1273836960, Int.ofNat 347343410, Int.negSucc 224128243, Int.negSucc 9871721, Int.negSucc 10110651, Int.negSucc 1064121, Int.ofNat 938623,
    Int.ofNat 119623, Int.ofNat 113132, Int.ofNat 11976, Int.ofNat 4365, Int.ofNat 363, Int.ofNat 73, Int.ofNat 4, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 7987722209414736, Int.negSucc 15032880054816896, Int.ofNat 12507139918256490, Int.negSucc 9118024745421399, Int.ofNat 5561159625717001, Int.negSucc 2142066001088553, Int.negSucc 1157650853994166, Int.ofNat 4144364855441424,
    Int.negSucc 5963399904529541, Int.ofNat 5541389914960127, Int.negSucc 2826234304949099, Int.negSucc 561417318356946, Int.ofNat 2483293429397677, Int.negSucc 2197811030894095, Int.ofNat 795746179340631, Int.ofNat 292451267180203,
    Int.negSucc 622717229306876, Int.ofNat 511765905100717, Int.negSucc 224737263672644, Int.negSucc 119613304465453, Int.ofNat 296986751720988, Int.negSucc 167509444327513, Int.negSucc 78326440555408, Int.ofNat 154098580733821,
    Int.negSucc 44838331543985, Int.negSucc 58421795783954, Int.ofNat 55545707974320, Int.negSucc 1078064069111, Int.negSucc 29169403002797, Int.ofNat 17668460615858, Int.ofNat 7445911062887, Int.negSucc 15958006195995,
    Int.ofNat 4758770786060, Int.ofNat 9999333835926, Int.negSucc 9538725134205, Int.negSucc 3152116800115, Int.ofNat 7207629483512, Int.negSucc 1363786074277, Int.negSucc 2284137945111, Int.ofNat 1616352512035,
    Int.ofNat 31590093676, Int.negSucc 17485896134, Int.negSucc 539679818166, Int.negSucc 520155843178, Int.ofNat 1020165783601, Int.ofNat 42866595971, Int.negSucc 481333149059, Int.ofNat 156079526491,
    Int.negSucc 71077685642, Int.ofNat 22574347039, Int.ofNat 90277308899, Int.negSucc 60366949423, Int.ofNat 5148910942, Int.negSucc 3023071311, Int.negSucc 3223342898, Int.ofNat 6581369089,
    Int.negSucc 1880204196, Int.ofNat 1002019864, Int.negSucc 476684056, Int.ofNat 446117, Int.negSucc 37059305, Int.negSucc 4051232, Int.ofNat 1240008, Int.ofNat 173212,
    Int.ofNat 296856, Int.ofNat 33581, Int.ofNat 14337, Int.ofNat 1274, Int.ofNat 281, Int.ofNat 17, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60693648222937, Int.negSucc 157952558242147, Int.ofNat 912381785899555, Int.negSucc 1928456488566798, Int.ofNat 2956010262880977, Int.negSucc 3758689016630015, Int.ofNat 4095916201178897, Int.negSucc 3697989108137747,
    Int.ofNat 2403171364658189, Int.negSucc 455963187650730, Int.negSucc 1361956970365283, Int.ofNat 2154010747684023, Int.negSucc 1668020393041180, Int.ofNat 542148671766941, Int.ofNat 337017476434142, Int.negSucc 621775838307396,
    Int.ofNat 511765905100717, Int.negSucc 247206458886942, Int.negSucc 70726477723163, Int.ofNat 288994855463842, Int.negSucc 234252453694925, Int.negSucc 11795555953507, Int.ofNat 167264754112436, Int.negSucc 104438634790921,
    Int.negSucc 33305087108426, Int.ofNat 75869794706643, Int.negSucc 27738422129435, Int.negSucc 22934032836187, Int.ofNat 29802705645864, Int.negSucc 5192337822474, Int.negSucc 14606444157422, Int.ofNat 13606967029373,
    Int.ofNat 1894736499848, Int.negSucc 12284811036172, Int.ofNat 5159305703332, Int.ofNat 5789985541107, Int.negSucc 6057639739600, Int.negSucc 343806340798, Int.ofNat 2743589569866, Int.negSucc 463558500635,
    Int.ofNat 171124193254, Int.negSucc 841456069045, Int.negSucc 525896072319, Int.ofNat 995655174929, Int.negSucc 108570143495, Int.negSucc 103574924140, Int.ofNat 150644332942, Int.negSucc 320160052376,
    Int.ofNat 90190550428, Int.ofNat 119688542110, Int.negSucc 61859361366, Int.ofNat 22104058607, Int.negSucc 21477054305, Int.negSucc 3573642029, Int.ofNat 8434368571, Int.negSucc 2428684459,
    Int.ofNat 2370407502, Int.negSucc 879866394, Int.ofNat 71047203, Int.negSucc 104907972, Int.negSucc 11071014, Int.negSucc 64929, Int.ofNat 26058, Int.ofNat 699092,
    Int.ofNat 84715, Int.ofNat 43588, Int.ofNat 4144, Int.ofNat 1008, Int.ofNat 67, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1266087750917850, Int.ofNat 2541194345055424, Int.negSucc 2542143489503047, Int.ofNat 2462536624139993, Int.negSucc 2217328618551669, Int.ofNat 1733614189124373, Int.negSucc 985667779932740, Int.ofNat 33413109605418,
    Int.ofNat 925905176505369, Int.negSucc 1570519162306432, Int.ofNat 1610721385119982, Int.negSucc 1034424426128786, Int.ofNat 199822155181811, Int.ofNat 424161567650557, Int.negSucc 617590725749636, Int.ofNat 490499486335655,
    Int.negSucc 224737263672644, Int.negSucc 70726477723163, Int.ofNat 281675088769763, Int.negSucc 265926019808609, Int.ofNat 41314902016240, Int.ofNat 157528295326065, Int.negSucc 149914274202500, Int.ofNat 5851306787966,
    Int.ofNat 82880139350122, Int.negSucc 54636463598240, Int.negSucc 9056794649837, Int.ofNat 35151534900521, Int.negSucc 18397659601614, Int.negSucc 8364489268826, Int.ofNat 18098850478934, Int.negSucc 6908971642008,
    Int.negSucc 8996236311260, Int.ofNat 11681081607418, Int.negSucc 501326845565, Int.negSucc 8600347443826, Int.ofNat 4311116650390, Int.ofNat 2680021986828, Int.negSucc 2337711279775, Int.ofNat 495021450435,
    Int.negSucc 129016372898, Int.negSucc 306494298933, Int.ofNat 203912828204, Int.negSucc 355166522480, Int.ofNat 595463245324, Int.ofNat 140792064848, Int.negSucc 561375479059, Int.ofNat 134213264731,
    Int.ofNat 84702024905, Int.negSucc 30177663174, Int.ofNat 57098584508, Int.negSucc 46906180403, Int.negSucc 3245721958, Int.ofNat 6571158668, Int.negSucc 2862893293, Int.ofNat 4707053850,
    Int.negSucc 1410027283, Int.ofNat 316245740, Int.negSucc 249541070, Int.negSucc 23215064, Int.negSucc 7353776, Int.negSucc 958606, Int.ofNat 1449498, Int.ofNat 189041,
    Int.ofNat 122738, Int.ofNat 12509, Int.ofNat 3370, Int.ofNat 240, Int.ofNat 31, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 190995487271160, Int.negSucc 337376336254375, Int.ofNat 204462297660670, Int.ofNat 20432737141469, Int.negSucc 324140694689312, Int.ofNat 675290002398132, Int.negSucc 1004687037377965, Int.ofNat 1217484208417390,
    Int.negSucc 1205676247143476, Int.ofNat 913669229578495, Int.negSucc 396986445245521, Int.negSucc 154733446760255, Int.ofNat 519858597627835, Int.negSucc 589653778753523, Int.ofNat 422309086172125, Int.negSucc 150351683815005,
    Int.negSucc 119613304465453, Int.ofNat 288994855463842, Int.negSucc 265926019808609, Int.ofNat 61285204855241, Int.ofNat 146856429926281, Int.negSucc 175706278426714, Int.ofNat 43165399853991, Int.ofNat 77748297554609,
    Int.negSucc 78670914898081, Int.ofNat 9675202226671, Int.ofNat 34422499908168, Int.negSucc 29161276137371, Int.ofNat 1828118679854, Int.ofNat 17460668434417, Int.negSucc 13733133581331, Int.negSucc 2125664010094,
    Int.ofNat 12351641452650, Int.negSucc 7651224054883, Int.negSucc 5577921441443, Int.ofNat 8264956481884, Int.negSucc 417455024273, Int.negSucc 3578371279797, Int.ofNat 1708589315785, Int.ofNat 555839148692,
    Int.negSucc 189557893961, Int.negSucc 695292029536, Int.negSucc 546755596696, Int.ofNat 1159560000700, Int.ofNat 94322005866, Int.negSucc 566310413894, Int.ofNat 148070019852, Int.negSucc 72726114687,
    Int.ofNat 28543952463, Int.ofNat 109548502781, Int.negSucc 67881627569, Int.ofNat 806068089, Int.negSucc 2965667704, Int.negSucc 3443624746, Int.ofNat 7813000298, Int.negSucc 1953201038,
    Int.ofNat 959076324, Int.negSucc 513397064, Int.negSucc 34302700, Int.negSucc 31020323, Int.negSucc 4394076, Int.ofNat 2532758, Int.ofNat 359246, Int.ofNat 320018,
    Int.ofNat 35066, Int.ofNat 10533, Int.ofNat 798, Int.ofNat 111, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 410852326219806, Int.negSucc 831850515695953, Int.ofNat 857042707757475, Int.negSucc 885282327409896, Int.ofNat 893243391417479, Int.negSucc 852461913092511, Int.ofNat 731280539128244, Int.negSucc 512129031186682,
    Int.ofNat 204344601762994, Int.ofNat 136714863922584, Int.negSucc 419243699923645, Int.ofNat 549217011561557, Int.negSucc 488801703807529, Int.ofNat 281589204753749, Int.negSucc 21395025475933, Int.negSucc 195935541805278,
    Int.ofNat 296986751720988, Int.negSucc 234252453694925, Int.ofNat 41314902016240, Int.ofNat 146856429926281, Int.negSucc 183827007101617, Int.ofNat 63712601451136, Int.ofNat 68978314145006, Int.negSucc 94796083659398,
    Int.ofNat 28988938882171, Int.ofNat 31314531654510, Int.negSucc 37437298069715, Int.ofNat 12214748110226, Int.ofNat 13238659929242, Int.negSucc 18559792474431, Int.ofNat 5694173264076, Int.ofNat 9078471120754,
    Int.negSucc 12277037587854, Int.ofNat 1357999941121, Int.ofNat 8393009336746, Int.negSucc 5798951388790, Int.negSucc 1939528557164, Int.ofNat 3771774485777, Int.negSucc 270606065529, Int.negSucc 429716933800,
    Int.negSucc 723303682557, Int.negSucc 472024941664, Int.ofNat 1043012556168, Int.negSucc 71899674836, Int.negSucc 149798979159, Int.ofNat 163485670753, Int.negSucc 357503703299, Int.ofNat 85894216212,
    Int.ofNat 156852394319, Int.negSucc 67567173799, Int.ofNat 15776459325, Int.negSucc 22721803198, Int.negSucc 4798494340, Int.ofNat 10435209461, Int.negSucc 2338484951, Int.ofNat 2339334659,
    Int.negSucc 921522363, Int.negSucc 14880601, Int.negSucc 91521103, Int.negSucc 13583473, Int.ofNat 3271365, Int.ofNat 521937, Int.ofNat 771400, Int.ofNat 91272,
    Int.ofNat 30860, Int.ofNat 2492, Int.ofNat 370, Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 190752190086870, Int.ofNat 369384770102883, Int.negSucc 329855819478756, Int.ofNat 261770628208162, Int.negSucc 160038623102387, Int.ofNat 27438593241190, Int.ofNat 129755902308130, Int.negSucc 288047041197609,
    Int.ofNat 416433490629690, Int.negSucc 472082551947371, Int.ofNat 428017850032424, Int.negSucc 281202544730953, Int.ofNat 73812252948156, Int.ofNat 129433418679701, Int.negSucc 259869123197914, Int.ofNat 274157352447556,
    Int.negSucc 167509444327513, Int.negSucc 11795555953507, Int.ofNat 157528295326065, Int.negSucc 175706278426714, Int.ofNat 63712601451136, Int.ofNat 65060694189118, Int.negSucc 100933404791949, Int.ofNat 42974927760840,
    Int.ofNat 26421264530175, Int.negSucc 43465787334838, Int.ofNat 19730358720258, Int.ofNat 8376470528523, Int.negSucc 20153696023472, Int.ofNat 12257574182579, Int.ofNat 4692375482126, Int.negSucc 13719993591985,
    Int.ofNat 7526346965380, Int.ofNat 4876077111541, Int.negSucc 9787892811980, Int.ofNat 2360649113935, Int.ofNat 4899614906042, Int.negSucc 2676251014049, Int.negSucc 502721957676, Int.ofNat 323686524576,
    Int.negSucc 210711897893, Int.ofNat 166325647890, Int.negSucc 356219755350, Int.ofNat 604763937756, Int.ofNat 201315344771, Int.negSucc 658623624623, Int.ofNat 114334604834, Int.ofNat 146148820469,
    Int.negSucc 35398293374, Int.ofNat 51966488497, Int.negSucc 49943479328, Int.negSucc 7262541191, Int.ofNat 9787029473, Int.negSucc 2515319316, Int.ofNat 4814528149, Int.negSucc 1437941915,
    Int.ofNat 118285159, Int.negSucc 222168551, Int.negSucc 33855415, Int.ofNat 1112717, Int.ofNat 307726, Int.ofNat 1713097, Int.ofNat 220322, Int.ofNat 84926,
    Int.ofNat 7322, Int.ofNat 1151, Int.ofNat 47, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 122651141153534, Int.ofNat 252769258898698, Int.negSucc 272905782137096, Int.ofNat 303438047224690, Int.negSucc 336999792159120, Int.ofNat 364675093631661, Int.negSucc 372919181407556, Int.ofNat 347903733777999,
    Int.negSucc 278748613955130, Int.ofNat 163745035862296, Int.negSucc 18395684769169, Int.negSucc 126993673781135, Int.ofNat 229811232161116, Int.negSucc 257434556712980, Int.ofNat 195690875175848, Int.negSucc 66631991386716,
    Int.negSucc 78326440555408, Int.ofNat 167264754112436, Int.negSucc 149914274202500, Int.ofNat 43165399853991, Int.ofNat 68978314145006, Int.negSucc 100933404791949, Int.ofNat 47896446190740, Int.ofNat 21484266591236,
    Int.negSucc 46646686826546, Int.ofNat 25694170774179, Int.ofNat 4435294819922, Int.negSucc 18806183357119, Int.ofNat 16149487669784, Int.negSucc 567809660032, Int.negSucc 12490124178118, Int.ofNat 10998258254572,
    Int.negSucc 73366188664, Int.negSucc 9660152644471, Int.ofNat 6839362632343, Int.ofNat 3013553242023, Int.negSucc 4877720298488, Int.ofNat 705583292856, Int.ofNat 1387254153184, Int.negSucc 272480747763,
    Int.negSucc 805918142817, Int.negSucc 546553356459, Int.ofNat 1262231701101, Int.ofNat 200384908943, Int.negSucc 752779406659, Int.ofNat 122894658783, Int.ofNat 9892412938, Int.ofNat 18992282969,
    Int.ofNat 115647624082, Int.negSucc 73800824923, Int.negSucc 9099733143, Int.ofNat 1873112190, Int.negSucc 2881347045, Int.ofNat 8464973088, Int.negSucc 1919504851, Int.ofNat 546223699,
    Int.negSucc 465607352, Int.negSucc 70932392, Int.negSucc 10677885, Int.negSucc 1423711, Int.ofNat 3481498, Int.ofNat 491847, Int.ofNat 219923, Int.ofNat 20272,
    Int.ofNat 3371, Int.ofNat 142, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 120460777267699, Int.negSucc 237892226157728, Int.ofNat 227500852107155, Int.negSucc 208252111953350, Int.ofNat 176765132135955, Int.negSucc 130606719451928, Int.ofNat 68260916178037, Int.ofNat 7917599367160,
    Int.negSucc 90002928638493, Int.ofNat 164335719396088, Int.negSucc 211607311183126, Int.ofNat 215211289129618, Int.negSucc 165329365760224, Int.ofNat 71691276089248, Int.ofNat 39963479457643, Int.negSucc 127734710624953,
    Int.ofNat 154098580733821, Int.negSucc 104438634790921, Int.ofNat 5851306787966, Int.ofNat 77748297554609, Int.negSucc 94796083659398, Int.ofNat 42974927760840, Int.ofNat 21484266591236, Int.negSucc 47457634255695,
    Int.ofNat 30280343364539, Int.ofNat 1486356514054, Int.negSucc 17923787083148, Int.ofNat 17921368406189, Int.negSucc 5823545261475, Int.negSucc 9469027908933, Int.ofNat 13174158619502, Int.negSucc 4908100825276,
    Int.negSucc 6676310527712, Int.ofNat 9484562992213, Int.negSucc 1587259591307, Int.negSucc 5004374442587, Int.ofNat 3489188825996, Int.ofNat 1048868930188, Int.negSucc 1068969560140, Int.negSucc 913487591116,
    Int.negSucc 361451832676, Int.ofNat 1276064588529, Int.ofNat 35033621765, Int.negSucc 426171977841, Int.ofNat 162570219691, Int.negSucc 285761846153, Int.ofNat 64642164228, Int.ofNat 195651259728,
    Int.negSucc 77928467825, Int.negSucc 4042529032, Int.negSucc 16646946999, Int.negSucc 4580100129, Int.ofNat 12575893699, Int.negSucc 2116064066, Int.ofNat 1588370991, Int.negSucc 856382915,
    Int.negSucc 124169019, Int.negSucc 46581739, Int.negSucc 7490053, Int.ofNat 6392487, Int.ofNat 1010098, Int.ofNat 536791, Int.ofNat 52989, Int.ofNat 9304,
    Int.ofNat 402, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 26329605818679, Int.negSucc 55906896950924, Int.ofNat 67955531213253, Int.negSucc 85535805887845, Int.ofNat 109461214724056, Int.negSucc 134444299774760, Int.ofNat 158090707398950, Int.negSucc 172106042047744,
    Int.ofNat 170953481128039, Int.negSucc 147021719529542, Int.ofNat 98618125617948, Int.negSucc 30230696987796, Int.negSucc 45268792832926, Int.ofNat 105775861749401, Int.negSucc 131937531568911, Int.ofNat 108375163903424,
    Int.negSucc 44838331543985, Int.negSucc 33305087108426, Int.ofNat 82880139350122, Int.negSucc 78670914898081, Int.ofNat 28988938882171, Int.ofNat 26421264530175, Int.negSucc 46646686826546, Int.ofNat 30280343364539,
    Int.ofNat 257970994464, Int.negSucc 18653629237693, Int.ofNat 18973959186041, Int.negSucc 8498569953471, Int.negSucc 6349766446209, Int.ofNat 14499334797294, Int.negSucc 8993413413981, Int.negSucc 3729509177232,
    Int.ofNat 10271360930155, Int.negSucc 6113238355461, Int.negSucc 2961977397080, Int.ofNat 6349505059108, Int.negSucc 1010370365881, Int.negSucc 2127866514742, Int.ofNat 199512048183, Int.ofNat 144773296638,
    Int.ofNat 453074360479, Int.negSucc 324134686894, Int.ofNat 330054533803, Int.ofNat 268602158996, Int.negSucc 679383201458, Int.ofNat 72842541546, Int.ofNat 250598965879, Int.negSucc 50776324205,
    Int.ofNat 19961016967, Int.negSucc 45036029433, Int.negSucc 9347015848, Int.ofNat 15052040348, Int.negSucc 1791484940, Int.ofNat 3696802856, Int.negSucc 1382973990, Int.negSucc 169929395,
    Int.negSucc 133010441, Int.negSucc 23851406, Int.ofNat 10329135, Int.ofNat 1889907, Int.ofNat 1236815, Int.ofNat 130970, Int.ofNat 24242, Int.ofNat 1074,
    Int.ofNat 31, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65027958691903, Int.ofNat 129219443663720, Int.negSucc 128046055135900, Int.ofNat 123793356133073, Int.negSucc 116685831185535, Int.ofNat 102814845387562, Int.negSucc 82386052913899, Int.ofNat 52018537866893,
    Int.negSucc 14749961083886, Int.negSucc 28558561964152, Int.ofNat 68691142917063, Int.negSucc 98723805672290, Int.ofNat 106683751714171, Int.negSucc 88312549269494, Int.ofNat 44419426007395, Int.ofNat 11624009414926,
    Int.negSucc 58421795783954, Int.ofNat 75869794706643, Int.negSucc 54636463598240, Int.ofNat 9675202226671, Int.ofNat 31314531654510, Int.negSucc 43465787334838, Int.ofNat 25694170774179, Int.ofNat 1486356514054,
    Int.negSucc 18653629237693, Int.ofNat 19453705177968, Int.negSucc 8549886205405, Int.negSucc 4588609933589, Int.ofNat 13888944524896, Int.negSucc 11656873675365, Int.negSucc 1408916560119, Int.ofNat 10006563183087,
    Int.negSucc 8464107411384, Int.negSucc 139683063958, Int.ofNat 7209971054271, Int.negSucc 3666129621194, Int.negSucc 2162392223237, Int.ofNat 1833657523095, Int.ofNat 366381899679, Int.negSucc 757449245088,
    Int.negSucc 642796622796, Int.ofNat 1204052982670, Int.ofNat 373740390845, Int.negSucc 989579085894, Int.ofNat 55792246536, Int.ofNat 210228643093, Int.ofNat 145364705, Int.ofNat 77878690071,
    Int.negSucc 75058320439, Int.negSucc 18397483880, Int.ofNat 12195326495, Int.negSucc 1024556172, Int.ofNat 7335014857, Int.negSucc 1931077975, Int.negSucc 130176676, Int.negSucc 310944275,
    Int.negSucc 61564166, Int.ofNat 13771766, Int.ofNat 3161524, Int.ofNat 2693916, Int.ofNat 306523, Int.ofNat 59713, Int.ofNat 2707, Int.ofNat 81,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3772555557938, Int.negSucc 5660340753262, Int.ofNat 129437080164, Int.ofNat 9132727031863, Int.negSucc 21654477435384, Int.ofNat 37054591583419, Int.negSucc 53560573937170, Int.ofNat 69451428773729,
    Int.negSucc 80849955843980, Int.ofNat 84759124917541, Int.negSucc 76794983652397, Int.ofNat 56116141187449, Int.negSucc 23578675327099, Int.negSucc 13963226148244, Int.ofNat 46520608938983, Int.negSucc 63026872415492,
    Int.ofNat 55545707974320, Int.negSucc 27738422129435, Int.negSucc 9056794649837, Int.ofNat 34422499908168, Int.negSucc 37437298069715, Int.ofNat 19730358720258, Int.ofNat 4435294819922, Int.negSucc 17923787083148,
    Int.ofNat 18973959186041, Int.negSucc 8549886205405, Int.negSucc 4143651498148, Int.ofNat 12278125167177, Int.negSucc 12660716215652, Int.ofNat 1311523517109, Int.ofNat 9059450634729, Int.negSucc 9419179218575,
    Int.ofNat 2344606049650, Int.ofNat 5761063512459, Int.negSucc 5554952806812, Int.negSucc 345040139112, Int.ofNat 2808926262097, Int.negSucc 419235350609, Int.negSucc 1505163457200, Int.negSucc 502136012640,
    Int.ofNat 1679013252828, Int.ofNat 295704955570, Int.negSucc 975678840342, Int.ofNat 83748586724, Int.ofNat 2325735466, Int.ofNat 41927607195, Int.ofNat 178669643584, Int.negSucc 90778284388,
    Int.negSucc 30182823632, Int.negSucc 518862629, Int.negSucc 660551994, Int.ofNat 12669534642, Int.negSucc 2227312730, Int.ofNat 175486095, Int.negSucc 632912092, Int.negSucc 138741891,
    Int.ofNat 11952077, Int.ofNat 4537054, Int.ofNat 5554200, Int.ofNat 680161, Int.ofNat 139231, Int.ofNat 6455, Int.ofNat 197, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31645670650641, Int.negSucc 63588081264829, Int.ofNat 64263826070746, Int.negSucc 65000569668349, Int.ofNat 64806288399576, Int.negSucc 63096856421726, Int.ofNat 58000241577443, Int.negSucc 49342023501256,
    Int.ofNat 35000051383501, Int.negSucc 16844197855134, Int.negSucc 5780614781174, Int.ofNat 27060195823867, Int.negSucc 45154877513164, Int.ofNat 51886019262671, Int.negSucc 46698774203208, Int.ofNat 27267514409511,
    Int.negSucc 1078064069111, Int.negSucc 22934032836187, Int.ofNat 35151534900521, Int.negSucc 29161276137371, Int.ofNat 12214748110226, Int.ofNat 8376470528523, Int.negSucc 18806183357119, Int.ofNat 17921368406189,
    Int.negSucc 8498569953471, Int.negSucc 4588609933589, Int.ofNat 12278125167177, Int.negSucc 12790227809703, Int.ofNat 3705671564118, Int.ofNat 7816379362908, Int.negSucc 10708858931045, Int.ofNat 4374758047214,
    Int.ofNat 3869839807581, Int.negSucc 6363577920566, Int.ofNat 2540597673657, Int.ofNat 2547037687138, Int.negSucc 2215977653763, Int.negSucc 1197864982356, Int.ofNat 309660394079, Int.ofNat 1365335228265,
    Int.negSucc 124199993459, Int.negSucc 479410295926, Int.ofNat 242529305369, Int.negSucc 398227481917, Int.ofNat 31079849542, Int.ofNat 312116234450, Int.negSucc 74862313147, Int.negSucc 37656717325,
    Int.negSucc 26167800319, Int.negSucc 2732605052, Int.ofNat 19053293077, Int.negSucc 1823296940, Int.ofNat 1087990583, Int.negSucc 1148919172, Int.negSucc 281471633, Int.negSucc 6099395,
    Int.ofNat 4958201, Int.ofNat 10853436, Int.ofNat 1432571, Int.ofNat 307658, Int.ofNat 14583, Int.ofNat 453, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11086468201784, Int.ofNat 20596748022228, Int.negSucc 18939156367355, Int.ofNat 14014887991332, Int.negSucc 8804413020679, Int.ofNat 301938743899, Int.ofNat 8336174204941, Int.negSucc 19263590545757,
    Int.ofNat 28830205711683, Int.negSucc 37582873576488, Int.ofNat 41746879280907, Int.negSucc 40529776427434, Int.ofNat 32279427410208, Int.negSucc 17169780812181, Int.negSucc 957936134966, Int.ofNat 19090405825881,
    Int.negSucc 29169403002797, Int.ofNat 29802705645864, Int.negSucc 18397659601614, Int.ofNat 1828118679854, Int.ofNat 13238659929242, Int.negSucc 20153696023472, Int.ofNat 16149487669784, Int.negSucc 5823545261475,
    Int.negSucc 6349766446209, Int.ofNat 13888944524896, Int.negSucc 12660716215652, Int.ofNat 3705671564118, Int.ofNat 7209940700794, Int.negSucc 12108901426664, Int.ofNat 5961991450605, Int.ofNat 3278397102164,
    Int.negSucc 6715864923164, Int.ofNat 4673501766521, Int.ofNat 1521124293423, Int.negSucc 4014398248837, Int.ofNat 249259975, Int.ofNat 1423797819437, Int.ofNat 316057745083, Int.negSucc 802500896320,
    Int.ofNat 433810023999, Int.ofNat 537209615774, Int.negSucc 923489888479, Int.negSucc 49022001818, Int.ofNat 438218470510, Int.negSucc 21637690418, Int.negSucc 26631871587, Int.negSucc 62804840849,
    Int.negSucc 10538010479, Int.ofNat 24398882712, Int.negSucc 169525613, Int.ofNat 3158492145, Int.negSucc 1877155043, Int.negSucc 522164467, Int.negSucc 61502204, Int.ofNat 1869118,
    Int.ofNat 20125764, Int.ofNat 2867019, Int.ofNat 644959, Int.ofNat 31251, Int.ofNat 988, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13233856738973, Int.ofNat 26957759749118, Int.negSucc 27882214361796, Int.ofNat 29590368233960, Int.negSucc 31184356332455, Int.ofNat 32890432041753, Int.negSucc 33305561774291, Int.ofNat 32634102525709,
    Int.negSucc 29117439224055, Int.ofNat 23341008804673, Int.negSucc 14031942763821, Int.ofNat 2961227425725, Int.ofNat 9351778922424, Int.negSucc 19702148373090, Int.ofNat 25821599072917, Int.negSucc 25393890410438,
    Int.ofNat 17668460615858, Int.negSucc 5192337822474, Int.negSucc 8364489268826, Int.ofNat 17460668434417, Int.negSucc 18559792474431, Int.ofNat 12257574182579, Int.negSucc 567809660032, Int.negSucc 9469027908933,
    Int.ofNat 14499334797294, Int.negSucc 11656873675365, Int.ofNat 1311523517109, Int.ofNat 7816379362908, Int.negSucc 12108901426664, Int.ofNat 6611462845484, Int.ofNat 3652619695860, Int.negSucc 7076209000061,
    Int.ofNat 5090556388894, Int.ofNat 625382626842, Int.negSucc 4614143515461, Int.ofNat 1330337660380, Int.ofNat 2013730399339, Int.negSucc 958874777410, Int.negSucc 1330770238584, Int.ofNat 1449875325948,
    Int.ofNat 813597365007, Int.negSucc 1406346821522, Int.negSucc 148291773025, Int.ofNat 488466333239, Int.ofNat 48506229524, Int.ofNat 22876021589, Int.negSucc 99920578627, Int.negSucc 28068885175,
    Int.ofNat 24701038424, Int.ofNat 3192243442, Int.ofNat 7158674360, Int.negSucc 2760818980, Int.negSucc 893901439, Int.negSucc 189706351, Int.negSucc 9750514, Int.ofNat 35456661,
    Int.ofNat 5457152, Int.ofNat 1283917, Int.ofNat 63580, Int.ofNat 2045, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10221435932744, Int.negSucc 20423777609390, Int.ofNat 19233666662842, Int.negSucc 17905817725044, Int.ofNat 15121049585819, Int.negSucc 12001052818749, Int.ofNat 7097248210728, Int.negSucc 1912797123351,
    Int.negSucc 4857259027069, Int.ofNat 11025948350930, Int.negSucc 17354486718041, Int.ofNat 21118217109033, Int.negSucc 22490397436932, Int.ofNat 19570587215841, Int.negSucc 12747973212328, Int.ofNat 3327671475566,
    Int.ofNat 7445911062887, Int.negSucc 14606444157422, Int.ofNat 18098850478934, Int.negSucc 13733133581331, Int.ofNat 5694173264076, Int.ofNat 4692375482126, Int.negSucc 12490124178118, Int.ofNat 13174158619502,
    Int.negSucc 8993413413981, Int.negSucc 1408916560119, Int.ofNat 9059450634729, Int.negSucc 10708858931045, Int.ofNat 5961991450605, Int.ofNat 3652619695860, Int.negSucc 7269424666755, Int.ofNat 4623563685969,
    Int.ofNat 263702488717, Int.negSucc 3854870876699, Int.ofNat 2122409469088, Int.ofNat 1477268709140, Int.negSucc 1843838537133, Int.negSucc 1197567545422, Int.ofNat 2154314402909, Int.ofNat 792028860196,
    Int.negSucc 1636951032916, Int.negSucc 143150994053, Int.ofNat 384833480283, Int.ofNat 83702232459, Int.ofNat 131352128741, Int.negSucc 117290522338, Int.negSucc 58749312809, Int.ofNat 14089348395,
    Int.ofNat 8348921394, Int.ofNat 14016667245, Int.negSucc 3622301818, Int.negSucc 1420423504, Int.negSucc 443265308, Int.negSucc 38383772, Int.ofNat 59418672, Int.ofNat 9887706,
    Int.ofNat 2429165, Int.ofNat 122921, Int.ofNat 4023, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4354492984130, Int.negSucc 9318396330267, Int.ofNat 9887183903395, Int.negSucc 11535802536265, Int.ofNat 13101380464758, Int.negSucc 15252376208792, Int.ofNat 17135716702699, Int.negSucc 18599499921998,
    Int.ofNat 19402856304501, Int.negSucc 18316416831900, Int.ofNat 16244863510487, Int.negSucc 11045801807610, Int.ofNat 5482704189444, Int.ofNat 2780369068301, Int.negSucc 8984648941957, Int.ofNat 14993878139993,
    Int.negSucc 15958006195995, Int.ofNat 13606967029373, Int.negSucc 6908971642008, Int.negSucc 2125664010094, Int.ofNat 9078471120754, Int.negSucc 13719993591985, Int.ofNat 10998258254572, Int.negSucc 4908100825276,
    Int.negSucc 3729509177232, Int.ofNat 10006563183087, Int.negSucc 9419179218575, Int.ofNat 4374758047214, Int.ofNat 3278397102164, Int.negSucc 7076209000061, Int.ofNat 4623563685969, Int.ofNat 213914053621,
    Int.negSucc 2857976013608, Int.ofNat 2315116245361, Int.ofNat 90685530868, Int.negSucc 2069303487810, Int.negSucc 215299812796, Int.ofNat 2282870849651, Int.ofNat 239963765851, Int.negSucc 1466482701610,
    Int.ofNat 112212474319, Int.ofNat 73007700331, Int.ofNat 13746245912, Int.ofNat 311618878674, Int.negSucc 88534285110, Int.negSucc 103858272777, Int.negSucc 14238054235, Int.ofNat 14759774954,
    Int.ofNat 24655612706, Int.negSucc 4137076892, Int.negSucc 2103580089, Int.negSucc 890797503, Int.negSucc 96570824, Int.ofNat 94831751, Int.ofNat 17066973, Int.ofNat 4371475,
    Int.ofNat 226017, Int.ofNat 7527, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 7749915664764, Int.ofNat 16100358379798, Int.negSucc 15136129530137, Int.ofNat 15307546742370, Int.negSucc 13682396376257, Int.ofNat 13011831856483, Int.negSucc 10196224307502, Int.ofNat 8127392541774,
    Int.negSucc 3760312052940, Int.ofNat 148417615991, Int.ofNat 5184419857255, Int.negSucc 9211504613904, Int.ofNat 13227210659174, Int.negSucc 14928485635961, Int.ofNat 14296225446418, Int.negSucc 11083933516112,
    Int.ofNat 4758770786060, Int.ofNat 1894736499848, Int.negSucc 8996236311260, Int.ofNat 12351641452650, Int.negSucc 12277037587854, Int.ofNat 7526346965380, Int.negSucc 73366188664, Int.negSucc 6676310527712,
    Int.ofNat 10271360930155, Int.negSucc 8464107411384, Int.ofNat 2344606049650, Int.ofNat 3869839807581, Int.negSucc 6715864923164, Int.ofNat 5090556388894, Int.ofNat 263702488717, Int.negSucc 2857976013608,
    Int.ofNat 2299242111965, Int.negSucc 1084916092494, Int.negSucc 1875149699391, Int.ofNat 1206253119037, Int.ofNat 1903867142347, Int.negSucc 816130493042, Int.negSucc 904368757330, Int.ofNat 690482961799,
    Int.negSucc 443845971411, Int.negSucc 217601069190, Int.ofNat 560951254774, Int.ofNat 9965105443, Int.negSucc 161370409781, Int.negSucc 66108674402, Int.ofNat 21188936749, Int.ofNat 39742618080,
    Int.negSucc 3855295423, Int.negSucc 2912617992, Int.negSucc 1609608597, Int.negSucc 200476696, Int.ofNat 144321362, Int.ofNat 28083618, Int.ofNat 7487773, Int.ofNat 395530,
    Int.ofNat 13408, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 973871088124, Int.ofNat 2320061250230, Int.negSucc 2797802295448, Int.ofNat 3970684438452, Int.negSucc 5264338622335, Int.ofNat 7059125031244, Int.negSucc 8914626309082, Int.ofNat 10821813241711,
    Int.negSucc 12513043398630, Int.ofNat 13487074404352, Int.negSucc 13706887625181, Int.ofNat 12351407797971, Int.negSucc 9762578536039, Int.ofNat 5411790083057, Int.negSucc 197101239445, Int.negSucc 5352691802103,
    Int.ofNat 9999333835926, Int.negSucc 12284811036172, Int.ofNat 11681081607418, Int.negSucc 7651224054883, Int.ofNat 1357999941121, Int.ofNat 4876077111541, Int.negSucc 9660152644471, Int.ofNat 9484562992213,
    Int.negSucc 6113238355461, Int.negSucc 139683063958, Int.ofNat 5761063512459, Int.negSucc 6363577920566, Int.ofNat 4673501766521, Int.ofNat 625382626842, Int.negSucc 3854870876699, Int.ofNat 2315116245361,
    Int.negSucc 1084916092494, Int.negSucc 1732778844439, Int.ofNat 2247080082898, Int.ofNat 1385797624637, Int.negSucc 2012974134645, Int.negSucc 145873712231, Int.ofNat 1508690885718, Int.negSucc 1088617851625,
    Int.negSucc 614254750472, Int.ofNat 857239681745, Int.ofNat 187129998014, Int.negSucc 225922825181, Int.negSucc 143860670452, Int.ofNat 25961706977, Int.ofNat 59397627491, Int.negSucc 2291617163,
    Int.negSucc 3781211342, Int.negSucc 2670505903, Int.negSucc 367809660, Int.ofNat 209707569, Int.ofNat 44081677, Int.ofNat 12215244, Int.ofNat 659218, Int.ofNat 22753,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6058569286969, Int.negSucc 11951625553773, Int.ofNat 12099153075524, Int.negSucc 11824352853382, Int.ofNat 11797238514278, Int.negSucc 11080066876048, Int.ofNat 10498560850068, Int.negSucc 8836573737521,
    Int.ofNat 7233890242952, Int.negSucc 4229011214697, Int.ofNat 1436720056198, Int.ofNat 2621422653522, Int.negSucc 5856738056841, Int.ofNat 9353110578469, Int.negSucc 11077196140031, Int.ofNat 11348223649705,
    Int.negSucc 9538725134205, Int.ofNat 5159305703332, Int.negSucc 501326845565, Int.negSucc 5577921441443, Int.ofNat 8393009336746, Int.negSucc 9787892811980, Int.ofNat 6839362632343, Int.negSucc 1587259591307,
    Int.negSucc 2961977397080, Int.ofNat 7209971054271, Int.negSucc 5554952806812, Int.ofNat 2540597673657, Int.ofNat 1521124293423, Int.negSucc 4614143515461, Int.ofNat 2122409469088, Int.ofNat 90685530868,
    Int.negSucc 1875149699391, Int.ofNat 2247080082898, Int.ofNat 1151703932359, Int.negSucc 2810369428931, Int.ofNat 499835083551, Int.ofNat 2324813984579, Int.negSucc 1723067615225, Int.negSucc 1105855653438,
    Int.ofNat 1161486493619, Int.ofNat 427415923494, Int.negSucc 290105000668, Int.negSucc 244050988962, Int.ofNat 27542989337, Int.ofNat 82947410756, Int.ofNat 920247691, Int.negSucc 4616992164,
    Int.negSucc 4115781432, Int.negSucc 613796451, Int.ofNat 291332294, Int.ofNat 66041227, Int.ofNat 18989694, Int.ofNat 1046993, Int.ofNat 36807, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 598760645612, Int.ofNat 1708554304157, Int.negSucc 634166388806, Int.ofNat 548986077661, Int.ofNat 1062092185006, Int.negSucc 1771883085379, Int.ofNat 3798501475903, Int.negSucc 5035158278565,
    Int.ofNat 7069097323370, Int.negSucc 8413346301162, Int.ofNat 9584587526766, Int.negSucc 10192008187788, Int.ofNat 9310537251311, Int.negSucc 8241715672979, Int.ofNat 4648173362127, Int.negSucc 1865490855563,
    Int.negSucc 3152116800115, Int.ofNat 5789985541107, Int.negSucc 8600347443826, Int.ofNat 8264956481884, Int.negSucc 5798951388790, Int.ofNat 2360649113935, Int.ofNat 3013553242023, Int.negSucc 5004374442587,
    Int.ofNat 6349505059108, Int.negSucc 3666129621194, Int.negSucc 345040139112, Int.ofNat 2547037687138, Int.negSucc 4014398248837, Int.ofNat 1330337660380, Int.ofNat 1477268709140, Int.negSucc 2069303487810,
    Int.ofNat 1206253119037, Int.ofNat 1385797624637, Int.negSucc 2810369428931, Int.ofNat 752553600080, Int.ofNat 2836921311448, Int.negSucc 2188541057053, Int.negSucc 1560855632508, Int.ofNat 1426121627879,
    Int.ofNat 689026089920, Int.negSucc 346519118395, Int.negSucc 356438454926, Int.ofNat 25240701799, Int.ofNat 108819911147, Int.ofNat 5846746622, Int.negSucc 5323887711, Int.negSucc 5934702061,
    Int.negSucc 945614379, Int.ofNat 387491376, Int.ofNat 94479961, Int.ofNat 28145836, Int.ofNat 1585447, Int.ofNat 56788, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4019312089331, Int.ofNat 7765796030861, Int.negSucc 8193290888148, Int.ofNat 7965330507770, Int.negSucc 8510366662335, Int.ofNat 8074798160234, Int.negSucc 8537211110183, Int.ofNat 7516405499812,
    Int.negSucc 7545682355907, Int.ofNat 5553450687396, Int.negSucc 4788596546993, Int.ofNat 1749444504346, Int.negSucc 168384888648, Int.negSucc 3199407584716, Int.ofNat 4863365903509, Int.negSucc 6852453395528,
    Int.ofNat 7207629483512, Int.negSucc 6057639739600, Int.ofNat 4311116650390, Int.negSucc 417455024273, Int.negSucc 1939528557164, Int.ofNat 4899614906042, Int.negSucc 4877720298488, Int.ofNat 3489188825996,
    Int.negSucc 1010370365881, Int.negSucc 2162392223237, Int.ofNat 2808926262097, Int.negSucc 2215977653763, Int.ofNat 249259975, Int.ofNat 2013730399339, Int.negSucc 1843838537133, Int.negSucc 215299812796,
    Int.ofNat 1903867142347, Int.negSucc 2012974134645, Int.ofNat 499835083551, Int.ofNat 2836921311448, Int.negSucc 2359562499773, Int.negSucc 1835245286731, Int.ofNat 1606226963002, Int.ofNat 913268969253,
    Int.negSucc 389574159371, Int.negSucc 465053809910, Int.ofNat 19694849494, Int.ofNat 134647681098, Int.ofNat 12115979537, Int.negSucc 5831099467, Int.negSucc 8043898046, Int.negSucc 1356575853,
    Int.ofNat 494151282, Int.ofNat 129128077, Int.ofNat 39790416, Int.ofNat 2290090, Int.ofNat 83604, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1623541579197, Int.negSucc 3859447237332, Int.ofNat 2957454195554, Int.negSucc 3255923212583, Int.ofNat 2047301057183, Int.negSucc 1965163109879, Int.ofNat 448145513370, Int.ofNat 64132457708,
    Int.negSucc 1764199332498, Int.ofNat 2614996934495, Int.negSucc 4109834732214, Int.ofNat 4928684512249, Int.negSucc 5536019015878, Int.ofNat 5692363443764, Int.negSucc 4745373008530, Int.ofNat 3760741736444,
    Int.negSucc 1363786074277, Int.negSucc 343806340798, Int.ofNat 2680021986828, Int.negSucc 3578371279797, Int.ofNat 3771774485777, Int.negSucc 2676251014049, Int.ofNat 705583292856, Int.ofNat 1048868930188,
    Int.negSucc 2127866514742, Int.ofNat 1833657523095, Int.negSucc 419235350609, Int.negSucc 1197864982356, Int.ofNat 1423797819437, Int.negSucc 958874777410, Int.negSucc 1197567545422, Int.ofNat 2282870849651,
    Int.negSucc 816130493042, Int.negSucc 145873712231, Int.ofNat 2324813984579, Int.negSucc 2188541057053, Int.negSucc 1835245286731, Int.ofNat 1670064906729, Int.ofNat 1042999978424, Int.negSucc 416156331234,
    Int.negSucc 551464411327, Int.ofNat 12839035730, Int.ofNat 157591394510, Int.ofNat 18895601370, Int.negSucc 6117272951, Int.negSucc 10281155444, Int.negSucc 1822086622, Int.ofNat 605080403,
    Int.ofNat 168663568, Int.ofNat 53675230, Int.ofNat 3156610, Int.ofNat 117498, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1400009057863, Int.negSucc 2950475594277, Int.ofNat 2971903569716, Int.negSucc 3259891532135, Int.ofNat 3429164287671, Int.negSucc 3758952863980, Int.ofNat 3976778223280, Int.negSucc 4177417256924,
    Int.ofNat 4252065849230, Int.negSucc 4089717066993, Int.ofNat 3772047490696, Int.negSucc 3047720813430, Int.ofNat 2186291816855, Int.negSucc 949107409958, Int.negSucc 241634322978, Int.ofNat 1488794375629,
    Int.negSucc 2284137945111, Int.ofNat 2743589569866, Int.negSucc 2337711279775, Int.ofNat 1708589315785, Int.negSucc 270606065529, Int.negSucc 502721957676, Int.ofNat 1387254153184, Int.negSucc 1068969560140,
    Int.ofNat 199512048183, Int.ofNat 366381899679, Int.negSucc 1505163457200, Int.ofNat 309660394079, Int.ofNat 316057745083, Int.negSucc 1330770238584, Int.ofNat 2154314402909, Int.ofNat 239963765851,
    Int.negSucc 904368757330, Int.ofNat 1508690885718, Int.negSucc 1723067615225, Int.negSucc 1560855632508, Int.ofNat 1606226963002, Int.ofNat 1042999978424, Int.negSucc 425093716067, Int.negSucc 599428015896,
    Int.ofNat 7246555071, Int.ofNat 174825819747, Int.ofNat 25030395415, Int.negSucc 6217916484, Int.negSucc 12419020511, Int.negSucc 2299501819, Int.ofNat 712422092, Int.ofNat 210610467,
    Int.ofNat 69109794, Int.ofNat 4153435, Int.ofNat 157695, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1492208906898, Int.ofNat 2672200014263, Int.negSucc 2921448623738, Int.ofNat 2536045881502, Int.negSucc 2693781595341, Int.ofNat 2196702800753, Int.negSucc 2202128975279, Int.ofNat 1558550998576,
    Int.negSucc 1347623430322, Int.ofNat 588252754019, Int.negSucc 150248968678, Int.negSucc 549380542836, Int.ofNat 1109590095116, Int.negSucc 1404651426521, Int.ofNat 1871788980923, Int.negSucc 1413600772958,
    Int.ofNat 1616352512035, Int.negSucc 463558500635, Int.ofNat 495021450435, Int.ofNat 555839148692, Int.negSucc 429716933800, Int.ofNat 323686524576, Int.negSucc 272480747763, Int.negSucc 913487591116,
    Int.ofNat 144773296638, Int.negSucc 757449245088, Int.negSucc 502136012640, Int.ofNat 1365335228265, Int.negSucc 802500896320, Int.ofNat 1449875325948, Int.ofNat 792028860196, Int.negSucc 1466482701610,
    Int.ofNat 690482961799, Int.negSucc 1088617851625, Int.negSucc 1105855653438, Int.ofNat 1426121627879, Int.ofNat 913268969253, Int.negSucc 416156331234, Int.negSucc 599428015896, Int.ofNat 5098291926,
    Int.ofNat 184076732534, Int.ofNat 29321619464, Int.negSucc 6210081129, Int.negSucc 14199231309, Int.negSucc 2733187558, Int.ofNat 807618309, Int.ofNat 251484396, Int.ofNat 84955567,
    Int.ofNat 5218418, Int.ofNat 202173, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 192447417715, Int.negSucc 494677181963, Int.ofNat 316897980888, Int.negSucc 300220162975, Int.ofNat 120569250368, Int.ofNat 75937572501, Int.negSucc 171208490869, Int.ofNat 583399350694,
    Int.negSucc 478138092987, Int.ofNat 1098905600128, Int.negSucc 664722367041, Int.ofNat 1418981321843, Int.negSucc 593338555121, Int.ofNat 1337489247460, Int.negSucc 266564645195, Int.ofNat 824659556522,
    Int.ofNat 31590093676, Int.ofNat 171124193254, Int.negSucc 129016372898, Int.negSucc 189557893961, Int.negSucc 723303682557, Int.negSucc 210711897893, Int.negSucc 805918142817, Int.negSucc 361451832676,
    Int.ofNat 453074360479, Int.negSucc 642796622796, Int.ofNat 1679013252828, Int.negSucc 124199993459, Int.ofNat 433810023999, Int.ofNat 813597365007, Int.negSucc 1636951032916, Int.ofNat 112212474319,
    Int.negSucc 443845971411, Int.negSucc 614254750472, Int.ofNat 1161486493619, Int.ofNat 689026089920, Int.negSucc 389574159371, Int.negSucc 551464411327, Int.ofNat 7246555071, Int.ofNat 184076732534,
    Int.ofNat 30864299421, Int.negSucc 6178710321, Int.negSucc 15381823159, Int.negSucc 3064454874, Int.ofNat 882505286, Int.ofNat 287213875, Int.ofNat 99729767, Int.ofNat 6262102,
    Int.ofNat 247662, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 464509593120, Int.negSucc 47674167441, Int.ofNat 967691756011, Int.negSucc 81670525423, Int.ofNat 1067795759430, Int.negSucc 137519129150, Int.ofNat 1180949546007, Int.negSucc 195332442097,
    Int.ofNat 1229907816851, Int.negSucc 241010686221, Int.ofNat 1130053918178, Int.negSucc 289803044943, Int.ofNat 837949847172, Int.negSucc 399193242134, Int.ofNat 406561292529, Int.negSucc 618521469301,
    Int.negSucc 17485896134, Int.negSucc 841456069045, Int.negSucc 306494298933, Int.negSucc 695292029536, Int.negSucc 472024941664, Int.ofNat 166325647890, Int.negSucc 546553356459, Int.ofNat 1276064588529,
    Int.negSucc 324134686894, Int.ofNat 1204052982670, Int.ofNat 295704955570, Int.negSucc 479410295926, Int.ofNat 537209615774, Int.negSucc 1406346821522, Int.negSucc 143150994053, Int.ofNat 73007700331,
    Int.negSucc 217601069190, Int.ofNat 857239681745, Int.ofNat 427415923494, Int.negSucc 346519118395, Int.negSucc 465053809910, Int.ofNat 12839035730, Int.ofNat 174825819747, Int.ofNat 29321619464,
    Int.negSucc 6178710321, Int.negSucc 15796548907, Int.negSucc 3244123559, Int.ofNat 930376547, Int.ofNat 313784032, Int.ofNat 111817847, Int.ofNat 7178507, Int.ofNat 289946,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 177797795444, Int.ofNat 1090898178613, Int.negSucc 380027357742, Int.ofNat 1067867883745, Int.negSucc 451878937827, Int.ofNat 1003798622433, Int.negSucc 566266129340, Int.ofNat 870154937070,
    Int.negSucc 712239094126, Int.ofNat 644015617285, Int.negSucc 864771037800, Int.ofNat 330229784456, Int.negSucc 967088395522, Int.negSucc 23043886414, Int.negSucc 908883024757, Int.negSucc 334402759159,
    Int.negSucc 539679818166, Int.negSucc 525896072319, Int.ofNat 203912828204, Int.negSucc 546755596696, Int.ofNat 1043012556168, Int.negSucc 356219755350, Int.ofNat 1262231701101, Int.ofNat 35033621765,
    Int.ofNat 330054533803, Int.ofNat 373740390845, Int.negSucc 975678840342, Int.ofNat 242529305369, Int.negSucc 923489888479, Int.negSucc 148291773025, Int.ofNat 384833480283, Int.ofNat 13746245912,
    Int.ofNat 560951254774, Int.ofNat 187129998014, Int.negSucc 290105000668, Int.negSucc 356438454926, Int.ofNat 19694849494, Int.ofNat 157591394510, Int.ofNat 25030395415, Int.negSucc 6210081129,
    Int.negSucc 15381823159, Int.negSucc 3244123559, Int.ofNat 946842165, Int.ofNat 327968643, Int.ofNat 119757407, Int.ofNat 7862174, Int.ofNat 324463, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 256644859634, Int.negSucc 1073808375284, Int.ofNat 484055563786, Int.negSucc 1087592646612, Int.ofNat 395068515656, Int.negSucc 1098371537863, Int.ofNat 245443748464, Int.negSucc 1071170230813,
    Int.ofNat 42676387984, Int.negSucc 952826423363, Int.negSucc 187846579704, Int.negSucc 680469319883, Int.negSucc 398508000875, Int.negSucc 211145121202, Int.negSucc 527515325705, Int.ofNat 415247509154,
    Int.negSucc 520155843178, Int.ofNat 995655174929, Int.negSucc 355166522480, Int.ofNat 1159560000700, Int.negSucc 71899674836, Int.ofNat 604763937756, Int.ofNat 200384908943, Int.negSucc 426171977841,
    Int.ofNat 268602158996, Int.negSucc 989579085894, Int.ofNat 83748586724, Int.negSucc 398227481917, Int.negSucc 49022001818, Int.ofNat 488466333239, Int.ofNat 83702232459, Int.ofNat 311618878674,
    Int.ofNat 9965105443, Int.negSucc 225922825181, Int.negSucc 244050988962, Int.ofNat 25240701799, Int.ofNat 134647681098, Int.ofNat 18895601370, Int.negSucc 6217916484, Int.negSucc 14199231309,
    Int.negSucc 3064454874, Int.ofNat 930376547, Int.ofNat 327968643, Int.ofNat 122526318, Int.ofNat 8227857, Int.ofNat 347100, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 355374820322, Int.negSucc 166170507145, Int.negSucc 676389191291, Int.negSucc 207613139445, Int.negSucc 567752018768, Int.negSucc 282974375418, Int.negSucc 371323428819, Int.negSucc 375415991597,
    Int.negSucc 76141129084, Int.negSucc 457371895003, Int.ofNat 306364507167, Int.negSucc 493264861939, Int.ofNat 714656649750, Int.negSucc 449760422392, Int.ofNat 1015037197054, Int.negSucc 313305575914,
    Int.ofNat 1020165783601, Int.negSucc 108570143495, Int.ofNat 595463245324, Int.ofNat 94322005866, Int.negSucc 149798979159, Int.ofNat 201315344771, Int.negSucc 752779406659, Int.ofNat 162570219691,
    Int.negSucc 679383201458, Int.ofNat 55792246536, Int.ofNat 2325735466, Int.ofNat 31079849542, Int.ofNat 438218470510, Int.ofNat 48506229524, Int.ofNat 131352128741, Int.negSucc 88534285110,
    Int.negSucc 161370409781, Int.negSucc 143860670452, Int.ofNat 27542989337, Int.ofNat 108819911147, Int.ofNat 12115979537, Int.negSucc 6117272951, Int.negSucc 12419020511, Int.negSucc 2733187558,
    Int.ofNat 882505286, Int.ofNat 313784032, Int.ofNat 119757407, Int.ofNat 8227857, Int.ofNat 354989, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 212186043143, Int.ofNat 438051396281, Int.negSucc 427682346798, Int.ofNat 505752550390, Int.negSucc 433905080045, Int.ofNat 630200053693, Int.negSucc 432461436851, Int.ofNat 784261367516,
    Int.negSucc 408081080745, Int.ofNat 917201131646, Int.negSucc 345775634223, Int.ofNat 952699250448, Int.negSucc 238991722536, Int.ofNat 805527500441, Int.negSucc 98657236775, Int.ofNat 430291363027,
    Int.ofNat 42866595971, Int.negSucc 103574924140, Int.ofNat 140792064848, Int.negSucc 566310413894, Int.ofNat 163485670753, Int.negSucc 658623624623, Int.ofNat 122894658783, Int.negSucc 285761846153,
    Int.ofNat 72842541546, Int.ofNat 210228643093, Int.ofNat 41927607195, Int.ofNat 312116234450, Int.negSucc 21637690418, Int.ofNat 22876021589, Int.negSucc 117290522338, Int.negSucc 103858272777,
    Int.negSucc 66108674402, Int.ofNat 25961706977, Int.ofNat 82947410756, Int.ofNat 5846746622, Int.negSucc 5831099467, Int.negSucc 10281155444, Int.negSucc 2299501819, Int.ofNat 807618309,
    Int.ofNat 287213875, Int.ofNat 111817847, Int.ofNat 7862174, Int.ofNat 347100, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 424638221924, Int.negSucc 315132230135, Int.ofNat 846886776167, Int.negSucc 300954138153, Int.ofNat 832282393386, Int.negSucc 269981586677, Int.ofNat 784136424850, Int.negSucc 218685130912,
    Int.ofNat 671645044149, Int.negSucc 145844662394, Int.ofNat 466106041776, Int.negSucc 56421586853, Int.ofNat 162762587223, Int.ofNat 36012797550, Int.negSucc 191078958920, Int.ofNat 111265922326,
    Int.negSucc 481333149059, Int.ofNat 150644332942, Int.negSucc 561375479059, Int.ofNat 148070019852, Int.negSucc 357503703299, Int.ofNat 114334604834, Int.ofNat 9892412938, Int.ofNat 64642164228,
    Int.ofNat 250598965879, Int.ofNat 145364705, Int.ofNat 178669643584, Int.negSucc 74862313147, Int.negSucc 26631871587, Int.negSucc 99920578627, Int.negSucc 58749312809, Int.negSucc 14238054235,
    Int.ofNat 21188936749, Int.ofNat 59397627491, Int.ofNat 920247691, Int.negSucc 5323887711, Int.negSucc 8043898046, Int.negSucc 1822086622, Int.ofNat 712422092, Int.ofNat 251484396,
    Int.ofNat 99729767, Int.ofNat 7178507, Int.ofNat 324463, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 54809814265, Int.ofNat 328126682908, Int.negSucc 101586231194, Int.ofNat 281818681069, Int.negSucc 77720738077, Int.ofNat 187257143170, Int.negSucc 39188609323, Int.ofNat 45032294336,
    Int.ofNat 10751613234, Int.negSucc 133331547149, Int.ofNat 65570513264, Int.negSucc 315827923134, Int.ofNat 115340084345, Int.negSucc 446527201300, Int.ofNat 148603030347, Int.negSucc 459821486730,
    Int.ofNat 156079526491, Int.negSucc 320160052376, Int.ofNat 134213264731, Int.negSucc 72726114687, Int.ofNat 85894216212, Int.ofNat 146148820469, Int.ofNat 18992282969, Int.ofNat 195651259728,
    Int.negSucc 50776324205, Int.ofNat 77878690071, Int.negSucc 90778284388, Int.negSucc 37656717325, Int.negSucc 62804840849, Int.negSucc 28068885175, Int.ofNat 14089348395, Int.ofNat 14759774954,
    Int.ofNat 39742618080, Int.negSucc 2291617163, Int.negSucc 4616992164, Int.negSucc 5934702061, Int.negSucc 1356575853, Int.ofNat 605080403, Int.ofNat 210610467, Int.ofNat 84955567,
    Int.ofNat 6262102, Int.ofNat 289946, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 113901590573, Int.ofNat 62437444649, Int.negSucc 241351267054, Int.ofNat 72938587347, Int.negSucc 278815676920, Int.ofNat 92220423609, Int.negSucc 329958224351, Int.ofNat 116627791977,
    Int.negSucc 376242524582, Int.ofNat 140431815537, Int.negSucc 391626925351, Int.ofNat 156230216856, Int.negSucc 349142918926, Int.ofNat 156271140786, Int.negSucc 235709774294, Int.ofNat 134692276912,
    Int.negSucc 71077685642, Int.ofNat 90190550428, Int.ofNat 84702024905, Int.ofNat 28543952463, Int.ofNat 156852394319, Int.negSucc 35398293374, Int.ofNat 115647624082, Int.negSucc 77928467825,
    Int.ofNat 19961016967, Int.negSucc 75058320439, Int.negSucc 30182823632, Int.negSucc 26167800319, Int.negSucc 10538010479, Int.ofNat 24701038424, Int.ofNat 8348921394, Int.ofNat 24655612706,
    Int.negSucc 3855295423, Int.negSucc 3781211342, Int.negSucc 4115781432, Int.negSucc 945614379, Int.ofNat 494151282, Int.ofNat 168663568, Int.ofNat 69109794, Int.ofNat 5218418,
    Int.ofNat 247662, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 74532352014, Int.negSucc 322181440657, Int.ofNat 150441193563, Int.negSucc 317611876783, Int.ofNat 153661297068, Int.negSucc 303711312165, Int.ofNat 156070337620, Int.negSucc 272345764392,
    Int.ofNat 153575754596, Int.negSucc 215381684585, Int.ofNat 141402839596, Int.negSucc 130443167822, Int.ofNat 115503780065, Int.negSucc 27697128812, Int.ofNat 74618354206, Int.ofNat 67001196954,
    Int.ofNat 22574347039, Int.ofNat 119688542110, Int.negSucc 30177663174, Int.ofNat 109548502781, Int.negSucc 67567173799, Int.ofNat 51966488497, Int.negSucc 73800824923, Int.negSucc 4042529032,
    Int.negSucc 45036029433, Int.negSucc 18397483880, Int.negSucc 518862629, Int.negSucc 2732605052, Int.ofNat 24398882712, Int.ofNat 3192243442, Int.ofNat 14016667245, Int.negSucc 4137076892,
    Int.negSucc 2912617992, Int.negSucc 2670505903, Int.negSucc 613796451, Int.ofNat 387491376, Int.ofNat 129128077, Int.ofNat 53675230, Int.ofNat 4153435, Int.ofNat 202173,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68146122354, Int.ofNat 129885431901, Int.negSucc 129396952139, Int.ofNat 125533611248, Int.negSucc 108533760351, Int.ofNat 115829021020, Int.negSucc 73806250870, Int.ofNat 99165710808,
    Int.negSucc 27337535764, Int.ofNat 74157056094, Int.ofNat 24571806783, Int.ofNat 40861678948, Int.ofNat 70403407032, Int.ofNat 2164535624, Int.ofNat 95734365889, Int.negSucc 35318146498,
    Int.ofNat 90277308899, Int.negSucc 61859361366, Int.ofNat 57098584508, Int.negSucc 67881627569, Int.ofNat 15776459325, Int.negSucc 49943479328, Int.negSucc 9099733143, Int.negSucc 16646946999,
    Int.negSucc 9347015848, Int.ofNat 12195326495, Int.negSucc 660551994, Int.ofNat 19053293077, Int.negSucc 169525613, Int.ofNat 7158674360, Int.negSucc 3622301818, Int.negSucc 2103580089,
    Int.negSucc 1609608597, Int.negSucc 367809660, Int.ofNat 291332294, Int.ofNat 94479961, Int.ofNat 39790416, Int.ofNat 3156610, Int.ofNat 157695, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22380086286, Int.ofNat 22583187801, Int.ofNat 41645677235, Int.ofNat 30107986349, Int.ofNat 32353919212, Int.ofNat 43563782650, Int.ofNat 17209419184, Int.ofNat 59573629215,
    Int.negSucc 2728337363, Int.ofNat 73003551794, Int.negSucc 25074046133, Int.ofNat 77882287853, Int.negSucc 45734317118, Int.ofNat 69729636024, Int.negSucc 59248367660, Int.ofNat 48811006986,
    Int.negSucc 60366949423, Int.ofNat 22104058607, Int.negSucc 46906180403, Int.ofNat 806068089, Int.negSucc 22721803198, Int.negSucc 7262541191, Int.ofNat 1873112190, Int.negSucc 4580100129,
    Int.ofNat 15052040348, Int.negSucc 1024556172, Int.ofNat 12669534642, Int.negSucc 1823296940, Int.ofNat 3158492145, Int.negSucc 2760818980, Int.negSucc 1420423504, Int.negSucc 890797503,
    Int.negSucc 200476696, Int.ofNat 209707569, Int.ofNat 66041227, Int.ofNat 28145836, Int.ofNat 2290090, Int.ofNat 117498, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31062924975, Int.negSucc 28953830277, Int.ofNat 62485410833, Int.negSucc 32426275152, Int.ofNat 63027642483, Int.negSucc 38644879259, Int.ofNat 62277444936, Int.negSucc 46095086903,
    Int.ofNat 58278220673, Int.negSucc 52468626935, Int.ofNat 49453360687, Int.negSucc 54926850162, Int.ofNat 35754636755, Int.negSucc 50852124194, Int.ofNat 19530788679, Int.negSucc 39121324494,
    Int.ofNat 5148910942, Int.negSucc 21477054305, Int.negSucc 3245721958, Int.negSucc 2965667704, Int.negSucc 4798494340, Int.ofNat 9787029473, Int.negSucc 2881347045, Int.ofNat 12575893699,
    Int.negSucc 1791484940, Int.ofNat 7335014857, Int.negSucc 2227312730, Int.ofNat 1087990583, Int.negSucc 1877155043, Int.negSucc 893901439, Int.negSucc 443265308, Int.negSucc 96570824,
    Int.ofNat 144321362, Int.ofNat 44081677, Int.ofNat 18989694, Int.ofNat 1585447, Int.ofNat 83604, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24297140118, Int.ofNat 41280353697, Int.negSucc 48637889517, Int.ofNat 39506668282, Int.negSucc 48487934170, Int.ofNat 35761728157, Int.negSucc 47359047062, Int.ofNat 29865106120,
    Int.negSucc 44156347571, Int.ofNat 22015471878, Int.negSucc 37856806918, Int.ofNat 13124683809, Int.negSucc 28077171254, Int.ofNat 4834243721, Int.negSucc 15676825918, Int.negSucc 1046169171,
    Int.negSucc 3023071311, Int.negSucc 3573642029, Int.ofNat 6571158668, Int.negSucc 3443624746, Int.ofNat 10435209461, Int.negSucc 2515319316, Int.ofNat 8464973088, Int.negSucc 2116064066,
    Int.ofNat 3696802856, Int.negSucc 1931077975, Int.ofNat 175486095, Int.negSucc 1148919172, Int.negSucc 522164467, Int.negSucc 189706351, Int.negSucc 38383772, Int.ofNat 94831751,
    Int.ofNat 28083618, Int.ofNat 12215244, Int.ofNat 1046993, Int.ofNat 56788, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8097905165, Int.negSucc 31265122160, Int.ofNat 15482747337, Int.negSucc 29777064013, Int.ofNat 13407185830, Int.negSucc 26678675920, Int.ofNat 10190616938, Int.negSucc 21846076468,
    Int.ofNat 6274393817, Int.negSucc 15371331975, Int.ofNat 2332183924, Int.negSucc 7806787418, Int.negSucc 861473634, Int.negSucc 296870134, Int.negSucc 2730774413, Int.ofNat 5588608452,
    Int.negSucc 3223342898, Int.ofNat 8434368571, Int.negSucc 2862893293, Int.ofNat 7813000298, Int.negSucc 2338484951, Int.ofNat 4814528149, Int.negSucc 1919504851, Int.ofNat 1588370991,
    Int.negSucc 1382973990, Int.negSucc 130176676, Int.negSucc 632912092, Int.negSucc 281471633, Int.negSucc 61502204, Int.negSucc 9750514, Int.ofNat 59418672, Int.ofNat 17066973,
    Int.ofNat 7487773, Int.ofNat 659218, Int.ofNat 36807, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4539470431, Int.ofNat 2774952072, Int.negSucc 8460319545, Int.ofNat 2146561163, Int.negSucc 6659694913, Int.ofNat 1022784119, Int.negSucc 3865652000, Int.negSucc 345757952,
    Int.negSucc 451822238, Int.negSucc 1637787480, Int.ofNat 2991733687, Int.negSucc 2553271480, Int.ofNat 5717456525, Int.negSucc 2930544131, Int.ofNat 7024305773, Int.negSucc 2819415718,
    Int.ofNat 6581369089, Int.negSucc 2428684459, Int.ofNat 4707053850, Int.negSucc 1953201038, Int.ofNat 2339334659, Int.negSucc 1437941915, Int.ofNat 546223699, Int.negSucc 856382915,
    Int.negSucc 169929395, Int.negSucc 310944275, Int.negSucc 138741891, Int.negSucc 6099395, Int.ofNat 1869118, Int.ofNat 35456661, Int.ofNat 9887706, Int.ofNat 4371475,
    Int.ofNat 395530, Int.ofNat 22753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r0_e0_M : List (List Int) := bx_LHA_3_r0_e0_p0 ++ bx_LHA_3_r0_e0_p1 ++ bx_LHA_3_r0_e0_p2 ++ bx_LHA_3_r0_e0_p3 ++ bx_LHA_3_r0_e0_p4 ++ bx_LHA_3_r0_e0_p5 ++ bx_LHA_3_r0_e0_p6
private def bx_LHA_3_r0_e0 : List (List Int) × Nat := (bx_LHA_3_r0_e0_M, 480229698291327)
private def bx_LHA_3_r0 : List (List (List Int) × Nat) := [bx_LHA_3_r0_e0]

private def bx_LHA_3_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 2134400352424758095, Int.ofNat 5942129548416431035, Int.negSucc 8171285319991279451, Int.ofNat 6260370079885972587, Int.ofNat 179430854669705689, Int.negSucc 6392603736398753552, Int.ofNat 7680512524804914341, Int.negSucc 4003118562839890213,
    Int.negSucc 880256449105767875, Int.ofNat 3573802914188635364, Int.negSucc 3522573067056770506, Int.ofNat 2165178066769341452, Int.negSucc 924824645660094090, Int.ofNat 279553061165130292, Int.negSucc 62582538894267915, Int.ofNat 14066334913180572,
    Int.negSucc 4176487433424705, Int.ofNat 411253944063865, Int.ofNat 681445120511435, Int.negSucc 264329593267264, Int.negSucc 194679402519469, Int.ofNat 162623792650197, Int.ofNat 41505922464852, Int.negSucc 83657365581949,
    Int.ofNat 3455917026339, Int.ofNat 38965159494907, Int.negSucc 13221518215216, Int.negSucc 16111295302818, Int.ofNat 11957592768326, Int.ofNat 5017863195969, Int.negSucc 8015762864750, Int.negSucc 579543119744,
    Int.ofNat 5011491250754, Int.negSucc 1179981859398, Int.negSucc 3308791317675, Int.ofNat 2060529053027, Int.ofNat 1663332781032, Int.negSucc 1751629874779, Int.negSucc 279296684322, Int.ofNat 752537028766,
    Int.negSucc 62871278556, Int.negSucc 252235310528, Int.negSucc 148614068607, Int.ofNat 317348824741, Int.ofNat 129997776488, Int.negSucc 286579901856, Int.ofNat 39887405090, Int.ofNat 48085201525,
    Int.negSucc 40725023936, Int.ofNat 67239275338, Int.negSucc 27476056065, Int.negSucc 21456380933, Int.ofNat 14573703396, Int.negSucc 5285531467, Int.ofNat 7673896919, Int.negSucc 2050100702,
    Int.negSucc 1391331615, Int.ofNat 232428247, Int.negSucc 902535999, Int.ofNat 648880196, Int.negSucc 161529214, Int.ofNat 189962178, Int.negSucc 22474384, Int.ofNat 24205294,
    Int.negSucc 3057734, Int.ofNat 1604172, Int.negSucc 303554, Int.ofNat 55334, Int.negSucc 18918, Int.ofNat 713, Int.negSucc 732, Int.negSucc 13,
    Int.negSucc 17, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5942129548416431035, Int.negSucc 14309604109605495670, Int.ofNat 16731065086549477455, Int.negSucc 11257993557325010791, Int.negSucc 1934265215980987003, Int.ofNat 13573778832738875253, Int.negSucc 15192082744704186849, Int.ofNat 7402162068386485712,
    Int.ofNat 2240325414318043179, Int.negSucc 7302056791099267276, Int.ofNat 6978387086581947205, Int.negSucc 4212581226436808610, Int.ofNat 1770243499899836578, Int.negSucc 525259573925690469, Int.ofNat 115382775631297409, Int.negSucc 26100414830518505,
    Int.ofNat 7909074526292715, Int.negSucc 676231196301301, Int.negSucc 1382909959889040, Int.ofNat 505469263866510, Int.ofNat 400515596347238, Int.negSucc 320023714584813, Int.negSucc 88371504945402, Int.ofNat 166712414358775,
    Int.negSucc 4410168393811, Int.negSucc 77746343626521, Int.ofNat 25266883491707, Int.ofNat 32843558335294, Int.negSucc 23360817671762, Int.negSucc 10840727418690, Int.ofNat 15983163020619, Int.ofNat 1175770876442,
    Int.negSucc 10488618297479, Int.ofNat 2491339410381, Int.ofNat 6750814645029, Int.negSucc 4093308439702, Int.negSucc 2853036539790, Int.ofNat 3638702069082, Int.ofNat 200965969174, Int.negSucc 1562634716691,
    Int.ofNat 100496734120, Int.ofNat 158039608396, Int.ofNat 302117079835, Int.negSucc 127914799408, Int.negSucc 38186299634, Int.ofNat 270697248888, Int.negSucc 360992756115, Int.negSucc 41316658045,
    Int.ofNat 256142321863, Int.negSucc 86745206260, Int.negSucc 4198994603, Int.negSucc 3149352806, Int.negSucc 26810338605, Int.ofNat 30132697042, Int.negSucc 5555090576, Int.ofNat 2381915521,
    Int.negSucc 1757715977, Int.negSucc 3012390466, Int.ofNat 1430196982, Int.negSucc 816323711, Int.ofNat 793720719, Int.negSucc 118973932, Int.ofNat 146659125, Int.negSucc 16755656,
    Int.ofNat 13299153, Int.negSucc 2012990, Int.ofNat 638979, Int.negSucc 158830, Int.ofNat 14684, Int.negSucc 7760, Int.ofNat 15, Int.negSucc 236,
    Int.negSucc 7, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 8171285319991279451, Int.ofNat 16731065086549477455, Int.negSucc 14816765363842316462, Int.ofNat 6298963392261790354, Int.ofNat 6566804806855382891, Int.negSucc 15436770978542147073, Int.ofNat 14332422255551097092, Int.negSucc 5515893102962318994,
    Int.negSucc 3598540255647254874, Int.ofNat 7674057125295482287, Int.negSucc 6736198577647295146, Int.ofNat 3856888534749400120, Int.negSucc 1542372486944261668, Int.ofNat 431809143540372957, Int.negSucc 89510852138880690, Int.ofNat 20967756419360831,
    Int.negSucc 6763963389710836, Int.ofNat 275920565411156, Int.ofNat 1428540266587749, Int.negSucc 434794683574725, Int.negSucc 430633453961506, Int.ofNat 301967247143601, Int.ofNat 105136214427140, Int.negSucc 163664238270350,
    Int.negSucc 3273947530040, Int.ofNat 79117401065236, Int.negSucc 22189578662670, Int.negSucc 34023616574654, Int.ofNat 22355032474011, Int.ofNat 11392415381330, Int.negSucc 15630975786329, Int.negSucc 2013014669105,
    Int.ofNat 10064094018194, Int.negSucc 1837556659932, Int.negSucc 6811248748588, Int.ofNat 3846662357917, Int.ofNat 3541443631753, Int.negSucc 3420719141208, Int.negSucc 695470652480, Int.ofNat 1502497923300,
    Int.negSucc 82725698984, Int.negSucc 499553051648, Int.negSucc 304036575496, Int.ofNat 626783617401, Int.ofNat 269054917710, Int.negSucc 580333280524, Int.ofNat 72991899161, Int.ofNat 109300936625,
    Int.negSucc 82396475961, Int.ofNat 129165462586, Int.negSucc 53280195061, Int.negSucc 43356121554, Int.ofNat 29787446214, Int.negSucc 10170020520, Int.ofNat 14833890477, Int.negSucc 4031158229,
    Int.negSucc 2878990123, Int.ofNat 520784791, Int.negSucc 1767208780, Int.ofNat 1286972659, Int.negSucc 311435932, Int.ofNat 369316789, Int.negSucc 43300088, Int.ofNat 46293763,
    Int.negSucc 5885115, Int.ofNat 3013573, Int.negSucc 579016, Int.ofNat 101351, Int.negSucc 35615, Int.ofNat 1215, Int.negSucc 1356, Int.negSucc 28,
    Int.negSucc 32, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 6260370079885972587, Int.negSucc 11257993557325010791, Int.ofNat 6298963392261790354, Int.ofNat 2997719889806788777, Int.negSucc 12802132401382955717, Int.ofNat 16680025812217160933, Int.negSucc 11885123452844244156, Int.ofNat 2279029922329813721,
    Int.ofNat 5537812971382493500, Int.negSucc 7999314195988165114, Int.ofNat 6214953368472730772, Int.negSucc 3268249209945347978, Int.ofNat 1199396934698332051, Int.negSucc 301742399340247241, Int.ofNat 56691148899724248, Int.negSucc 15067496330629191,
    Int.ofNat 5322595044549006, Int.ofNat 287592763263238, Int.negSucc 1461878320887471, Int.ofNat 309766766966588, Int.ofNat 474191789419071, Int.negSucc 268998031881133, Int.negSucc 130701639983034, Int.ofNat 157285443753803,
    Int.ofNat 15821634884153, Int.negSucc 79259594117131, Int.ofNat 16563728288638, Int.ofNat 36143159160233, Int.negSucc 20116815389191, Int.negSucc 13460452126300, Int.ofNat 15089467683924, Int.ofNat 2833517315444,
    Int.negSucc 10477652171906, Int.ofNat 1468591363910, Int.ofNat 7085180469608, Int.negSucc 3501726017968, Int.negSucc 3256779956408, Int.ofNat 3409679675339, Int.ofNat 460082656780, Int.negSucc 1531211898563,
    Int.ofNat 394185372, Int.ofNat 147243955883, Int.ofNat 355752159313, Int.negSucc 101259381119, Int.negSucc 93055249540, Int.ofNat 261983336952, Int.negSucc 331008659717, Int.negSucc 47928929327,
    Int.ofNat 256970010445, Int.negSucc 85556786632, Int.negSucc 11099857968, Int.ofNat 108201753, Int.negSucc 25533950104, Int.ofNat 29568411920, Int.negSucc 5327725306, Int.ofNat 1737810772,
    Int.negSucc 1595146584, Int.negSucc 2973380595, Int.ofNat 1456617254, Int.negSucc 766975479, Int.ofNat 763132190, Int.negSucc 110182593, Int.ofNat 136239027, Int.negSucc 15567880,
    Int.ofNat 11946647, Int.negSucc 1849725, Int.ofNat 550729, Int.negSucc 142609, Int.ofNat 11739, Int.negSucc 6767, Int.negSucc 19, Int.negSucc 199,
    Int.negSucc 6, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 179430854669705689, Int.negSucc 1934265215980987003, Int.ofNat 6566804806855382891, Int.negSucc 12802132401382955717, Int.ofNat 16828534248663162008, Int.negSucc 14886565609418920136, Int.ofNat 7131924310607423486, Int.ofNat 1951079650277711429,
    Int.negSucc 7452919300016496938, Int.ofNat 7899770590992228044, Int.negSucc 5316879081834450005, Int.ofNat 2489009507356382287, Int.negSucc 800745784292986484, Int.ofNat 168107808356078848, Int.negSucc 28080515779676822, Int.ofNat 10694045648325782,
    Int.negSucc 3884884184606005, Int.negSucc 921339440254104, Int.ofNat 1432235933871641, Int.negSucc 129099403000007, Int.negSucc 517448173788664, Int.ofNat 215553900086157, Int.ofNat 163265779286449, Int.negSucc 144552506765935,
    Int.negSucc 32842077263907, Int.ofNat 79206452273774, Int.negSucc 8873876361435, Int.negSucc 38099232538857, Int.ofNat 17040359836168, Int.ofNat 15034444664756, Int.negSucc 14001578842154, Int.negSucc 4487252074508,
    Int.ofNat 9936132210238, Int.negSucc 240935510703, Int.negSucc 7249806164636, Int.ofNat 2960208607115, Int.ofNat 4117394106196, Int.negSucc 3119351902300, Int.negSucc 1085541039894, Int.ofNat 1467137271653,
    Int.ofNat 43158490098, Int.negSucc 473551248677, Int.negSucc 321786813853, Int.ofNat 595471472597, Int.ofNat 293821466669, Int.negSucc 596196841202, Int.ofNat 52780229621, Int.ofNat 146831490039,
    Int.negSucc 84748217042, Int.ofNat 112753021663, Int.negSucc 48140295758, Int.negSucc 44205185797, Int.ofNat 31487073723, Int.negSucc 9026271946, Int.ofNat 13287745969, Int.negSucc 3827563026,
    Int.negSucc 3131375375, Int.ofNat 681403941, Int.negSucc 1653084377, Int.ofNat 1251710706, Int.negSucc 278596288, Int.ofNat 338485978, Int.negSucc 38721956, Int.ofNat 40375079,
    Int.negSucc 5242076, Int.ofNat 2487607, Int.negSucc 501420, Int.ofNat 77217, Int.negSucc 29622, Int.ofNat 703, Int.negSucc 1075, Int.negSucc 27,
    Int.negSucc 24, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6392603736398753552, Int.ofNat 13573778832738875253, Int.negSucc 15436770978542147073, Int.ofNat 16680025812217160933, Int.negSucc 14886565609418920136, Int.ofNat 8922737861772570116, Int.negSucc 660026613046489778, Int.negSucc 6055166426598140806,
    Int.ofNat 8512158441739751807, Int.negSucc 7049962987907255366, Int.ofNat 4050648935018392468, Int.negSucc 1626018919930270334, Int.ofNat 425763035031564238, Int.negSucc 63999239797690422, Int.ofNat 11715788126080515, Int.negSucc 8615327905276973,
    Int.ofNat 2418748772404034, Int.ofNat 1538679849963860, Int.negSucc 1285824979275450, Int.negSucc 100693045172423, Int.ofNat 543122450036304, Int.negSucc 139338231295397, Int.negSucc 196175532137960, Int.ofNat 123179729571132,
    Int.ofNat 53114794724105, Int.negSucc 75424681972736, Int.negSucc 1483300144073, Int.ofNat 39982305263582, Int.negSucc 12526290074389, Int.negSucc 17742098840551, Int.ofNat 12486574785355, Int.ofNat 5922254225430,
    Int.negSucc 9946862601430, Int.negSucc 614552681529, Int.ofNat 7461785659940, Int.negSucc 2202617415587, Int.negSucc 3932286679676, Int.ofNat 2847200200086, Int.ofNat 942870990881, Int.negSucc 1415447844205,
    Int.negSucc 193674666660, Int.ofNat 111639535985, Int.ofNat 457563847054, Int.negSucc 43993494559, Int.negSucc 201388732613, Int.ofNat 240557449214, Int.negSucc 266397500478, Int.negSucc 59633477979,
    Int.ofNat 254130138080, Int.negSucc 82568384894, Int.negSucc 23656514565, Int.ofNat 6353485634, Int.negSucc 22827879808, Int.ofNat 28194877750, Int.negSucc 4942635757, Int.ofNat 543692856,
    Int.negSucc 1273077515, Int.negSucc 2869640875, Int.ofNat 1495948755, Int.negSucc 673789846, Int.ofNat 702250541, Int.negSucc 94453128, Int.ofNat 117006066, Int.negSucc 13442173,
    Int.ofNat 9578680, Int.negSucc 1557992, Int.ofNat 404645, Int.negSucc 114442, Int.ofNat 7238, Int.negSucc 5112, Int.negSucc 61, Int.negSucc 140,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7680512524804914341, Int.negSucc 15192082744704186849, Int.ofNat 14332422255551097092, Int.negSucc 11885123452844244156, Int.ofNat 7131924310607423486, Int.negSucc 660026613046489778, Int.negSucc 5349662596368168949, Int.ofNat 8502640403696455420,
    Int.negSucc 8074667150834693538, Int.ofNat 5421154198369250634, Int.negSucc 2604907047845957489, Int.ofNat 841334098271460364, Int.negSucc 149904250904411521, Int.ofNat 8858867238585109, Int.negSucc 8300547246672019, Int.ofNat 7595032530433622,
    Int.negSucc 711756761093244, Int.negSucc 2010919955453952, Int.ofNat 976854574111562, Int.ofNat 352202552082032, Int.negSucc 527109470319407, Int.ofNat 39530570997047, Int.ofNat 222928952210661, Int.negSucc 90358957448094,
    Int.negSucc 74217996335547, Int.ofNat 68286833300138, Int.ofNat 13319775030163, Int.negSucc 40144230674101, Int.ofNat 6732430531858, Int.ofNat 19347007571609, Int.negSucc 10057519997824, Int.negSucc 8105548427215,
    Int.ofNat 8914756131026, Int.ofNat 2396738468292, Int.negSucc 7483345096115, Int.ofNat 1332483987170, Int.ofNat 4818757663928, Int.negSucc 2460546811684, Int.negSucc 1646415782564, Int.ofNat 1321426289917,
    Int.ofNat 234044412622, Int.negSucc 394131917736, Int.negSucc 340314555585, Int.ofNat 518849079613, Int.ofNat 326156801189, Int.negSucc 603420037632, Int.ofNat 20150781013, Int.ofNat 202206770737,
    Int.negSucc 87137269846, Int.ofNat 84407444862, Int.negSucc 39248108705, Int.negSucc 44123947095, Int.ofNat 33587207580, Int.negSucc 7338984772, Int.ofNat 10727451071, Int.negSucc 3493966822,
    Int.negSucc 3436137315, Int.ofNat 924300982, Int.negSucc 1463786874, Int.ofNat 1184448146, Int.negSucc 230318228, Int.ofNat 290515119, Int.negSucc 32188815, Int.ofNat 31849096,
    Int.negSucc 4313624, Int.ofNat 1781912, Int.negSucc 392060, Int.ofNat 47559, Int.negSucc 21583, Int.ofNat 174, Int.negSucc 720, Int.negSucc 23,
    Int.negSucc 14, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4003118562839890213, Int.ofNat 7402162068386485712, Int.negSucc 5515893102962318994, Int.ofNat 2279029922329813721, Int.ofNat 1951079650277711429, Int.negSucc 6055166426598140806, Int.ofNat 8502640403696455420, Int.negSucc 8390884616140876168,
    Int.ofNat 6201043787744348218, Int.negSucc 3403456252581431334, Int.ofNat 1302756874959718306, Int.negSucc 286926485234881624, Int.ofNat 9525419515126611, Int.ofNat 1356315736650886, Int.ofNat 11174144679729878, Int.negSucc 5579811711045463,
    Int.negSucc 1183483409803806, Int.ofNat 2134660321212616, Int.negSucc 498117476763455, Int.negSucc 575629059203255, Int.ofNat 449320855710808, Int.ofNat 74958460856051, Int.negSucc 231599948986635, Int.ofNat 45663134298208,
    Int.ofNat 92776242411163, Int.negSucc 54415616844965, Int.negSucc 26505853368898, Int.ofNat 38518450930625, Int.ofNat 221832406833, Int.negSucc 21215881708761, Int.ofNat 6996063585590, Int.ofNat 9594307669724,
    Int.negSucc 7977683808523, Int.negSucc 3596025631918, Int.ofNat 7273976045624, Int.negSucc 93685513865, Int.negSucc 4564458479486, Int.ofNat 1798793695249, Int.ofNat 1540024638502, Int.negSucc 1126146275714,
    Int.negSucc 451008397808, Int.ofNat 27587004053, Int.ofNat 587989703818, Int.ofNat 49002508711, Int.negSucc 354425430419, Int.ofNat 199756646524, Int.negSucc 161315742865, Int.negSucc 73329824897,
    Int.ofNat 239405222346, Int.negSucc 76704405979, Int.negSucc 39080281600, Int.ofNat 14922346373, Int.negSucc 18583461078, Int.ofNat 25606980786, Int.negSucc 4515411540, Int.negSucc 1001425876,
    Int.negSucc 799691678, Int.negSucc 2662025039, Int.ofNat 1522860530, Int.negSucc 548352356, Int.ofNat 612857239, Int.negSucc 74964989, Int.ofNat 91973870, Int.negSucc 10787393,
    Int.ofNat 6759882, Int.negSucc 1196002, Int.ofNat 246977, Int.negSucc 81265, Int.ofNat 3057, Int.negSucc 3298, Int.negSucc 78, Int.negSucc 80,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_3_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 880256449105767875, Int.ofNat 2240325414318043179, Int.negSucc 3598540255647254874, Int.ofNat 5537812971382493500, Int.negSucc 7452919300016496938, Int.ofNat 8512158441739751807, Int.negSucc 8074667150834693538, Int.ofNat 6201043787744348218,
    Int.negSucc 3710667332720179308, Int.ofNat 1611375488425649591, Int.negSucc 423336210703372692, Int.ofNat 18368626624902012, Int.ofNat 18260716328982443, Int.ofNat 9746642327217637, Int.negSucc 11768610970520194, Int.ofNat 1828139421984569,
    Int.ofNat 2663324753019665, Int.negSucc 1728710453613808, Int.negSucc 77146851605721, Int.ofNat 701258779835708, Int.negSucc 299403838298650, Int.negSucc 187443030568767, Int.ofNat 213607711942256, Int.ofNat 8364231238192,
    Int.negSucc 103407632085639, Int.ofNat 34887846481721, Int.ofNat 38340485585130, Int.negSucc 33214830658170, Int.negSucc 8201152627988, Int.ofNat 20982166821653, Int.negSucc 2868475809510, Int.negSucc 11486717193628,
    Int.ofNat 6029370721291, Int.ofNat 5631939043414, Int.negSucc 6762275071810, Int.negSucc 1035202917851, Int.ofNat 5186739732367, Int.negSucc 1305644600173, Int.negSucc 2185220514057, Int.ofNat 964061385964,
    Int.ofNat 435947736581, Int.negSucc 216741997946, Int.negSucc 336745304809, Int.ofNat 365432662411, Int.ofNat 350140414023, Int.negSucc 573380752901, Int.negSucc 21405855942, Int.ofNat 261888616620,
    Int.negSucc 87629396254, Int.ofNat 44623801441, Int.negSucc 26420363376, Int.negSucc 41310658004, Int.ofNat 35025523751, Int.negSucc 5480940493, Int.ofNat 7278213171, Int.negSucc 3021057022,
    Int.negSucc 3643712211, Int.ofNat 1209526692, Int.negSucc 1208688447, Int.ofNat 1076481654, Int.negSucc 175089702, Int.ofNat 230741618, Int.negSucc 24942957, Int.ofNat 22380875,
    Int.negSucc 3264566, Int.ofNat 1080523, Int.negSucc 273830, Int.ofNat 22075, Int.negSucc 13557, Int.negSucc 143, Int.negSucc 398, Int.negSucc 16,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3573802914188635364, Int.negSucc 7302056791099267276, Int.ofNat 7674057125295482287, Int.negSucc 7999314195988165114, Int.ofNat 7899770590992228044, Int.negSucc 7049962987907255366, Int.ofNat 5421154198369250634, Int.negSucc 3403456252581431334,
    Int.ofNat 1611375488425649591, Int.negSucc 481384144122047675, Int.ofNat 28351385519120243, Int.ofNat 34234916243194837, Int.ofNat 3777429983337028, Int.negSucc 17123270293812275, Int.ofNat 6649285876739553, Int.ofNat 2117220674842461,
    Int.negSucc 2961908347602994, Int.ofNat 845026624918316, Int.ofNat 581868849214108, Int.negSucc 669210948337120, Int.ofNat 93840131549018, Int.ofNat 270391432376396, Int.negSucc 160397308329559, Int.negSucc 64603072320190,
    Int.ofNat 101617447492340, Int.negSucc 9056219190319, Int.negSucc 47460523258096, Int.ofNat 24728335904516, Int.ofNat 15706688829640, Int.negSucc 19744798448492, Int.negSucc 1662305485151, Int.ofNat 11890526129285,
    Int.negSucc 3698019749262, Int.negSucc 6697030672670, Int.ofNat 5705236760620, Int.ofNat 2637517869946, Int.negSucc 4624556631113, Int.ofNat 204856344671, Int.ofNat 2017857477689, Int.negSucc 588470737122,
    Int.negSucc 687169074590, Int.negSucc 123182369876, Int.ofNat 698880115315, Int.ofNat 176795200587, Int.negSucc 525118778658, Int.ofNat 133703976308, Int.negSucc 16051504687, Int.negSucc 84601916865,
    Int.ofNat 203194419816, Int.negSucc 66711094489, Int.negSucc 52829795112, Int.ofNat 24560916903, Int.negSucc 13071196846, Int.ofNat 21418707491, Int.negSucc 4150984359, Int.negSucc 2590069568,
    Int.negSucc 195322576, Int.negSucc 2320267318, Int.ofNat 1504509491, Int.negSucc 408203374, Int.ofNat 500091901, Int.negSucc 55273613, Int.ofNat 65088613, Int.negSucc 8034581,
    Int.ofNat 4097338, Int.negSucc 827911, Int.ofNat 118680, Int.negSucc 50187, Int.ofNat 443, Int.negSucc 1772, Int.negSucc 64, Int.negSucc 36,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3522573067056770506, Int.ofNat 6978387086581947205, Int.negSucc 6736198577647295146, Int.ofNat 6214953368472730772, Int.negSucc 5316879081834450005, Int.ofNat 4050648935018392468, Int.negSucc 2604907047845957489, Int.ofNat 1302756874959718306,
    Int.negSucc 423336210703372692, Int.ofNat 28351385519120243, Int.ofNat 40720943625345569, Int.negSucc 1737336995284254, Int.negSucc 20257923573772891, Int.ofNat 11734850253419386, Int.ofNat 600276080757850, Int.negSucc 3938577112620959,
    Int.ofNat 1947715599937333, Int.ofNat 147406885877599, Int.negSucc 834265638233440, Int.ofNat 470087281994350, Int.ofNat 123417233022432, Int.negSucc 296401933373871, Int.ofNat 76564505475471, Int.ofNat 110891744385891,
    Int.negSucc 82577562161938, Int.negSucc 18780222988435, Int.ofNat 50035139271804, Int.negSucc 12159093295591, Int.negSucc 22496088670026, Int.ofNat 15591789275683, Int.ofNat 6622121563822, Int.negSucc 12077731012241,
    Int.ofNat 801620370741, Int.ofNat 8196463546109, Int.negSucc 4291365163470, Int.negSucc 3691435504297, Int.ofNat 4578574351048, Int.ofNat 310077750616, Int.negSucc 2373113770271, Int.ofNat 339824489284,
    Int.ofNat 540637619212, Int.ofNat 87512702276, Int.negSucc 272464396852, Int.ofNat 109246847393, Int.ofNat 341326299966, Int.negSucc 471567298107, Int.negSucc 64117878519, Int.ofNat 303871878759,
    Int.negSucc 84274867058, Int.negSucc 2401054361, Int.negSucc 9991401325, Int.negSucc 34294434781, Int.ofNat 34481679815, Int.negSucc 3966187429, Int.ofNat 3276750327, Int.negSucc 2373766912,
    Int.negSucc 3600351135, Int.ofNat 1477921229, Int.negSucc 911988869, Int.ofNat 923265411, Int.negSucc 122150238, Int.ofNat 166560805, Int.negSucc 18085678, Int.ofNat 13667835,
    Int.negSucc 2251128, Int.ofNat 529631, Int.negSucc 167777, Int.ofNat 6193, Int.negSucc 7150, Int.negSucc 209, Int.negSucc 175, Int.negSucc 8,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2165178066769341452, Int.negSucc 4212581226436808610, Int.ofNat 3856888534749400120, Int.negSucc 3268249209945347978, Int.ofNat 2489009507356382287, Int.negSucc 1626018919930270334, Int.ofNat 841334098271460364, Int.negSucc 286926485234881624,
    Int.ofNat 18368626624902012, Int.ofNat 34234916243194837, Int.negSucc 1737336995284254, Int.negSucc 21200417574185581, Int.ofNat 15004252690590062, Int.negSucc 1078501328788627, Int.negSucc 4546019384717836, Int.ofNat 3015513687628783,
    Int.negSucc 408168348541395, Int.negSucc 791432926946844, Int.ofNat 761135735945636, Int.negSucc 165167331886661, Int.negSucc 289404476135093, Int.ofNat 248080609734986, Int.ofNat 24736181561242, Int.negSucc 133795275640802,
    Int.ofNat 47587461086370, Int.ofNat 43988861383177, Int.negSucc 44913934914694, Int.negSucc 2135081851717, Int.ofNat 25617718319382, Int.negSucc 9704036298888, Int.negSucc 10885478914459, Int.ofNat 10012945099259,
    Int.ofNat 2637666050222, Int.negSucc 8240359622432, Int.ofNat 2208795863442, Int.ofNat 5171786302666, Int.negSucc 3513025171414, Int.negSucc 1673978282712, Int.ofNat 2025685566812, Int.ofNat 158645003771,
    Int.negSucc 750247021342, Int.negSucc 321499934770, Int.ofNat 704054911771, Int.ofNat 319537223103, Int.negSucc 657121993545, Int.ofNat 43605269978, Int.ofNat 152522229413, Int.negSucc 88890637831,
    Int.ofNat 139387558749, Int.negSucc 51551203523, Int.negSucc 59208471195, Int.ofNat 33281128892, Int.negSucc 7238841586, Int.ofNat 15530984946, Int.negSucc 3856091671, Int.negSucc 3840451652,
    Int.ofNat 492478877, Int.negSucc 1848624816, Int.ofNat 1408879177, Int.negSucc 274332419, Int.ofNat 373974466, Int.negSucc 38213849, Int.ofNat 40428456, Int.negSucc 5521161,
    Int.ofNat 2044493, Int.negSucc 507396, Int.ofNat 39371, Int.negSucc 26213, Int.negSucc 498, Int.negSucc 762, Int.negSucc 35, Int.negSucc 12,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 924824645660094090, Int.ofNat 1770243499899836578, Int.negSucc 1542372486944261668, Int.ofNat 1199396934698332051, Int.negSucc 800745784292986484, Int.ofNat 425763035031564238, Int.negSucc 149904250904411521, Int.ofNat 9525419515126611,
    Int.ofNat 18260716328982443, Int.ofNat 3777429983337028, Int.negSucc 20257923573772891, Int.ofNat 15004252690590062, Int.negSucc 1812833682159016, Int.negSucc 4807687656456527, Int.ofNat 3817002165085816, Int.negSucc 904153019424903,
    Int.negSucc 669560197583410, Int.ofNat 904015411133914, Int.negSucc 451547774585550, Int.negSucc 138120209210282, Int.ofNat 350703600914338, Int.negSucc 131852065056743, Int.negSucc 114373437212423, Int.ofNat 121820617202257,
    Int.negSucc 1093166025946, Int.negSucc 59480837228904, Int.ofNat 30521163287810, Int.ofNat 16576024688661, Int.negSucc 25469606488558, Int.ofNat 1745748945605, Int.ofNat 13851681409810, Int.negSucc 7279195702192,
    Int.negSucc 5472953127340, Int.ofNat 8053506817183, Int.ofNat 47858518178, Int.negSucc 5489722115252, Int.ofNat 2486812949960, Int.ofNat 1956721483602, Int.negSucc 1842617555763, Int.negSucc 443130856092,
    Int.ofNat 408597761113, Int.ofNat 477691269697, Int.negSucc 104573712647, Int.negSucc 238961198152, Int.ofNat 272343311685, Int.negSucc 273654265828, Int.negSucc 95801682561, Int.ofNat 300797806901,
    Int.negSucc 75717913362, Int.negSucc 46983836594, Int.ofNat 8671711806, Int.negSucc 23085298982, Int.ofNat 30726841672, Int.negSucc 3264107258, Int.negSucc 669283053, Int.negSucc 1504052802,
    Int.negSucc 3209099435, Int.ofNat 1654770410, Int.negSucc 613416174, Int.ofNat 730317075, Int.negSucc 78861833, Int.ofNat 106413164, Int.negSucc 12285362, Int.ofNat 6965874,
    Int.negSucc 1389387, Int.ofNat 190303, Int.negSucc 87580, Int.negSucc 352, Int.negSucc 3032, Int.negSucc 135, Int.negSucc 57, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 279553061165130292, Int.negSucc 525259573925690469, Int.ofNat 431809143540372957, Int.negSucc 301742399340247241, Int.ofNat 168107808356078848, Int.negSucc 63999239797690422, Int.ofNat 8858867238585109, Int.ofNat 1356315736650886,
    Int.ofNat 9746642327217637, Int.negSucc 17123270293812275, Int.ofNat 11734850253419386, Int.negSucc 1078501328788627, Int.negSucc 4807687656456527, Int.ofNat 4118270222514295, Int.negSucc 1200132552976443, Int.negSucc 573736202506597,
    Int.ofNat 947957974377717, Int.negSucc 637541804830708, Int.ofNat 66378655716172, Int.ofNat 341517747376426, Int.negSucc 285643589642969, Int.negSucc 17677697766020, Int.ofNat 163103099157061, Int.negSucc 74692525456554,
    Int.negSucc 43063266129210, Int.ofNat 59163739453781, Int.negSucc 9810767875817, Int.negSucc 27019868418992, Int.ofNat 19261885858072, Int.ofNat 6566841452160, Int.negSucc 14495456773579, Int.ofNat 2532441407459,
    Int.ofNat 8387429494988, Int.negSucc 6232791751334, Int.negSucc 2571167289182, Int.ofNat 6007999250706, Int.negSucc 1030877305129, Int.negSucc 3078117906190, Int.ofNat 1267837459540, Int.ofNat 851326639733,
    Int.negSucc 474000383605, Int.negSucc 471696463676, Int.ofNat 499297063814, Int.ofNat 424723369428, Int.negSucc 666583739275, Int.negSucc 54566728487, Int.ofNat 302379291865, Int.negSucc 83762866972,
    Int.ofNat 52442147875, Int.negSucc 30884356543, Int.negSucc 53472822169, Int.ofNat 38470571213, Int.negSucc 2664720419, Int.ofNat 8422428405, Int.negSucc 3464968458, Int.negSucc 4394593408,
    Int.ofNat 1169369565, Int.negSucc 1302165182, Int.ofNat 1217612970, Int.negSucc 165609502, Int.ofNat 249193684, Int.negSucc 25116839, Int.ofNat 21180594, Int.negSucc 3445737,
    Int.ofNat 774074, Int.negSucc 267062, Int.ofNat 4706, Int.negSucc 11070, Int.negSucc 460, Int.negSucc 244, Int.negSucc 12, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62582538894267915, Int.ofNat 115382775631297409, Int.negSucc 89510852138880690, Int.ofNat 56691148899724248, Int.negSucc 28080515779676822, Int.ofNat 11715788126080515, Int.negSucc 8300547246672019, Int.ofNat 11174144679729878,
    Int.negSucc 11768610970520194, Int.ofNat 6649285876739553, Int.ofNat 600276080757850, Int.negSucc 4546019384717836, Int.ofNat 3817002165085816, Int.negSucc 1200132552976443, Int.negSucc 539860943862156, Int.ofNat 957525437615369,
    Int.negSucc 721402249471749, Int.ofNat 229866520392732, Int.ofNat 255550790897380, Int.negSucc 378977534982326, Int.ofNat 117226561571748, Int.ofNat 145943504200418, Int.negSucc 148064017211375, Int.ofNat 5291802040451,
    Int.ofNat 71412310800484, Int.negSucc 42189538137140, Int.negSucc 12570640648576, Int.ofNat 30573969079053, Int.negSucc 9875776905523, Int.negSucc 13386852923755, Int.ofNat 12103441390440, Int.ofNat 2316853378174,
    Int.negSucc 9033829098100, Int.ofNat 3736483841600, Int.ofNat 4728160960135, Int.negSucc 4917614406890, Int.negSucc 794284912252, Int.ofNat 2764378022540, Int.negSucc 498333895315, Int.negSucc 1023743470474,
    Int.negSucc 21384747494, Int.ofNat 786297777416, Int.ofNat 172889569027, Int.negSucc 591436789784, Int.ofNat 130734873664, Int.ofNat 6268387611, Int.negSucc 104052765176, Int.ofNat 231666256436,
    Int.negSucc 61396650121, Int.negSucc 75083726606, Int.ofNat 26703993022, Int.negSucc 10134214223, Int.ofNat 23214805970, Int.negSucc 3460394513, Int.negSucc 3754862379, Int.negSucc 408663815,
    Int.negSucc 2491214311, Int.ofNat 1665773292, Int.negSucc 358670935, Int.ofNat 516936554, Int.negSucc 48421756, Int.ofNat 57820210, Int.negSucc 7741422, Int.ofNat 2755004,
    Int.negSucc 743719, Int.ofNat 36430, Int.negSucc 37157, Int.negSucc 1355, Int.negSucc 963, Int.negSucc 51, Int.negSucc 12, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14066334913180572, Int.negSucc 26100414830518505, Int.ofNat 20967756419360831, Int.negSucc 15067496330629191, Int.ofNat 10694045648325782, Int.negSucc 8615327905276973, Int.ofNat 7595032530433622, Int.negSucc 5579811711045463,
    Int.ofNat 1828139421984569, Int.ofNat 2117220674842461, Int.negSucc 3938577112620959, Int.ofNat 3015513687628783, Int.negSucc 904153019424903, Int.negSucc 573736202506597, Int.ofNat 957525437615369, Int.negSucc 743174754408885,
    Int.ofNat 311256421807909, Int.ofNat 167007757826222, Int.negSucc 407166720686652, Int.ofNat 239594631031224, Int.ofNat 81801137784951, Int.negSucc 194538083621435, Int.ofNat 73597470509809, Int.ofNat 58901761159360,
    Int.negSucc 70760714566139, Int.ofNat 12133286642307, Int.ofNat 29369582163670, Int.negSucc 25622531663335, Int.negSucc 2718525143332, Int.ofNat 17177498560556, Int.negSucc 7167060499345, Int.negSucc 7013422684139,
    Int.ofNat 9008517822737, Int.negSucc 394371726628, Int.negSucc 6134619509149, Int.ofNat 3799020901751, Int.ofNat 1956564195204, Int.negSucc 2966136440322, Int.negSucc 127786248412, Int.ofNat 1022539154335,
    Int.ofNat 159514053156, Int.negSucc 405358892180, Int.ofNat 40052208081, Int.ofNat 410998584891, Int.negSucc 476404819194, Int.negSucc 127611771682, Int.ofNat 370978643246, Int.negSucc 71056790147,
    Int.negSucc 37026597178, Int.negSucc 5712744216, Int.negSucc 35286958701, Int.ofNat 37512755160, Int.negSucc 867922804, Int.ofNat 1298365067, Int.negSucc 2673779018, Int.negSucc 4072937536,
    Int.ofNat 1687978842, Int.negSucc 778382598, Int.ofNat 940307551, Int.negSucc 91991053, Int.ofNat 142066537, Int.negSucc 15780368, Int.ofNat 8746515, Int.negSucc 1890692,
    Int.ofNat 179386, Int.negSucc 114880, Int.negSucc 3308, Int.negSucc 3507, Int.negSucc 191, Int.negSucc 51, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 4176487433424705, Int.ofNat 7909074526292715, Int.negSucc 6763963389710836, Int.ofNat 5322595044549006, Int.negSucc 3884884184606005, Int.ofNat 2418748772404034, Int.negSucc 711756761093244, Int.negSucc 1183483409803806,
    Int.ofNat 2663324753019665, Int.negSucc 2961908347602994, Int.ofNat 1947715599937333, Int.negSucc 408168348541395, Int.negSucc 669560197583410, Int.ofNat 947957974377717, Int.negSucc 721402249471749, Int.ofNat 311256421807909,
    Int.ofNat 131893855748663, Int.negSucc 404036252396586, Int.ofNat 316039851901548, Int.ofNat 7049721705781, Int.negSucc 208372974417746, Int.ofNat 140083741861031, Int.ofNat 24735876957349, Int.negSucc 88854840400384,
    Int.ofNat 42182014227326, Int.ofNat 17888639900745, Int.negSucc 34352843517216, Int.ofNat 12747242797385, Int.ofNat 13052810714418, Int.negSucc 15687819487210, Int.ofNat 7980768092, Int.ofNat 10143746114666,
    Int.negSucc 5931148961766, Int.negSucc 3146760400166, Int.ofNat 6578187119714, Int.negSucc 1449964247881, Int.negSucc 3613100471449, Int.ofNat 1919371085939, Int.ofNat 1076143313102, Int.negSucc 913243354486,
    Int.negSucc 556846514938, Int.ofNat 742592224340, Int.ofNat 464445810839, Int.negSucc 771596217903, Int.negSucc 52882293349, Int.ofNat 288729541758, Int.negSucc 85610923371, Int.ofNat 101451818002,
    Int.negSucc 40976635768, Int.negSucc 74551184215, Int.ofNat 39671642835, Int.negSucc 10968371, Int.ofNat 12768347290, Int.negSucc 3971485894, Int.negSucc 5246890880, Int.ofNat 780906510,
    Int.negSucc 1608744238, Int.ofNat 1469017689, Int.negSucc 181155880, Int.ofNat 313993924, Int.negSucc 29369085, Int.ofNat 25036598, Int.negSucc 4381016, Int.ofNat 715212,
    Int.negSucc 327513, Int.negSucc 5730, Int.negSucc 11845, Int.negSucc 657, Int.negSucc 200, Int.negSucc 10, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 411253944063865, Int.negSucc 676231196301301, Int.ofNat 275920565411156, Int.ofNat 287592763263238, Int.negSucc 921339440254104, Int.ofNat 1538679849963860, Int.negSucc 2010919955453952, Int.ofNat 2134660321212616,
    Int.negSucc 1728710453613808, Int.ofNat 845026624918316, Int.ofNat 147406885877599, Int.negSucc 791432926946844, Int.ofNat 904015411133914, Int.negSucc 637541804830708, Int.ofNat 229866520392732, Int.ofNat 167007757826222,
    Int.negSucc 404036252396586, Int.ofNat 340321636558349, Int.negSucc 41756965928991, Int.negSucc 202016170079761, Int.ofNat 188228353909151, Int.negSucc 16931339716600, Int.negSucc 92903316589401, Int.ofNat 71038204477605,
    Int.ofNat 401605634614, Int.negSucc 36849022314200, Int.ofNat 26205645484679, Int.ofNat 2469707881337, Int.negSucc 18967132163101, Int.ofNat 9980351003962, Int.ofNat 6609774488322, Int.negSucc 10078779964066,
    Int.ofNat 2363264565321, Int.ofNat 5670760918938, Int.negSucc 5336127202191, Int.negSucc 859853425638, Int.ofNat 3454046565791, Int.negSucc 938355344300, Int.negSucc 1320466012802, Int.ofNat 352594609498,
    Int.ofNat 821848284686, Int.negSucc 6805789438, Int.negSucc 536781484202, Int.ofNat 218504406588, Int.negSucc 90831815681, Int.negSucc 139248617912, Int.ofNat 305838565418, Int.negSucc 55862139048,
    Int.negSucc 95694264584, Int.ofNat 20621387572, Int.negSucc 11434089631, Int.ofNat 29072505577, Int.negSucc 2086543581, Int.negSucc 4140197399, Int.negSucc 1265662750, Int.negSucc 3014567604,
    Int.ofNat 1884582036, Int.negSucc 377656042, Int.ofNat 621680305, Int.negSucc 50828532, Int.ofNat 65011250, Int.negSucc 9226121, Int.ofNat 2470028, Int.negSucc 861231,
    Int.negSucc 849, Int.negSucc 37177, Int.negSucc 2078, Int.negSucc 726, Int.negSucc 39, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 681445120511435, Int.negSucc 1382909959889040, Int.ofNat 1428540266587749, Int.negSucc 1461878320887471, Int.ofNat 1432235933871641, Int.negSucc 1285824979275450, Int.ofNat 976854574111562, Int.negSucc 498117476763455,
    Int.negSucc 77146851605721, Int.ofNat 581868849214108, Int.negSucc 834265638233440, Int.ofNat 761135735945636, Int.negSucc 451547774585550, Int.ofNat 66378655716172, Int.ofNat 255550790897380, Int.negSucc 407166720686652,
    Int.ofNat 316039851901548, Int.negSucc 41756965928991, Int.negSucc 196168076590000, Int.ofNat 212826060508330, Int.negSucc 51050868609060, Int.negSucc 87499039018750, Int.ofNat 92712342925599, Int.negSucc 19890332669590,
    Int.negSucc 34238104750202, Int.ofNat 35435386998790, Int.negSucc 8644443004749, Int.negSucc 15694876462328, Int.ofNat 17612844038869, Int.negSucc 694460415686, Int.negSucc 11358860113790, Int.ofNat 7815014866568,
    Int.ofNat 2435794632329, Int.negSucc 7113113734945, Int.ofNat 3312879947426, Int.ofNat 2819548725139, Int.negSucc 3650170821929, Int.negSucc 274323882604, Int.ofNat 1653673555591, Int.ofNat 20585954675,
    Int.negSucc 709591684486, Int.ofNat 179257929922, Int.ofNat 555642794945, Int.negSucc 595290534999, Int.negSucc 191105052815, Int.ofNat 438582796840, Int.negSucc 54794181182, Int.negSucc 43783460934,
    Int.negSucc 13888720089, Int.negSucc 45318062293, Int.ofNat 42545022957, Int.ofNat 3104880312, Int.ofNat 1910348240, Int.negSucc 3708184496, Int.negSucc 4892525945, Int.ofNat 1754618535,
    Int.negSucc 808253228, Int.ofNat 1092362787, Int.negSucc 85361611, Int.ofNat 153597755, Int.negSucc 17581735, Int.ofNat 7607077, Int.negSucc 2087417, Int.ofNat 48467,
    Int.negSucc 108624, Int.negSucc 6051, Int.negSucc 2457, Int.negSucc 140, Int.negSucc 20, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 264329593267264, Int.ofNat 505469263866510, Int.negSucc 434794683574725, Int.ofNat 309766766966588, Int.negSucc 129099403000007, Int.negSucc 100693045172423, Int.ofNat 352202552082032, Int.negSucc 575629059203255,
    Int.ofNat 701258779835708, Int.negSucc 669210948337120, Int.ofNat 470087281994350, Int.negSucc 165167331886661, Int.negSucc 138120209210282, Int.ofNat 341517747376426, Int.negSucc 378977534982326, Int.ofNat 239594631031224,
    Int.ofNat 7049721705781, Int.negSucc 202016170079761, Int.ofNat 212826060508330, Int.negSucc 64536709887291, Int.negSucc 82064235665220, Int.ofNat 106294270170250, Int.negSucc 37587102303725, Int.negSucc 28314319790413,
    Int.ofNat 41895895385899, Int.negSucc 18421585857474, Int.negSucc 9192229219171, Int.ofNat 19974565910416, Int.negSucc 9324007561688, Int.negSucc 8002086056309, Int.ofNat 11715459657675, Int.negSucc 2068980434061,
    Int.negSucc 6033807773030, Int.ofNat 6149171090809, Int.negSucc 77658840970, Int.negSucc 4440850964163, Int.ofNat 1907110261920, Int.ofNat 1641893271790, Int.negSucc 1180771879354, Int.negSucc 738143193614,
    Int.ofNat 893250673548, Int.ofNat 548663006410, Int.negSucc 868730826311, Int.negSucc 94087715729, Int.ofNat 332116365526, Int.negSucc 84724269259, Int.ofNat 117086551506, Int.negSucc 40196217778,
    Int.negSucc 96269740094, Int.ofNat 41352150325, Int.ofNat 5998169706, Int.ofNat 14730855677, Int.negSucc 4444912169, Int.negSucc 6450607499, Int.ofNat 555271593, Int.negSucc 1677896533,
    Int.ofNat 1671714117, Int.negSucc 149374478, Int.ofNat 330339433, Int.negSucc 30149926, Int.ofNat 21214047, Int.negSucc 4654027, Int.ofNat 275593, Int.negSucc 295861,
    Int.negSucc 16182, Int.negSucc 7777, Int.negSucc 466, Int.negSucc 72, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 194679402519469, Int.ofNat 400515596347238, Int.negSucc 430633453961506, Int.ofNat 474191789419071, Int.negSucc 517448173788664, Int.ofNat 543122450036304, Int.negSucc 527109470319407, Int.ofNat 449320855710808,
    Int.negSucc 299403838298650, Int.ofNat 93840131549018, Int.ofNat 123417233022432, Int.negSucc 289404476135093, Int.ofNat 350703600914338, Int.negSucc 285643589642969, Int.ofNat 117226561571748, Int.ofNat 81801137784951,
    Int.negSucc 208372974417746, Int.ofNat 188228353909151, Int.negSucc 51050868609060, Int.negSucc 82064235665220, Int.ofNat 111238562445605, Int.negSucc 47257823120253, Int.negSucc 23540530222247, Int.ofNat 45769534987056,
    Int.negSucc 26406357053291, Int.negSucc 3391587701064, Int.ofNat 19414283287170, Int.negSucc 15787609370025, Int.negSucc 1371312652837, Int.ofNat 13090018107344, Int.negSucc 7601226553033, Int.negSucc 3063568397412,
    Int.ofNat 7315322100221, Int.negSucc 3683815864971, Int.negSucc 2605073553882, Int.ofNat 3896994809565, Int.negSucc 439833586286, Int.negSucc 1859993090285, Int.ofNat 463655322888, Int.ofNat 1031007198397,
    Int.negSucc 98358739474, Int.negSucc 637270082207, Int.ofNat 264874611120, Int.negSucc 64683636280, Int.negSucc 187061746385, Int.ofNat 347792430921, Int.negSucc 36402159918, Int.negSucc 130033876687,
    Int.ofNat 18390842284, Int.negSucc 5663158492, Int.ofNat 32428930991, Int.negSucc 785679602, Int.negSucc 5829032536, Int.negSucc 1915665788, Int.negSucc 3213238753, Int.ofNat 2140298679,
    Int.negSucc 289647531, Int.ofNat 645237892, Int.negSucc 46305292, Int.ofNat 54048902, Int.negSucc 9508034, Int.ofNat 1085264, Int.negSucc 751850, Int.negSucc 39528,
    Int.negSucc 23099, Int.negSucc 1457, Int.negSucc 239, Int.negSucc 8, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 162623792650197, Int.negSucc 320023714584813, Int.ofNat 301967247143601, Int.negSucc 268998031881133, Int.ofNat 215553900086157, Int.negSucc 139338231295397, Int.ofNat 39530570997047, Int.ofNat 74958460856051,
    Int.negSucc 187443030568767, Int.ofNat 270391432376396, Int.negSucc 296401933373871, Int.ofNat 248080609734986, Int.negSucc 131852065056743, Int.negSucc 17677697766020, Int.ofNat 145943504200418, Int.negSucc 194538083621435,
    Int.ofNat 140083741861031, Int.negSucc 16931339716600, Int.negSucc 87499039018750, Int.ofNat 106294270170250, Int.negSucc 47257823120253, Int.negSucc 22066770465798, Int.ofNat 46983223248375, Int.negSucc 30806343121757,
    Int.ofNat 928293145799, Int.ofNat 18234926414895, Int.negSucc 18727630502988, Int.ofNat 4577828177077, Int.ofNat 11302869207861, Int.negSucc 12298578401272, Int.ofNat 946401987837, Int.ofNat 7554599342232,
    Int.negSucc 6421462440255, Int.ofNat 136810088322, Int.ofNat 4381641555816, Int.negSucc 3203570982680, Int.negSucc 1291216349108, Int.ofNat 2130265655128, Int.ofNat 340807219952, Int.negSucc 1026355533287,
    Int.ofNat 59112033245, Int.ofNat 725850006700, Int.negSucc 596070613965, Int.negSucc 304290672709, Int.ofNat 519605486981, Int.negSucc 17764453052, Int.negSucc 90664017019, Int.negSucc 16880046628,
    Int.negSucc 44448607512, Int.ofNat 47081982450, Int.ofNat 7949161262, Int.negSucc 272267274, Int.negSucc 4879522240, Int.negSucc 5463515506, Int.ofNat 2057480656, Int.negSucc 614772453,
    Int.ofNat 1137763836, Int.negSucc 63991236, Int.ofNat 126481161, Int.negSucc 17676279, Int.ofNat 3559501, Int.negSucc 1783147, Int.negSucc 87243, Int.negSucc 64511,
    Int.negSucc 4285, Int.negSucc 743, Int.negSucc 27, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41505922464852, Int.negSucc 88371504945402, Int.ofNat 105136214427140, Int.negSucc 130701639983034, Int.ofNat 163265779286449, Int.negSucc 196175532137960, Int.ofNat 222928952210661, Int.negSucc 231599948986635,
    Int.ofNat 213607711942256, Int.negSucc 160397308329559, Int.ofNat 76564505475471, Int.ofNat 24736181561242, Int.negSucc 114373437212423, Int.ofNat 163103099157061, Int.negSucc 148064017211375, Int.ofNat 73597470509809,
    Int.ofNat 24735876957349, Int.negSucc 92903316589401, Int.ofNat 92712342925599, Int.negSucc 37587102303725, Int.negSucc 23540530222247, Int.ofNat 46983223248375, Int.negSucc 31882849575661, Int.ofNat 3719381415139,
    Int.ofNat 16504753791279, Int.negSucc 19902563566045, Int.ofNat 8383550095086, Int.ofNat 7569445960635, Int.negSucc 14028617586599, Int.ofNat 5590507361810, Int.ofNat 6295997867419, Int.negSucc 8054702364829,
    Int.ofNat 2447397902343, Int.ofNat 3190886677982, Int.negSucc 4668250097737, Int.ofNat 493280066610, Int.ofNat 2671571119101, Int.negSucc 933709442981, Int.negSucc 1280793228604, Int.ofNat 879325174785,
    Int.ofNat 821549169019, Int.negSucc 972851438096, Int.negSucc 250195728584, Int.ofNat 480181436275, Int.negSucc 50310596094, Int.ofNat 62999995720, Int.negSucc 35998409160, Int.negSucc 109384438397,
    Int.ofNat 46374230006, Int.ofNat 16793028125, Int.ofNat 12540146106, Int.negSucc 6068078691, Int.negSucc 7925498168, Int.ofNat 832958000, Int.negSucc 1327616454, Int.ofNat 1789134075,
    Int.negSucc 83104575, Int.ofNat 272660065, Int.negSucc 29536083, Int.ofNat 10297125, Int.negSucc 3945437, Int.negSucc 170172, Int.negSucc 169732, Int.negSucc 11876,
    Int.negSucc 2175, Int.negSucc 81, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 83657365581949, Int.ofNat 166712414358775, Int.negSucc 163664238270350, Int.ofNat 157285443753803, Int.negSucc 144552506765935, Int.ofNat 123179729571132, Int.negSucc 90358957448094, Int.ofNat 45663134298208,
    Int.ofNat 8364231238192, Int.negSucc 64603072320190, Int.ofNat 110891744385891, Int.negSucc 133795275640802, Int.ofNat 121820617202257, Int.negSucc 74692525456554, Int.ofNat 5291802040451, Int.ofNat 58901761159360,
    Int.negSucc 88854840400384, Int.ofNat 71038204477605, Int.negSucc 19890332669590, Int.negSucc 28314319790413, Int.ofNat 45769534987056, Int.negSucc 30806343121757, Int.ofNat 3719381415139, Int.ofNat 15477451403143,
    Int.negSucc 20725156420286, Int.ofNat 11088267162245, Int.ofNat 4517916019588, Int.negSucc 13683938082074, Int.ofNat 9747988880213, Int.ofNat 3120095391432, Int.negSucc 9060085145031, Int.ofNat 4823334850887,
    Int.ofNat 1309880026678, Int.negSucc 4606955245064, Int.ofNat 2636131395516, Int.ofNat 1410030925046, Int.negSucc 2163265493858, Int.negSucc 219788821886, Int.ofNat 1390458840764, Int.ofNat 159581203833,
    Int.negSucc 959585103839, Int.ofNat 150767378718, Int.ofNat 165041844038, Int.negSucc 202023860737, Int.ofNat 311014766704, Int.negSucc 10767383884, Int.negSucc 173108746380, Int.ofNat 21677358939,
    Int.ofNat 13382731310, Int.ofNat 31891169270, Int.negSucc 2109725736, Int.negSucc 9100584412, Int.negSucc 1959852871, Int.negSucc 2724772153, Int.ofNat 2447033871, Int.negSucc 116967701,
    Int.ofNat 542006188, Int.negSucc 43315678, Int.ofNat 26964184, Int.negSucc 8134005, Int.negSucc 278507, Int.negSucc 421417, Int.negSucc 31073, Int.negSucc 5999,
    Int.negSucc 231, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 3455917026339, Int.negSucc 4410168393811, Int.negSucc 3273947530040, Int.ofNat 15821634884153, Int.negSucc 32842077263907, Int.ofNat 53114794724105, Int.negSucc 74217996335547, Int.ofNat 92776242411163,
    Int.negSucc 103407632085639, Int.ofNat 101617447492340, Int.negSucc 82577562161938, Int.ofNat 47587461086370, Int.negSucc 1093166025946, Int.negSucc 43063266129210, Int.ofNat 71412310800484, Int.negSucc 70760714566139,
    Int.ofNat 42182014227326, Int.ofNat 401605634614, Int.negSucc 34238104750202, Int.ofNat 41895895385899, Int.negSucc 26406357053291, Int.ofNat 928293145799, Int.ofNat 16504753791279, Int.negSucc 20725156420286,
    Int.ofNat 12298452227086, Int.ofNat 3321063078639, Int.negSucc 13530323774889, Int.ofNat 12024693212279, Int.negSucc 225304376219, Int.negSucc 9326241003039, Int.ofNat 7601814786335, Int.negSucc 360857237432,
    Int.negSucc 4330623104122, Int.ofNat 4115243692627, Int.negSucc 597935923838, Int.negSucc 2660609317835, Int.ofNat 1630297391894, Int.ofNat 1275362440703, Int.negSucc 1051174528827, Int.negSucc 506598177160,
    Int.ofNat 816481219577, Int.negSucc 341963150262, Int.negSucc 443390931143, Int.ofNat 558259976305, Int.ofNat 49664380442, Int.negSucc 184440910967, Int.negSucc 19776037748, Int.negSucc 18122651442,
    Int.ofNat 51268347456, Int.ofNat 9521058490, Int.negSucc 6316060587, Int.negSucc 6000488967, Int.negSucc 5105427361, Int.ofNat 2745380549, Int.negSucc 216884928, Int.ofNat 992486135,
    Int.negSucc 52854637, Int.ofNat 64836098, Int.negSucc 15584730, Int.negSucc 322907, Int.negSucc 988946, Int.negSucc 76877, Int.negSucc 15625, Int.negSucc 616,
    Int.negSucc 21, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38965159494907, Int.negSucc 77746343626521, Int.ofNat 79117401065236, Int.negSucc 79259594117131, Int.ofNat 79206452273774, Int.negSucc 75424681972736, Int.ofNat 68286833300138, Int.negSucc 54415616844965,
    Int.ofNat 34887846481721, Int.negSucc 9056219190319, Int.negSucc 18780222988435, Int.ofNat 43988861383177, Int.negSucc 59480837228904, Int.ofNat 59163739453781, Int.negSucc 42189538137140, Int.ofNat 12133286642307,
    Int.ofNat 17888639900745, Int.negSucc 36849022314200, Int.ofNat 35435386998790, Int.negSucc 18421585857474, Int.negSucc 3391587701064, Int.ofNat 18234926414895, Int.negSucc 19902563566045, Int.ofNat 11088267162245,
    Int.ofNat 3321063078639, Int.negSucc 13707357799650, Int.ofNat 12552036142947, Int.negSucc 1857254172145, Int.negSucc 8552811875774, Int.ofNat 9597711250098, Int.negSucc 1887778132545, Int.negSucc 4414681580434,
    Int.ofNat 4666955724223, Int.negSucc 1892273659403, Int.negSucc 2146823670692, Int.ofNat 2937962341549, Int.ofNat 460715678501, Int.negSucc 1959121959651, Int.ofNat 265010029482, Int.ofNat 1308907818236,
    Int.negSucc 860804087700, Int.negSucc 586718758289, Int.ofNat 679455059220, Int.ofNat 73169801543, Int.negSucc 94094808171, Int.negSucc 47802273586, Int.negSucc 86334002280, Int.ofNat 57955342873,
    Int.ofNat 27204586276, Int.ofNat 3686561248, Int.negSucc 9560068517, Int.negSucc 8530874659, Int.ofNat 2076702290, Int.negSucc 511092561, Int.ofNat 1667969687, Int.negSucc 45390846,
    Int.ofNat 144441887, Int.negSucc 27623086, Int.ofNat 1836, Int.negSucc 2196736, Int.negSucc 180095, Int.negSucc 38472, Int.negSucc 1553, Int.negSucc 55,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13221518215216, Int.ofNat 25266883491707, Int.negSucc 22189578662670, Int.ofNat 16563728288638, Int.negSucc 8873876361435, Int.negSucc 1483300144073, Int.ofNat 13319775030163, Int.negSucc 26505853368898,
    Int.ofNat 38340485585130, Int.negSucc 47460523258096, Int.ofNat 50035139271804, Int.negSucc 44913934914694, Int.ofNat 30521163287810, Int.negSucc 9810767875817, Int.negSucc 12570640648576, Int.ofNat 29369582163670,
    Int.negSucc 34352843517216, Int.ofNat 26205645484679, Int.negSucc 8644443004749, Int.negSucc 9192229219171, Int.ofNat 19414283287170, Int.negSucc 18727630502988, Int.ofNat 8383550095086, Int.ofNat 4517916019588,
    Int.negSucc 13530323774889, Int.ofNat 12552036142947, Int.negSucc 2135993363826, Int.negSucc 7516832730981, Int.ofNat 10002343322212, Int.negSucc 3580522258876, Int.negSucc 4075179239108, Int.ofNat 4925218453510,
    Int.negSucc 2359991915816, Int.negSucc 1046710394430, Int.ofNat 2953708194509, Int.negSucc 798081211268, Int.negSucc 1770455595050, Int.ofNat 1143128894069, Int.ofNat 1098845061888, Int.negSucc 1228273893303,
    Int.negSucc 368285390750, Int.ofNat 597219256396, Int.negSucc 50600121719, Int.ofNat 108521681310, Int.negSucc 19069753153, Int.negSucc 180129352138, Int.ofNat 37700927718, Int.ofNat 42270214811,
    Int.ofNat 23003357027, Int.negSucc 9236418444, Int.negSucc 12424778541, Int.negSucc 296189552, Int.negSucc 1249762891, Int.ofNat 2552582151, Int.negSucc 1282282, Int.ofNat 299973498,
    Int.negSucc 44922601, Int.ofNat 1485199, Int.negSucc 4625096, Int.negSucc 399997, Int.negSucc 89669, Int.negSucc 3704, Int.negSucc 134, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16111295302818, Int.ofNat 32843558335294, Int.negSucc 34023616574654, Int.ofNat 36143159160233, Int.negSucc 38099232538857, Int.ofNat 39982305263582, Int.negSucc 40144230674101, Int.ofNat 38518450930625,
    Int.negSucc 33214830658170, Int.ofNat 24728335904516, Int.negSucc 12159093295591, Int.negSucc 2135081851717, Int.ofNat 16576024688661, Int.negSucc 27019868418992, Int.ofNat 30573969079053, Int.negSucc 25622531663335,
    Int.ofNat 12747242797385, Int.ofNat 2469707881337, Int.negSucc 15694876462328, Int.ofNat 19974565910416, Int.negSucc 15787609370025, Int.ofNat 4577828177077, Int.ofNat 7569445960635, Int.negSucc 13683938082074,
    Int.ofNat 12024693212279, Int.negSucc 1857254172145, Int.negSucc 7516832730981, Int.ofNat 9831514488485, Int.negSucc 4897666437390, Int.negSucc 3023515873844, Int.ofNat 5483863818190, Int.negSucc 2976137373802,
    Int.negSucc 185236464728, Int.ofNat 2294277942671, Int.negSucc 1956695471804, Int.negSucc 571416473552, Int.ofNat 1862700754578, Int.ofNat 57143366846, Int.negSucc 1357528719772, Int.ofNat 330820849809,
    Int.ofNat 325766459604, Int.negSucc 385259807196, Int.ofNat 376927988928, Int.ofNat 92234675559, Int.negSucc 264661327937, Int.negSucc 15001435748, Int.ofNat 39370100778, Int.ofNat 49824771852,
    Int.negSucc 694840070, Int.negSucc 15112041298, Int.negSucc 4911149492, Int.negSucc 2833807856, Int.ofNat 3501088142, Int.ofNat 101369623, Int.ofNat 583380336, Int.negSucc 66020815,
    Int.ofNat 5858033, Int.negSucc 9241768, Int.negSucc 843251, Int.negSucc 198073, Int.negSucc 8368, Int.negSucc 309, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11957592768326, Int.negSucc 23360817671762, Int.ofNat 22355032474011, Int.negSucc 20116815389191, Int.ofNat 17040359836168, Int.negSucc 12526290074389, Int.ofNat 6732430531858, Int.ofNat 221832406833,
    Int.negSucc 8201152627988, Int.ofNat 15706688829640, Int.negSucc 22496088670026, Int.ofNat 25617718319382, Int.negSucc 25469606488558, Int.ofNat 19261885858072, Int.negSucc 9875776905523, Int.negSucc 2718525143332,
    Int.ofNat 13052810714418, Int.negSucc 18967132163101, Int.ofNat 17612844038869, Int.negSucc 9324007561688, Int.negSucc 1371312652837, Int.ofNat 11302869207861, Int.negSucc 14028617586599, Int.ofNat 9747988880213,
    Int.negSucc 225304376219, Int.negSucc 8552811875774, Int.ofNat 10002343322212, Int.negSucc 4897666437390, Int.negSucc 2393578812891, Int.ofNat 6085040392870, Int.negSucc 4032538589070, Int.negSucc 12385018708,
    Int.ofNat 2086921007458, Int.negSucc 2496085945674, Int.ofNat 678009687508, Int.ofNat 2148310163370, Int.negSucc 1299035714751, Int.negSucc 1206768289916, Int.ofNat 1293300115573, Int.negSucc 62915692196,
    Int.negSucc 851639834230, Int.ofNat 630910995220, Int.ofNat 256360617195, Int.negSucc 294336726954, Int.negSucc 84873730547, Int.ofNat 2289505090, Int.ofNat 75751093050, Int.ofNat 19254184962,
    Int.negSucc 13523600370, Int.negSucc 11559690983, Int.negSucc 5794532483, Int.ofNat 4157348019, Int.ofNat 274271569, Int.ofNat 1066202703, Int.negSucc 84977502, Int.ofNat 16462550,
    Int.negSucc 17546989, Int.negSucc 1689093, Int.negSucc 415101, Int.negSucc 17932, Int.negSucc 675, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5017863195969, Int.negSucc 10840727418690, Int.ofNat 11392415381330, Int.negSucc 13460452126300, Int.ofNat 15034444664756, Int.negSucc 17742098840551, Int.ofNat 19347007571609, Int.negSucc 21215881708761,
    Int.ofNat 20982166821653, Int.negSucc 19744798448492, Int.ofNat 15591789275683, Int.negSucc 9704036298888, Int.ofNat 1745748945605, Int.ofNat 6566841452160, Int.negSucc 13386852923755, Int.ofNat 17177498560556,
    Int.negSucc 15687819487210, Int.ofNat 9980351003962, Int.negSucc 694460415686, Int.negSucc 8002086056309, Int.ofNat 13090018107344, Int.negSucc 12298578401272, Int.ofNat 5590507361810, Int.ofNat 3120095391432,
    Int.negSucc 9326241003039, Int.ofNat 9597711250098, Int.negSucc 3580522258876, Int.negSucc 3023515873844, Int.ofNat 6085040392870, Int.negSucc 4605959795673, Int.negSucc 207066565951, Int.ofNat 2551116455320,
    Int.negSucc 2358474775823, Int.ofNat 1098838034834, Int.ofNat 1868101323878, Int.negSucc 2153052795360, Int.negSucc 746804709088, Int.ofNat 2018911022227, Int.negSucc 514689963557, Int.negSucc 1209136037228,
    Int.ofNat 811445140795, Int.ofNat 371423427923, Int.negSucc 239903825854, Int.negSucc 129964434598, Int.negSucc 75899180272, Int.ofNat 84942898934, Int.ofNat 49696427656, Int.negSucc 3360151886,
    Int.negSucc 18669601038, Int.negSucc 10695431077, Int.ofNat 3890392349, Int.ofNat 498084564, Int.ofNat 1836625280, Int.negSucc 88422339, Int.ofNat 39070627, Int.negSucc 31692554,
    Int.negSucc 3217788, Int.negSucc 826104, Int.negSucc 36483, Int.negSucc 1397, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8015762864750, Int.ofNat 15983163020619, Int.negSucc 15630975786329, Int.ofNat 15089467683924, Int.negSucc 14001578842154, Int.ofNat 12486574785355, Int.negSucc 10057519997824, Int.ofNat 6996063585590,
    Int.negSucc 2868475809510, Int.negSucc 1662305485151, Int.ofNat 6622121563822, Int.negSucc 10885478914459, Int.ofNat 13851681409810, Int.negSucc 14495456773579, Int.ofNat 12103441390440, Int.negSucc 7167060499345,
    Int.ofNat 7980768092, Int.ofNat 6609774488322, Int.negSucc 11358860113790, Int.ofNat 11715459657675, Int.negSucc 7601226553033, Int.ofNat 946401987837, Int.ofNat 6295997867419, Int.negSucc 9060085145031,
    Int.ofNat 7601814786335, Int.negSucc 1887778132545, Int.negSucc 4075179239108, Int.ofNat 5483863818190, Int.negSucc 4032538589070, Int.negSucc 207066565951, Int.ofNat 2885968453556, Int.negSucc 2024992698911,
    Int.ofNat 770793688893, Int.ofNat 1218177899518, Int.negSucc 2095661902952, Int.negSucc 18326263945, Int.ofNat 2061712916082, Int.negSucc 1024840516392, Int.negSucc 1170209482432, Int.ofNat 923184770015,
    Int.ofNat 294265778004, Int.negSucc 112726078751, Int.negSucc 89835764069, Int.negSucc 183728942724, Int.ofNat 56769739280, Int.ofNat 83228896866, Int.ofNat 20081778402, Int.negSucc 22929109339,
    Int.negSucc 17955331547, Int.ofNat 1792141837, Int.ofNat 697706588, Int.ofNat 2989519686, Int.negSucc 52818818, Int.ofNat 82635063, Int.negSucc 54511506, Int.negSucc 5834978,
    Int.negSucc 1562577, Int.negSucc 70535, Int.negSucc 2747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 579543119744, Int.ofNat 1175770876442, Int.negSucc 2013014669105, Int.ofNat 2833517315444, Int.negSucc 4487252074508, Int.ofNat 5922254225430, Int.negSucc 8105548427215, Int.ofNat 9594307669724,
    Int.negSucc 11486717193628, Int.ofNat 11890526129285, Int.negSucc 12077731012241, Int.ofNat 10012945099259, Int.negSucc 7279195702192, Int.ofNat 2532441407459, Int.ofNat 2316853378174, Int.negSucc 7013422684139,
    Int.ofNat 10143746114666, Int.negSucc 10078779964066, Int.ofNat 7815014866568, Int.negSucc 2068980434061, Int.negSucc 3063568397412, Int.ofNat 7554599342232, Int.negSucc 8054702364829, Int.ofNat 4823334850887,
    Int.negSucc 360857237432, Int.negSucc 4414681580434, Int.ofNat 4925218453510, Int.negSucc 2976137373802, Int.negSucc 12385018708, Int.ofNat 2551116455320, Int.negSucc 2024992698911, Int.ofNat 504173134678,
    Int.ofNat 681997660205, Int.negSucc 1507030685024, Int.ofNat 777068238469, Int.ofNat 1410411335240, Int.negSucc 1585566586127, Int.negSucc 601566598189, Int.ofNat 1023224736237, Int.negSucc 82616606122,
    Int.ofNat 34512004220, Int.ofNat 90373519088, Int.negSucc 290620157263, Int.negSucc 27681525284, Int.ofNat 106117528539, Int.ofNat 60484258348, Int.negSucc 19537054651, Int.negSucc 27639158237,
    Int.negSucc 3218819053, Int.ofNat 724796353, Int.ofNat 4608819058, Int.ofNat 56599030, Int.ofNat 159576459, Int.negSucc 89380464, Int.negSucc 10079395, Int.negSucc 2811320,
    Int.negSucc 129694, Int.negSucc 5140, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 5011491250754, Int.negSucc 10488618297479, Int.ofNat 10064094018194, Int.negSucc 10477652171906, Int.ofNat 9936132210238, Int.negSucc 9946862601430, Int.ofNat 8914756131026, Int.negSucc 7977683808523,
    Int.ofNat 6029370721291, Int.negSucc 3698019749262, Int.ofNat 801620370741, Int.ofNat 2637666050222, Int.negSucc 5472953127340, Int.ofNat 8387429494988, Int.negSucc 9033829098100, Int.ofNat 9008517822737,
    Int.negSucc 5931148961766, Int.ofNat 2363264565321, Int.ofNat 2435794632329, Int.negSucc 6033807773030, Int.ofNat 7315322100221, Int.negSucc 6421462440255, Int.ofNat 2447397902343, Int.ofNat 1309880026678,
    Int.negSucc 4330623104122, Int.ofNat 4666955724223, Int.negSucc 2359991915816, Int.negSucc 185236464728, Int.ofNat 2086921007458, Int.negSucc 2358474775823, Int.ofNat 770793688893, Int.ofNat 681997660205,
    Int.negSucc 1177560011444, Int.ofNat 1307486624554, Int.ofNat 564358762584, Int.negSucc 2110945680016, Int.ofNat 329176362294, Int.ofNat 1160903564508, Int.negSucc 746855541535, Int.ofNat 137284906104,
    Int.ofNat 428333125043, Int.negSucc 358557713044, Int.negSucc 176971630153, Int.ofNat 102291249366, Int.ofNat 118886541385, Int.negSucc 3333149331, Int.negSucc 39305741471, Int.negSucc 12166017774,
    Int.ofNat 363055792, Int.ofNat 6744321050, Int.ofNat 283424248, Int.ofNat 285078106, Int.negSucc 139845056, Int.negSucc 16597606, Int.negSucc 4814405, Int.negSucc 226964,
    Int.negSucc 9157, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1179981859398, Int.ofNat 2491339410381, Int.negSucc 1837556659932, Int.ofNat 1468591363910, Int.negSucc 240935510703, Int.negSucc 614552681529, Int.ofNat 2396738468292, Int.negSucc 3596025631918,
    Int.ofNat 5631939043414, Int.negSucc 6697030672670, Int.ofNat 8196463546109, Int.negSucc 8240359622432, Int.ofNat 8053506817183, Int.negSucc 6232791751334, Int.ofNat 3736483841600, Int.negSucc 394371726628,
    Int.negSucc 3146760400166, Int.ofNat 5670760918938, Int.negSucc 7113113734945, Int.ofNat 6149171090809, Int.negSucc 3683815864971, Int.ofNat 136810088322, Int.ofNat 3190886677982, Int.negSucc 4606955245064,
    Int.ofNat 4115243692627, Int.negSucc 1892273659403, Int.negSucc 1046710394430, Int.ofNat 2294277942671, Int.negSucc 2496085945674, Int.ofNat 1098838034834, Int.ofNat 1218177899518, Int.negSucc 1507030685024,
    Int.ofNat 1307486624554, Int.ofNat 182102671608, Int.negSucc 2440279812891, Int.ofNat 1195387426404, Int.ofNat 1322743853450, Int.negSucc 1532188785286, Int.ofNat 161230076529, Int.ofNat 881640761326,
    Int.negSucc 362162091098, Int.negSucc 382059460578, Int.ofNat 60502861715, Int.ofNat 192491997722, Int.ofNat 29299784032, Int.negSucc 52008031683, Int.negSucc 25681658785, Int.negSucc 630615420,
    Int.ofNat 9388073496, Int.ofNat 672792079, Int.ofNat 474903574, Int.negSucc 208981709, Int.negSucc 26070133, Int.negSucc 7852524, Int.negSucc 378274, Int.negSucc 15539,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3308791317675, Int.ofNat 6750814645029, Int.negSucc 6811248748588, Int.ofNat 7085180469608, Int.negSucc 7249806164636, Int.ofNat 7461785659940, Int.negSucc 7483345096115, Int.ofNat 7273976045624,
    Int.negSucc 6762275071810, Int.ofNat 5705236760620, Int.negSucc 4291365163470, Int.ofNat 2208795863442, Int.ofNat 47858518178, Int.negSucc 2571167289182, Int.ofNat 4728160960135, Int.negSucc 6134619509149,
    Int.ofNat 6578187119714, Int.negSucc 5336127202191, Int.ofNat 3312879947426, Int.negSucc 77658840970, Int.negSucc 2605073553882, Int.ofNat 4381641555816, Int.negSucc 4668250097737, Int.ofNat 2636131395516,
    Int.negSucc 597935923838, Int.negSucc 2146823670692, Int.ofNat 2953708194509, Int.negSucc 1956695471804, Int.ofNat 678009687508, Int.ofNat 1868101323878, Int.negSucc 2095661902952, Int.ofNat 777068238469,
    Int.ofNat 564358762584, Int.negSucc 2440279812891, Int.ofNat 1547841024591, Int.ofNat 1437048062534, Int.negSucc 2171101831755, Int.ofNat 124958844551, Int.ofNat 1349364854207, Int.negSucc 305585389580,
    Int.negSucc 614219558027, Int.negSucc 18363970535, Int.ofNat 274461658510, Int.ofNat 78344701376, Int.negSucc 64488480668, Int.negSucc 43652874064, Int.negSucc 2448029804, Int.ofNat 12457411275,
    Int.ofNat 1259148448, Int.ofNat 741573960, Int.negSucc 298546452, Int.negSucc 39081351, Int.negSucc 12205381, Int.negSucc 600788, Int.negSucc 25137, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2060529053027, Int.negSucc 4093308439702, Int.ofNat 3846662357917, Int.negSucc 3501726017968, Int.ofNat 2960208607115, Int.negSucc 2202617415587, Int.ofNat 1332483987170, Int.negSucc 93685513865,
    Int.negSucc 1035202917851, Int.ofNat 2637517869946, Int.negSucc 3691435504297, Int.ofNat 5171786302666, Int.negSucc 5489722115252, Int.ofNat 6007999250706, Int.negSucc 4917614406890, Int.ofNat 3799020901751,
    Int.negSucc 1449964247881, Int.negSucc 859853425638, Int.ofNat 2819548725139, Int.negSucc 4440850964163, Int.ofNat 3896994809565, Int.negSucc 3203570982680, Int.ofNat 493280066610, Int.ofNat 1410030925046,
    Int.negSucc 2660609317835, Int.ofNat 2937962341549, Int.negSucc 798081211268, Int.negSucc 571416473552, Int.ofNat 2148310163370, Int.negSucc 2153052795360, Int.negSucc 18326263945, Int.ofNat 1410411335240,
    Int.negSucc 2110945680016, Int.ofNat 1195387426404, Int.ofNat 1437048062534, Int.negSucc 2417299919761, Int.ofNat 83548480910, Int.ofNat 1702834655868, Int.negSucc 223993711904, Int.negSucc 830202059596,
    Int.negSucc 118023884909, Int.ofNat 354895694600, Int.ofNat 138790834216, Int.negSucc 75515089070, Int.negSucc 64971069717, Int.negSucc 5133024363, Int.ofNat 15791160813, Int.ofNat 2051173103,
    Int.ofNat 1089355398, Int.negSucc 408057443, Int.negSucc 55942037, Int.negSucc 18087662, Int.negSucc 909765, Int.negSucc 38782, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1663332781032, Int.negSucc 2853036539790, Int.ofNat 3541443631753, Int.negSucc 3256779956408, Int.ofNat 4117394106196, Int.negSucc 3932286679676, Int.ofNat 4818757663928, Int.negSucc 4564458479486,
    Int.ofNat 5186739732367, Int.negSucc 4624556631113, Int.ofNat 4578574351048, Int.negSucc 3513025171414, Int.ofNat 2486812949960, Int.negSucc 1030877305129, Int.negSucc 794284912252, Int.ofNat 1956564195204,
    Int.negSucc 3613100471449, Int.ofNat 3454046565791, Int.negSucc 3650170821929, Int.ofNat 1907110261920, Int.negSucc 439833586286, Int.negSucc 1291216349108, Int.ofNat 2671571119101, Int.negSucc 2163265493858,
    Int.ofNat 1630297391894, Int.ofNat 460715678501, Int.negSucc 1770455595050, Int.ofNat 1862700754578, Int.negSucc 1299035714751, Int.negSucc 746804709088, Int.ofNat 2061712916082, Int.negSucc 1585566586127,
    Int.ofNat 329176362294, Int.ofNat 1322743853450, Int.negSucc 2171101831755, Int.ofNat 83548480910, Int.ofNat 1834584561218, Int.negSucc 165959445949, Int.negSucc 983695278457, Int.negSucc 210484262790,
    Int.ofNat 422740976893, Int.ofNat 200868106767, Int.negSucc 84213994548, Int.negSucc 87508011127, Int.negSucc 8502747378, Int.ofNat 19162194126, Int.ofNat 3018207398, Int.ofNat 1509258306,
    Int.negSucc 534040491, Int.negSucc 76495637, Int.negSucc 25567605, Int.negSucc 1314105, Int.negSucc 57096, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1751629874779, Int.ofNat 3638702069082, Int.negSucc 3420719141208, Int.ofNat 3409679675339, Int.negSucc 3119351902300, Int.ofNat 2847200200086, Int.negSucc 2460546811684, Int.ofNat 1798793695249,
    Int.negSucc 1305644600173, Int.ofNat 204856344671, Int.ofNat 310077750616, Int.negSucc 1673978282712, Int.ofNat 1956721483602, Int.negSucc 3078117906190, Int.ofNat 2764378022540, Int.negSucc 2966136440322,
    Int.ofNat 1919371085939, Int.negSucc 938355344300, Int.negSucc 274323882604, Int.ofNat 1641893271790, Int.negSucc 1859993090285, Int.ofNat 2130265655128, Int.negSucc 933709442981, Int.negSucc 219788821886,
    Int.ofNat 1275362440703, Int.negSucc 1959121959651, Int.ofNat 1143128894069, Int.ofNat 57143366846, Int.negSucc 1206768289916, Int.ofNat 2018911022227, Int.negSucc 1024840516392, Int.negSucc 601566598189,
    Int.ofNat 1160903564508, Int.negSucc 1532188785286, Int.ofNat 124958844551, Int.ofNat 1702834655868, Int.negSucc 165959445949, Int.negSucc 1039275458410, Int.negSucc 266175117332, Int.ofNat 468046791497,
    Int.ofNat 252193247691, Int.negSucc 90235499837, Int.negSucc 108388695408, Int.negSucc 12128928649, Int.ofNat 22304552762, Int.ofNat 4083739458, Int.ofNat 1975819737, Int.negSucc 669697621,
    Int.negSucc 99960059, Int.negSucc 34485527, Int.negSucc 1811334, Int.negSucc 80244, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 279296684322, Int.ofNat 200965969174, Int.negSucc 695470652480, Int.ofNat 460082656780, Int.negSucc 1085541039894, Int.ofNat 942870990881, Int.negSucc 1646415782564, Int.ofNat 1540024638502,
    Int.negSucc 2185220514057, Int.ofNat 2017857477689, Int.negSucc 2373113770271, Int.ofNat 2025685566812, Int.negSucc 1842617555763, Int.ofNat 1267837459540, Int.negSucc 498333895315, Int.negSucc 127786248412,
    Int.ofNat 1076143313102, Int.negSucc 1320466012802, Int.ofNat 1653673555591, Int.negSucc 1180771879354, Int.ofNat 463655322888, Int.ofNat 340807219952, Int.negSucc 1280793228604, Int.ofNat 1390458840764,
    Int.negSucc 1051174528827, Int.ofNat 265010029482, Int.ofNat 1098845061888, Int.negSucc 1357528719772, Int.ofNat 1293300115573, Int.negSucc 514689963557, Int.negSucc 1170209482432, Int.ofNat 1023224736237,
    Int.negSucc 746855541535, Int.ofNat 161230076529, Int.ofNat 1349364854207, Int.negSucc 223993711904, Int.negSucc 983695278457, Int.negSucc 266175117332, Int.ofNat 483960596452, Int.ofNat 281301109155,
    Int.negSucc 93670142590, Int.negSucc 124535110176, Int.negSucc 15405824692, Int.ofNat 24948969856, Int.ofNat 5130632621, Int.ofNat 2447458083, Int.negSucc 805209382, Int.negSucc 124866214,
    Int.negSucc 44397835, Int.negSucc 2383335, Int.negSucc 107696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 752537028766, Int.negSucc 1562634716691, Int.ofNat 1502497923300, Int.negSucc 1531211898563, Int.ofNat 1467137271653, Int.negSucc 1415447844205, Int.ofNat 1321426289917, Int.negSucc 1126146275714,
    Int.ofNat 964061385964, Int.negSucc 588470737122, Int.ofNat 339824489284, Int.ofNat 158645003771, Int.negSucc 443130856092, Int.ofNat 851326639733, Int.negSucc 1023743470474, Int.ofNat 1022539154335,
    Int.negSucc 913243354486, Int.ofNat 352594609498, Int.ofNat 20585954675, Int.negSucc 738143193614, Int.ofNat 1031007198397, Int.negSucc 1026355533287, Int.ofNat 879325174785, Int.ofNat 159581203833,
    Int.negSucc 506598177160, Int.ofNat 1308907818236, Int.negSucc 1228273893303, Int.ofNat 330820849809, Int.negSucc 62915692196, Int.negSucc 1209136037228, Int.ofNat 923184770015, Int.negSucc 82616606122,
    Int.ofNat 137284906104, Int.ofNat 881640761326, Int.negSucc 305585389580, Int.negSucc 830202059596, Int.negSucc 210484262790, Int.ofNat 468046791497, Int.ofNat 281301109155, Int.negSucc 94772902955,
    Int.negSucc 133351160674, Int.negSucc 17697839346, Int.ofNat 26858805574, Int.ofNat 6019568511, Int.ofNat 2871428958, Int.negSucc 928749344, Int.negSucc 149143812, Int.negSucc 54573391,
    Int.negSucc 2994446, Int.negSucc 138072, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 62871278556, Int.ofNat 100496734120, Int.negSucc 82725698984, Int.ofNat 394185372, Int.ofNat 43158490098, Int.negSucc 193674666660, Int.ofNat 234044412622, Int.negSucc 451008397808,
    Int.ofNat 435947736581, Int.negSucc 687169074590, Int.ofNat 540637619212, Int.negSucc 750247021342, Int.ofNat 408597761113, Int.negSucc 474000383605, Int.negSucc 21384747494, Int.ofNat 159514053156,
    Int.negSucc 556846514938, Int.ofNat 821848284686, Int.negSucc 709591684486, Int.ofNat 893250673548, Int.negSucc 98358739474, Int.ofNat 59112033245, Int.ofNat 821549169019, Int.negSucc 959585103839,
    Int.ofNat 816481219577, Int.negSucc 860804087700, Int.negSucc 368285390750, Int.ofNat 325766459604, Int.negSucc 851639834230, Int.ofNat 811445140795, Int.ofNat 294265778004, Int.ofNat 34512004220,
    Int.ofNat 428333125043, Int.negSucc 362162091098, Int.negSucc 614219558027, Int.negSucc 118023884909, Int.ofNat 422740976893, Int.ofNat 252193247691, Int.negSucc 93670142590, Int.negSucc 133351160674,
    Int.negSucc 18521955571, Int.ofNat 27859735766, Int.ofNat 6617482603, Int.ofNat 3192977111, Int.negSucc 1028103660, Int.negSucc 170371651, Int.negSucc 64060205, Int.negSucc 3593336,
    Int.negSucc 169138, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 252235310528, Int.ofNat 158039608396, Int.negSucc 499553051648, Int.ofNat 147243955883, Int.negSucc 473551248677, Int.ofNat 111639535985, Int.negSucc 394131917736, Int.ofNat 27587004053,
    Int.negSucc 216741997946, Int.negSucc 123182369876, Int.ofNat 87512702276, Int.negSucc 321499934770, Int.ofNat 477691269697, Int.negSucc 471696463676, Int.ofNat 786297777416, Int.negSucc 405358892180,
    Int.ofNat 742592224340, Int.negSucc 6805789438, Int.ofNat 179257929922, Int.ofNat 548663006410, Int.negSucc 637270082207, Int.ofNat 725850006700, Int.negSucc 972851438096, Int.ofNat 150767378718,
    Int.negSucc 341963150262, Int.negSucc 586718758289, Int.ofNat 597219256396, Int.negSucc 385259807196, Int.ofNat 630910995220, Int.ofNat 371423427923, Int.negSucc 112726078751, Int.ofNat 90373519088,
    Int.negSucc 358557713044, Int.negSucc 382059460578, Int.negSucc 18363970535, Int.ofNat 354895694600, Int.ofNat 200868106767, Int.negSucc 90235499837, Int.negSucc 124535110176, Int.negSucc 17697839346,
    Int.ofNat 27859735766, Int.ofNat 6828441800, Int.ofNat 3366654474, Int.negSucc 1092604757, Int.negSucc 186160826, Int.negSucc 71821828, Int.negSucc 4119190, Int.negSucc 198015,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 148614068607, Int.ofNat 302117079835, Int.negSucc 304036575496, Int.ofNat 355752159313, Int.negSucc 321786813853, Int.ofNat 457563847054, Int.negSucc 340314555585, Int.ofNat 587989703818,
    Int.negSucc 336745304809, Int.ofNat 698880115315, Int.negSucc 272464396852, Int.ofNat 704054911771, Int.negSucc 104573712647, Int.ofNat 499297063814, Int.ofNat 172889569027, Int.ofNat 40052208081,
    Int.ofNat 464445810839, Int.negSucc 536781484202, Int.ofNat 555642794945, Int.negSucc 868730826311, Int.ofNat 264874611120, Int.negSucc 596070613965, Int.negSucc 250195728584, Int.ofNat 165041844038,
    Int.negSucc 443390931143, Int.ofNat 679455059220, Int.negSucc 50600121719, Int.ofNat 376927988928, Int.ofNat 256360617195, Int.negSucc 239903825854, Int.negSucc 89835764069, Int.negSucc 290620157263,
    Int.negSucc 176971630153, Int.ofNat 60502861715, Int.ofNat 274461658510, Int.ofNat 138790834216, Int.negSucc 84213994548, Int.negSucc 108388695408, Int.negSucc 15405824692, Int.ofNat 26858805574,
    Int.ofNat 6617482603, Int.ofNat 3366654474, Int.negSucc 1114967608, Int.negSucc 194590965, Int.negSucc 76919567, Int.negSucc 4511494, Int.negSucc 221589, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 317348824741, Int.negSucc 127914799408, Int.ofNat 626783617401, Int.negSucc 101259381119, Int.ofNat 595471472597, Int.negSucc 43993494559, Int.ofNat 518849079613, Int.ofNat 49002508711,
    Int.ofNat 365432662411, Int.ofNat 176795200587, Int.ofNat 109246847393, Int.ofNat 319537223103, Int.negSucc 238961198152, Int.ofNat 424723369428, Int.negSucc 591436789784, Int.ofNat 410998584891,
    Int.negSucc 771596217903, Int.ofNat 218504406588, Int.negSucc 595290534999, Int.negSucc 94087715729, Int.negSucc 64683636280, Int.negSucc 304290672709, Int.ofNat 480181436275, Int.negSucc 202023860737,
    Int.ofNat 558259976305, Int.ofNat 73169801543, Int.ofNat 108521681310, Int.ofNat 92234675559, Int.negSucc 294336726954, Int.negSucc 129964434598, Int.negSucc 183728942724, Int.negSucc 27681525284,
    Int.ofNat 102291249366, Int.ofNat 192491997722, Int.ofNat 78344701376, Int.negSucc 75515089070, Int.negSucc 87508011127, Int.negSucc 12128928649, Int.ofNat 24948969856, Int.ofNat 6019568511,
    Int.ofNat 3192977111, Int.negSucc 1092604757, Int.negSucc 194590965, Int.negSucc 78697369, Int.negSucc 4721330, Int.negSucc 237048, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 129997776488, Int.negSucc 38186299634, Int.ofNat 269054917710, Int.negSucc 93055249540, Int.ofNat 293821466669, Int.negSucc 201388732613, Int.ofNat 326156801189, Int.negSucc 354425430419,
    Int.ofNat 350140414023, Int.negSucc 525118778658, Int.ofNat 341326299966, Int.negSucc 657121993545, Int.ofNat 272343311685, Int.negSucc 666583739275, Int.ofNat 130734873664, Int.negSucc 476404819194,
    Int.negSucc 52882293349, Int.negSucc 90831815681, Int.negSucc 191105052815, Int.ofNat 332116365526, Int.negSucc 187061746385, Int.ofNat 519605486981, Int.negSucc 50310596094, Int.ofNat 311014766704,
    Int.ofNat 49664380442, Int.negSucc 94094808171, Int.negSucc 19069753153, Int.negSucc 264661327937, Int.negSucc 84873730547, Int.negSucc 75899180272, Int.ofNat 56769739280, Int.ofNat 106117528539,
    Int.ofNat 118886541385, Int.ofNat 29299784032, Int.negSucc 64488480668, Int.negSucc 64971069717, Int.negSucc 8502747378, Int.ofNat 22304552762, Int.ofNat 5130632621, Int.ofNat 2871428958,
    Int.negSucc 1028103660, Int.negSucc 186160826, Int.negSucc 76919567, Int.negSucc 4721330, Int.negSucc 242436, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 286579901856, Int.ofNat 270697248888, Int.negSucc 580333280524, Int.ofNat 261983336952, Int.negSucc 596196841202, Int.ofNat 240557449214, Int.negSucc 603420037632, Int.ofNat 199756646524,
    Int.negSucc 573380752901, Int.ofNat 133703976308, Int.negSucc 471567298107, Int.ofNat 43605269978, Int.negSucc 273654265828, Int.negSucc 54566728487, Int.ofNat 6268387611, Int.negSucc 127611771682,
    Int.ofNat 288729541758, Int.negSucc 139248617912, Int.ofNat 438582796840, Int.negSucc 84724269259, Int.ofNat 347792430921, Int.negSucc 17764453052, Int.ofNat 62999995720, Int.negSucc 10767383884,
    Int.negSucc 184440910967, Int.negSucc 47802273586, Int.negSucc 180129352138, Int.negSucc 15001435748, Int.ofNat 2289505090, Int.ofNat 84942898934, Int.ofNat 83228896866, Int.ofNat 60484258348,
    Int.negSucc 3333149331, Int.negSucc 52008031683, Int.negSucc 43652874064, Int.negSucc 5133024363, Int.ofNat 19162194126, Int.ofNat 4083739458, Int.ofNat 2447458083, Int.negSucc 928749344,
    Int.negSucc 170371651, Int.negSucc 71821828, Int.negSucc 4511494, Int.negSucc 237048, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39887405090, Int.negSucc 360992756115, Int.ofNat 72991899161, Int.negSucc 331008659717, Int.ofNat 52780229621, Int.negSucc 266397500478, Int.ofNat 20150781013, Int.negSucc 161315742865,
    Int.negSucc 21405855942, Int.negSucc 16051504687, Int.negSucc 64117878519, Int.ofNat 152522229413, Int.negSucc 95801682561, Int.ofNat 302379291865, Int.negSucc 104052765176, Int.ofNat 370978643246,
    Int.negSucc 85610923371, Int.ofNat 305838565418, Int.negSucc 54794181182, Int.ofNat 117086551506, Int.negSucc 36402159918, Int.negSucc 90664017019, Int.negSucc 35998409160, Int.negSucc 173108746380,
    Int.negSucc 19776037748, Int.negSucc 86334002280, Int.ofNat 37700927718, Int.ofNat 39370100778, Int.ofNat 75751093050, Int.ofNat 49696427656, Int.ofNat 20081778402, Int.negSucc 19537054651,
    Int.negSucc 39305741471, Int.negSucc 25681658785, Int.negSucc 2448029804, Int.ofNat 15791160813, Int.ofNat 3018207398, Int.ofNat 1975819737, Int.negSucc 805209382, Int.negSucc 149143812,
    Int.negSucc 64060205, Int.negSucc 4119190, Int.negSucc 221589, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48085201525, Int.negSucc 41316658045, Int.ofNat 109300936625, Int.negSucc 47928929327, Int.ofNat 146831490039, Int.negSucc 59633477979, Int.ofNat 202206770737, Int.negSucc 73329824897,
    Int.ofNat 261888616620, Int.negSucc 84601916865, Int.ofNat 303871878759, Int.negSucc 88890637831, Int.ofNat 300797806901, Int.negSucc 83762866972, Int.ofNat 231666256436, Int.negSucc 71056790147,
    Int.ofNat 101451818002, Int.negSucc 55862139048, Int.negSucc 43783460934, Int.negSucc 40196217778, Int.negSucc 130033876687, Int.negSucc 16880046628, Int.negSucc 109384438397, Int.ofNat 21677358939,
    Int.negSucc 18122651442, Int.ofNat 57955342873, Int.ofNat 42270214811, Int.ofNat 49824771852, Int.ofNat 19254184962, Int.negSucc 3360151886, Int.negSucc 22929109339, Int.negSucc 27639158237,
    Int.negSucc 12166017774, Int.negSucc 630615420, Int.ofNat 12457411275, Int.ofNat 2051173103, Int.ofNat 1509258306, Int.negSucc 669697621, Int.negSucc 124866214, Int.negSucc 54573391,
    Int.negSucc 3593336, Int.negSucc 198015, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 40725023936, Int.ofNat 256142321863, Int.negSucc 82396475961, Int.ofNat 256970010445, Int.negSucc 84748217042, Int.ofNat 254130138080, Int.negSucc 87137269846, Int.ofNat 239405222346,
    Int.negSucc 87629396254, Int.ofNat 203194419816, Int.negSucc 84274867058, Int.ofNat 139387558749, Int.negSucc 75717913362, Int.ofNat 52442147875, Int.negSucc 61396650121, Int.negSucc 37026597178,
    Int.negSucc 40976635768, Int.negSucc 95694264584, Int.negSucc 13888720089, Int.negSucc 96269740094, Int.ofNat 18390842284, Int.negSucc 44448607512, Int.ofNat 46374230006, Int.ofNat 13382731310,
    Int.ofNat 51268347456, Int.ofNat 27204586276, Int.ofNat 23003357027, Int.negSucc 694840070, Int.negSucc 13523600370, Int.negSucc 18669601038, Int.negSucc 17955331547, Int.negSucc 3218819053,
    Int.ofNat 363055792, Int.ofNat 9388073496, Int.ofNat 1259148448, Int.ofNat 1089355398, Int.negSucc 534040491, Int.negSucc 99960059, Int.negSucc 44397835, Int.negSucc 2994446,
    Int.negSucc 169138, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 67239275338, Int.negSucc 86745206260, Int.ofNat 129165462586, Int.negSucc 85556786632, Int.ofNat 112753021663, Int.negSucc 82568384894, Int.ofNat 84407444862, Int.negSucc 76704405979,
    Int.ofNat 44623801441, Int.negSucc 66711094489, Int.negSucc 2401054361, Int.negSucc 51551203523, Int.negSucc 46983836594, Int.negSucc 30884356543, Int.negSucc 75083726606, Int.negSucc 5712744216,
    Int.negSucc 74551184215, Int.ofNat 20621387572, Int.negSucc 45318062293, Int.ofNat 41352150325, Int.negSucc 5663158492, Int.ofNat 47081982450, Int.ofNat 16793028125, Int.ofNat 31891169270,
    Int.ofNat 9521058490, Int.ofNat 3686561248, Int.negSucc 9236418444, Int.negSucc 15112041298, Int.negSucc 11559690983, Int.negSucc 10695431077, Int.ofNat 1792141837, Int.ofNat 724796353,
    Int.ofNat 6744321050, Int.ofNat 672792079, Int.ofNat 741573960, Int.negSucc 408057443, Int.negSucc 76495637, Int.negSucc 34485527, Int.negSucc 2383335, Int.negSucc 138072,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27476056065, Int.negSucc 4198994603, Int.negSucc 53280195061, Int.negSucc 11099857968, Int.negSucc 48140295758, Int.negSucc 23656514565, Int.negSucc 39248108705, Int.negSucc 39080281600,
    Int.negSucc 26420363376, Int.negSucc 52829795112, Int.negSucc 9991401325, Int.negSucc 59208471195, Int.ofNat 8671711806, Int.negSucc 53472822169, Int.ofNat 26703993022, Int.negSucc 35286958701,
    Int.ofNat 39671642835, Int.negSucc 11434089631, Int.ofNat 42545022957, Int.ofNat 5998169706, Int.ofNat 32428930991, Int.ofNat 7949161262, Int.ofNat 12540146106, Int.negSucc 2109725736,
    Int.negSucc 6316060587, Int.negSucc 9560068517, Int.negSucc 12424778541, Int.negSucc 4911149492, Int.negSucc 5794532483, Int.ofNat 3890392349, Int.ofNat 697706588, Int.ofNat 4608819058,
    Int.ofNat 283424248, Int.ofNat 474903574, Int.negSucc 298546452, Int.negSucc 55942037, Int.negSucc 25567605, Int.negSucc 1811334, Int.negSucc 107696, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21456380933, Int.negSucc 3149352806, Int.negSucc 43356121554, Int.ofNat 108201753, Int.negSucc 44205185797, Int.ofNat 6353485634, Int.negSucc 44123947095, Int.ofNat 14922346373,
    Int.negSucc 41310658004, Int.ofNat 24560916903, Int.negSucc 34294434781, Int.ofNat 33281128892, Int.negSucc 23085298982, Int.ofNat 38470571213, Int.negSucc 10134214223, Int.ofNat 37512755160,
    Int.negSucc 10968371, Int.ofNat 29072505577, Int.ofNat 3104880312, Int.ofNat 14730855677, Int.negSucc 785679602, Int.negSucc 272267274, Int.negSucc 6068078691, Int.negSucc 9100584412,
    Int.negSucc 6000488967, Int.negSucc 8530874659, Int.negSucc 296189552, Int.negSucc 2833807856, Int.ofNat 4157348019, Int.ofNat 498084564, Int.ofNat 2989519686, Int.ofNat 56599030,
    Int.ofNat 285078106, Int.negSucc 208981709, Int.negSucc 39081351, Int.negSucc 18087662, Int.negSucc 1314105, Int.negSucc 80244, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14573703396, Int.negSucc 26810338605, Int.ofNat 29787446214, Int.negSucc 25533950104, Int.ofNat 31487073723, Int.negSucc 22827879808, Int.ofNat 33587207580, Int.negSucc 18583461078,
    Int.ofNat 35025523751, Int.negSucc 13071196846, Int.ofNat 34481679815, Int.negSucc 7238841586, Int.ofNat 30726841672, Int.negSucc 2664720419, Int.ofNat 23214805970, Int.negSucc 867922804,
    Int.ofNat 12768347290, Int.negSucc 2086543581, Int.ofNat 1910348240, Int.negSucc 4444912169, Int.negSucc 5829032536, Int.negSucc 4879522240, Int.negSucc 7925498168, Int.negSucc 1959852871,
    Int.negSucc 5105427361, Int.ofNat 2076702290, Int.negSucc 1249762891, Int.ofNat 3501088142, Int.ofNat 274271569, Int.ofNat 1836625280, Int.negSucc 52818818, Int.ofNat 159576459,
    Int.negSucc 139845056, Int.negSucc 26070133, Int.negSucc 12205381, Int.negSucc 909765, Int.negSucc 57096, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5285531467, Int.ofNat 30132697042, Int.negSucc 10170020520, Int.ofNat 29568411920, Int.negSucc 9026271946, Int.ofNat 28194877750, Int.negSucc 7338984772, Int.ofNat 25606980786,
    Int.negSucc 5480940493, Int.ofNat 21418707491, Int.negSucc 3966187429, Int.ofNat 15530984946, Int.negSucc 3264107258, Int.ofNat 8422428405, Int.negSucc 3460394513, Int.ofNat 1298365067,
    Int.negSucc 3971485894, Int.negSucc 4140197399, Int.negSucc 3708184496, Int.negSucc 6450607499, Int.negSucc 1915665788, Int.negSucc 5463515506, Int.ofNat 832958000, Int.negSucc 2724772153,
    Int.ofNat 2745380549, Int.negSucc 511092561, Int.ofNat 2552582151, Int.ofNat 101369623, Int.ofNat 1066202703, Int.negSucc 88422339, Int.ofNat 82635063, Int.negSucc 89380464,
    Int.negSucc 16597606, Int.negSucc 7852524, Int.negSucc 600788, Int.negSucc 38782, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7673896919, Int.negSucc 5555090576, Int.ofNat 14833890477, Int.negSucc 5327725306, Int.ofNat 13287745969, Int.negSucc 4942635757, Int.ofNat 10727451071, Int.negSucc 4515411540,
    Int.ofNat 7278213171, Int.negSucc 4150984359, Int.ofNat 3276750327, Int.negSucc 3856091671, Int.negSucc 669283053, Int.negSucc 3464968458, Int.negSucc 3754862379, Int.negSucc 2673779018,
    Int.negSucc 5246890880, Int.negSucc 1265662750, Int.negSucc 4892525945, Int.ofNat 555271593, Int.negSucc 3213238753, Int.ofNat 2057480656, Int.negSucc 1327616454, Int.ofNat 2447033871,
    Int.negSucc 216884928, Int.ofNat 1667969687, Int.negSucc 1282282, Int.ofNat 583380336, Int.negSucc 84977502, Int.ofNat 39070627, Int.negSucc 54511506, Int.negSucc 10079395,
    Int.negSucc 4814405, Int.negSucc 378274, Int.negSucc 25137, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2050100702, Int.ofNat 2381915521, Int.negSucc 4031158229, Int.ofNat 1737810772, Int.negSucc 3827563026, Int.ofNat 543692856, Int.negSucc 3493966822, Int.negSucc 1001425876,
    Int.negSucc 3021057022, Int.negSucc 2590069568, Int.negSucc 2373766912, Int.negSucc 3840451652, Int.negSucc 1504052802, Int.negSucc 4394593408, Int.negSucc 408663815, Int.negSucc 4072937536,
    Int.ofNat 780906510, Int.negSucc 3014567604, Int.ofNat 1754618535, Int.negSucc 1677896533, Int.ofNat 2140298679, Int.negSucc 614772453, Int.ofNat 1789134075, Int.negSucc 116967701,
    Int.ofNat 992486135, Int.negSucc 45390846, Int.ofNat 299973498, Int.negSucc 66020815, Int.ofNat 16462550, Int.negSucc 31692554, Int.negSucc 5834978, Int.negSucc 2811320,
    Int.negSucc 226964, Int.negSucc 15539, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r1_e0_M : List (List Int) := bx_LHA_3_r1_e0_p0 ++ bx_LHA_3_r1_e0_p1 ++ bx_LHA_3_r1_e0_p2 ++ bx_LHA_3_r1_e0_p3 ++ bx_LHA_3_r1_e0_p4 ++ bx_LHA_3_r1_e0_p5 ++ bx_LHA_3_r1_e0_p6
private def bx_LHA_3_r1_e0 : List (List Int) × Nat := (bx_LHA_3_r1_e0_M, 803221320652293)
private def bx_LHA_3_r1 : List (List (List Int) × Nat) := [bx_LHA_3_r1_e0]

private def bx_LHA_3_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 860577914110363310, Int.negSucc 3540832596792945473, Int.ofNat 6760082573025946908, Int.negSucc 7203527411606928129, Int.ofNat 3382637012210557473, Int.ofNat 2062015062303785638, Int.negSucc 5292058187281173210, Int.ofNat 4863380997098124114,
    Int.negSucc 2308263340658080684, Int.negSucc 17529901378717209, Int.ofNat 978738562714289143, Int.negSucc 871972348356459644, Int.ofNat 451530043136457145, Int.negSucc 157516483078032163, Int.ofNat 40337126186358315, Int.negSucc 10009237892768844,
    Int.ofNat 2932761822163083, Int.negSucc 298885194435367, Int.negSucc 410142081057383, Int.ofNat 165199973793962, Int.ofNat 102186088376300, Int.negSucc 98050151060143, Int.negSucc 14833103337333, Int.ofNat 48601137303793,
    Int.negSucc 6532048765763, Int.negSucc 21169095254676, Int.ofNat 9311027992388, Int.ofNat 7627857351839, Int.negSucc 7102040141694, Int.negSucc 1600575143928, Int.ofNat 4375883643681, Int.negSucc 408443631191,
    Int.negSucc 2688561555334, Int.ofNat 1129895617706, Int.ofNat 1477769922666, Int.negSucc 1337993056879, Int.negSucc 450358185183, Int.ofNat 853598079797, Int.ofNat 35502548515, Int.negSucc 355628523041,
    Int.ofNat 10918124658, Int.ofNat 239905026440, Int.negSucc 108548914034, Int.negSucc 143923085889, Int.ofNat 122986414851, Int.negSucc 8823311521, Int.ofNat 7966366833, Int.ofNat 25951913044,
    Int.negSucc 60262616187, Int.ofNat 16273792227, Int.ofNat 11400911129, Int.negSucc 3729998622, Int.ofNat 6861730395, Int.negSucc 8569573531, Int.ofNat 1306046651, Int.ofNat 497815031,
    Int.negSucc 88594527, Int.ofNat 1011251771, Int.negSucc 479282815, Int.ofNat 146982576, Int.negSucc 148844318, Int.ofNat 4744894, Int.negSucc 14901931, Int.ofNat 726630,
    Int.ofNat 87279, Int.ofNat 252741, Int.ofNat 129609, Int.ofNat 29092, Int.ofNat 11215, Int.ofNat 1667, Int.ofNat 483, Int.ofNat 55,
    Int.ofNat 12, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3540832596792945473, Int.ofNat 9979811146899800667, Int.negSucc 14698901969194198470, Int.ofNat 13975125008910264409, Int.negSucc 5638527609367379800, Int.negSucc 5007506473286922157, Int.ofNat 10839844810483025528, Int.negSucc 9524669955667929761,
    Int.ofNat 4311915448210620725, Int.ofNat 221110187435006539, Int.negSucc 2002895007251177723, Int.ofNat 1720929203837134401, Int.negSucc 873257870904221198, Int.ofNat 298987531439288528, Int.negSucc 75269550745148563, Int.ofNat 18725874168213250,
    Int.negSucc 5551584671534683, Int.ofNat 496911432284952, Int.ofNat 833930086872143, Int.negSucc 317059967787069, Int.negSucc 211295515876888, Int.ofNat 193431841771222, Int.ofNat 32817275771966, Int.negSucc 97088831563898,
    Int.ofNat 11664302504879, Int.ofNat 42536801615130, Int.negSucc 17869947799041, Int.negSucc 15535888123097, Int.ofNat 14090338414849, Int.ofNat 3629666926613, Int.negSucc 8813037054181, Int.ofNat 727426862289,
    Int.ofNat 5445367403179, Int.negSucc 2435745991359, Int.negSucc 3031557771496, Int.ofNat 2678211748037, Int.ofNat 790741042483, Int.negSucc 1603674052741, Int.ofNat 116513680379, Int.ofNat 653503589370,
    Int.negSucc 44014540692, Int.negSucc 357512163102, Int.ofNat 141896224690, Int.ofNat 63339223631, Int.negSucc 253602799440, Int.ofNat 212774854615, Int.ofNat 79284644331, Int.negSucc 133170661205,
    Int.ofNat 31284193775, Int.negSucc 31684507437, Int.ofNat 18524423118, Int.ofNat 26907976797, Int.negSucc 21487316526, Int.ofNat 5282930247, Int.negSucc 6136451807, Int.ofNat 1175779553,
    Int.ofNat 2837087402, Int.negSucc 944528650, Int.ofNat 911211288, Int.negSucc 619231017, Int.ofNat 64004653, Int.negSucc 107938014, Int.ofNat 1781753, Int.negSucc 4973972,
    Int.ofNat 1024761, Int.ofNat 546495, Int.ofNat 188385, Int.ofNat 84157, Int.ofNat 14812, Int.ofNat 4926, Int.ofNat 634, Int.ofNat 160,
    Int.ofNat 16, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6760082573025946908, Int.negSucc 14698901969194198470, Int.ofNat 15517822077057125687, Int.negSucc 11386930036604916702, Int.ofNat 2019616153871818305, Int.ofNat 7419704608577652343, Int.negSucc 11336976954959181020, Int.ofNat 8794200656728761827,
    Int.negSucc 3398304163428294331, Int.negSucc 736705408919856468, Int.ofNat 2107459027068791073, Int.negSucc 1641250411590468695, Int.ofNat 784564946906427134, Int.negSucc 253649249220751046, Int.ofNat 60655562567639825, Int.negSucc 15370611380630096,
    Int.ofNat 4726213473330647, Int.negSucc 222151873670333, Int.negSucc 865504795452101, Int.ofNat 275388073759028, Int.ofNat 229896767230515, Int.negSucc 184475883470341, Int.negSucc 42871691826263, Int.ofNat 96282580117713,
    Int.negSucc 7246362815733, Int.negSucc 43519560521509, Int.ofNat 16388490994844, Int.ofNat 16439429007896, Int.negSucc 13519596174469, Int.negSucc 3990921855755, Int.ofNat 8655025951886, Int.negSucc 356938731501,
    Int.negSucc 5475972262345, Int.ofNat 2002914714968, Int.ofNat 3105950367080, Int.negSucc 2566777576216, Int.negSucc 1019657642610, Int.ofNat 1688973798457, Int.ofNat 130404508665, Int.negSucc 715373154314,
    Int.negSucc 3439144494, Int.ofNat 484344461792, Int.negSucc 207077556955, Int.negSucc 297043823503, Int.ofNat 249369094043, Int.negSucc 10249124291, Int.ofNat 8412178975, Int.ofNat 50882539906,
    Int.negSucc 118410937503, Int.ofNat 32287180972, Int.ofNat 23973671943, Int.negSucc 8244541160, Int.ofNat 13307594511, Int.negSucc 16849508106, Int.ofNat 2536034956, Int.ofNat 1158785321,
    Int.negSucc 215051700, Int.ofNat 1988716241, Int.negSucc 952957051, Int.ofNat 279605718, Int.negSucc 289167086, Int.ofNat 8469740, Int.negSucc 28143153, Int.ofNat 1441244,
    Int.ofNat 260815, Int.ofNat 492615, Int.ofNat 252213, Int.ofNat 55593, Int.ofNat 21265, Int.ofNat 3130, Int.ofNat 899, Int.ofNat 101,
    Int.ofNat 22, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7203527411606928129, Int.ofNat 13975125008910264409, Int.negSucc 11386930036604916702, Int.ofNat 4976321060120059488, Int.ofNat 3764789713223904721, Int.negSucc 10350143716819321887, Int.ofNat 11298010159866728690, Int.negSucc 7256477729516247850,
    Int.ofNat 1929188931798466151, Int.ofNat 1444613118656581073, Int.negSucc 2183804007785300169, Int.ofNat 1480403007443977321, Int.negSucc 641991010509268257, Int.ofNat 187616856925628942, Int.negSucc 41229745339416998, Int.ofNat 11268627622305360,
    Int.negSucc 3658027233164713, Int.negSucc 160937775807135, Int.ofNat 889212303253184, Int.negSucc 201754540136267, Int.negSucc 257281911599825, Int.ofNat 167453893289624, Int.ofNat 58340772461789, Int.negSucc 93990976867330,
    Int.ofNat 14124118277, Int.ofNat 44427589919976, Int.negSucc 13257717835240, Int.negSucc 17751301987490, Int.ofNat 12631027638874, Int.ofNat 5158951211189, Int.negSucc 8570771512564, Int.negSucc 184250441854,
    Int.ofNat 5592858243583, Int.negSucc 1915629468364, Int.negSucc 3300363200390, Int.ofNat 2442462718912, Int.ofNat 1027171674410, Int.negSucc 1541508531050, Int.negSucc 10030896082, Int.ofNat 646639812285,
    Int.ofNat 15971340112, Int.negSucc 367445744197, Int.ofNat 104687258723, Int.ofNat 84569300422, Int.negSucc 240566676748, Int.ofNat 202065658389, Int.ofNat 81942542775, Int.negSucc 138567389566,
    Int.ofNat 30509387153, Int.negSucc 25872890725, Int.ofNat 16903154233, Int.ofNat 26489699251, Int.negSucc 21818276793, Int.ofNat 4876456301, Int.negSucc 5469477977, Int.ofNat 1075740038,
    Int.ofNat 2866727792, Int.negSucc 970420066, Int.ofNat 852276442, Int.negSucc 596729662, Int.ofNat 54966787, Int.negSucc 99379852, Int.ofNat 1555028, Int.negSucc 4072259,
    Int.ofNat 995116, Int.ofNat 546231, Int.ofNat 175142, Int.ofNat 77263, Int.ofNat 13269, Int.ofNat 4336, Int.ofNat 548, Int.ofNat 135,
    Int.ofNat 13, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3382637012210557473, Int.negSucc 5638527609367379800, Int.ofNat 2019616153871818305, Int.ofNat 3764789713223904721, Int.negSucc 9475232428832717726, Int.ofNat 11939636876563346724, Int.negSucc 9790143961307644002, Int.ofNat 4778991558985220739,
    Int.negSucc 135395095363483485, Int.negSucc 2107703055447778575, Int.ofNat 2118195993705009947, Int.negSucc 1220755957787914537, Int.ofNat 461368409276840039, Int.negSucc 115012034181554602, Int.ofNat 22866656288356200, Int.negSucc 7856267759379638,
    Int.ofNat 2583169961184554, Int.ofNat 580302162168118, Int.negSucc 872307589506957, Int.ofNat 94362671413816, Int.ofNat 285278032244398, Int.negSucc 139386928604396, Int.negSucc 78523265029484, Int.ofNat 88674756420733,
    Int.ofNat 10055958032679, Int.negSucc 45112181555931, Int.ofNat 9214003467060, Int.ofNat 19315956282798, Int.negSucc 11064926188896, Int.negSucc 6184211423145, Int.ofNat 8120705786581, Int.ofNat 1013735115867,
    Int.negSucc 5638289046081, Int.ofNat 1194440038244, Int.ofNat 3490487913016, Int.negSucc 2195846015519, Int.negSucc 1351655246773, Int.ofNat 1604876292741, Int.ofNat 303153062087, Int.negSucc 713372982299,
    Int.negSucc 79495561230, Int.ofNat 490835870471, Int.negSucc 174790768053, Int.negSucc 321131307373, Int.ofNat 257380209359, Int.ofNat 11251490342, Int.negSucc 13803019803, Int.ofNat 47599572525,
    Int.negSucc 111367531326, Int.ofNat 31454146304, Int.ofNat 27115427342, Int.negSucc 10522272397, Int.ofNat 12060676649, Int.negSucc 15924104399, Int.ofNat 2324884053, Int.ofNat 1613487454,
    Int.negSucc 324667420, Int.ofNat 1882692486, Int.negSucc 933628237, Int.ofNat 239064549, Int.negSucc 264299596, Int.ofNat 5842932, Int.negSucc 23531495, Int.ofNat 1414582,
    Int.ofNat 477307, Int.ofNat 454770, Int.ofNat 230896, Int.ofNat 48345, Int.ofNat 18048, Int.ofNat 2576, Int.ofNat 719, Int.ofNat 78,
    Int.ofNat 16, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2062015062303785638, Int.negSucc 5007506473286922157, Int.ofNat 7419704608577652343, Int.negSucc 10350143716819321887, Int.ofNat 11939636876563346724, Int.negSucc 10602072942799262908, Int.ofNat 6524246614814644700, Int.negSucc 1739478377548156126,
    Int.negSucc 1514158375418033505, Int.ofNat 2446209158242578155, Int.negSucc 1829025168721354554, Int.ofNat 877920249470097354, Int.negSucc 273409702640481612, Int.ofNat 52693240621480068, Int.negSucc 10613812075938437, Int.ofNat 5859697935059588,
    Int.negSucc 1548884752777773, Int.negSucc 973991317146314, Int.ofNat 781225749752227, Int.ofNat 41947696021912, Int.negSucc 304031831603468, Int.ofNat 98158408094598, Int.ofNat 99806533375449, Int.negSucc 78585894595649,
    Int.negSucc 22283698877833, Int.ofNat 44292877189477, Int.negSucc 3345696629282, Int.negSucc 20755587862447, Int.ofNat 8988146538025, Int.ofNat 7805245276773, Int.negSucc 7611045307362, Int.negSucc 1959604613811,
    Int.ofNat 5615446358880, Int.negSucc 809111049079, Int.negSucc 3699220383185, Int.ofNat 1889074929222, Int.ofNat 1449474153105, Int.negSucc 1362610335498, Int.negSucc 254057135560, Int.ofNat 607393799637,
    Int.ofNat 136392225389, Int.negSucc 376742837546, Int.ofNat 27357051309, Int.ofNat 124771251809, Int.negSucc 210350058774, Int.ofNat 177960482464, Int.ofNat 85103245573, Int.negSucc 146870752249,
    Int.ofNat 29163934968, Int.negSucc 14568159405, Int.ofNat 13545040737, Int.ofNat 25308934491, Int.negSucc 22233802332, Int.ofNat 4141679502, Int.negSucc 4170397098, Int.ofNat 883045385,
    Int.ofNat 2885956723, Int.negSucc 1013154158, Int.ofNat 738922791, Int.negSucc 551351449, Int.ofNat 39418679, Int.negSucc 83591780, Int.ofNat 1269328, Int.negSucc 2547890,
    Int.ofNat 935128, Int.ofNat 531067, Int.ofNat 150510, Int.ofNat 64556, Int.ofNat 10576, Int.ofNat 3331, Int.ofNat 405, Int.ofNat 96,
    Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5292058187281173210, Int.ofNat 10839844810483025528, Int.negSucc 11336976954959181020, Int.ofNat 11298010159866728690, Int.negSucc 9790143961307644002, Int.ofNat 6524246614814644700, Int.negSucc 2404648490265055017, Int.negSucc 962726291180977979,
    Int.ofNat 2480659614505725440, Int.negSucc 2282629051727401379, Int.ofNat 1334051539318769547, Int.negSucc 513658018660245018, Int.ofNat 117523822256582836, Int.negSucc 13936691656730304, Int.ofNat 6140391043206028, Int.negSucc 4834625318326084,
    Int.ofNat 447642069870210, Int.ofNat 1265628780559295, Int.negSucc 590102308071338, Int.negSucc 191231428942946, Int.ofNat 299330710262570, Int.negSucc 43234936942748, Int.negSucc 118692424731813, Int.ofNat 62133401583063,
    Int.ofNat 35655702154581, Int.negSucc 41324581106221, Int.negSucc 3295316735233, Int.ofNat 21600001313781, Int.negSucc 5964777414036, Int.negSucc 9046141051660, Int.ofNat 6493230804817, Int.ofNat 3147040223326,
    Int.negSucc 5458524426591, Int.negSucc 216873104493, Int.ofNat 3887279968649, Int.negSucc 1460318224620, Int.negSucc 1803278200207, Int.ofNat 1374669361840, Int.ofNat 562364132499, Int.negSucc 663315371921,
    Int.negSucc 202512640878, Int.ofNat 477538898022, Int.negSucc 115086709797, Int.negSucc 348771669011, Int.ofNat 263424440115, Int.ofNat 44079635270, Int.negSucc 49110762707, Int.ofNat 41648582035,
    Int.negSucc 97586011238, Int.ofNat 29860381586, Int.ofNat 31103136731, Int.negSucc 14030002110, Int.ofNat 10025363669, Int.negSucc 14220009566, Int.ofNat 2023158672, Int.ofNat 2254974165,
    Int.negSucc 493970951, Int.ofNat 1694356176, Int.negSucc 893817659, Int.ofNat 179784539, Int.negSucc 225319623, Int.ofNat 2715936, Int.negSucc 16995698, Int.ofNat 1388058,
    Int.ofNat 717850, Int.ofNat 394415, Int.ofNat 195554, Int.ofNat 37903, Int.ofNat 13546, Int.ofNat 1839, Int.ofNat 488, Int.ofNat 50,
    Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4863380997098124114, Int.negSucc 9524669955667929761, Int.ofNat 8794200656728761827, Int.negSucc 7256477729516247850, Int.ofNat 4778991558985220739, Int.negSucc 1739478377548156126, Int.negSucc 962726291180977979, Int.ofNat 2447928569398227123,
    Int.negSucc 2504085445827851056, Int.ofNat 1681803774784607559, Int.negSucc 767642548881060737, Int.ofNat 214359676527086421, Int.negSucc 23549039138724255, Int.ofNat 1285503138383080, Int.negSucc 6712926502336629, Int.ofNat 3582598345725260,
    Int.ofNat 738710534304243, Int.negSucc 1340254038772743, Int.ofNat 295605679918147, Int.ofNat 322821280758936, Int.negSucc 259632884003409, Int.negSucc 21276773332367, Int.ofNat 128543352973398, Int.negSucc 38321165842677,
    Int.negSucc 48148194550154, Int.ofNat 34944632655922, Int.ofNat 11175360852257, Int.negSucc 21348801346625, Int.ofNat 2421116031145, Int.ofNat 10382764218605, Int.negSucc 5172409052364, Int.negSucc 4272847561825,
    Int.ofNat 4984712609914, Int.ofNat 890126113691, Int.negSucc 3918651874973, Int.ofNat 913550671704, Int.ofNat 1921972084182, Int.negSucc 978992659924, Int.negSucc 575844198786, Int.ofNat 489720449887,
    Int.ofNat 307520365881, Int.negSucc 363948798851, Int.negSucc 90687315409, Int.ofNat 177586761099, Int.negSucc 156779426372, Int.ofNat 136289122087, Int.ofNat 84786151673, Int.negSucc 153059081849,
    Int.ofNat 27690409912, Int.ofNat 1189695447, Int.ofNat 8278194693, Int.ofNat 22829196483, Int.negSucc 22255726269, Int.ofNat 3235769502, Int.negSucc 2339843351, Int.ofNat 608449427,
    Int.ofNat 2825890510, Int.negSucc 1055243285, Int.ofNat 582242967, Int.negSucc 483368598, Int.ofNat 21711819, Int.negSucc 63100902, Int.ofNat 1140823, Int.negSucc 860886,
    Int.ofNat 841974, Int.ofNat 482855, Int.ofNat 118100, Int.ofNat 48257, Int.ofNat 7394, Int.ofNat 2196, Int.ofNat 251, Int.ofNat 55,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 2308263340658080684, Int.ofNat 4311915448210620725, Int.negSucc 3398304163428294331, Int.ofNat 1929188931798466151, Int.negSucc 135395095363483485, Int.negSucc 1514158375418033505, Int.ofNat 2480659614505725440, Int.negSucc 2504085445827851056,
    Int.ofNat 1810300419218808322, Int.negSucc 932062354102120020, Int.ofNat 306840670538504751, Int.negSucc 40143967006030893, Int.negSucc 6769445553494112, Int.negSucc 4871092544829274, Int.ofNat 7288938646877119, Int.negSucc 1357194701227010,
    Int.negSucc 1706105848347666, Int.ofNat 1083173840517962, Int.ofNat 56649205079870, Int.negSucc 395793005124572, Int.ofNat 178896391330613, Int.ofNat 86157142049520, Int.negSucc 124115640530548, Int.ofNat 8357713206329,
    Int.ofNat 57024893383339, Int.negSucc 24713985593546, Int.negSucc 18451241274380, Int.ofNat 19330382286085, Int.ofNat 1968113977271, Int.negSucc 10879060899404, Int.ofNat 3073588056050, Int.ofNat 5440583824486,
    Int.negSucc 4329123935072, Int.negSucc 2105465570984, Int.ofNat 3892102671769, Int.negSucc 292193432789, Int.negSucc 2171272736912, Int.ofNat 902109524522, Int.ofNat 832916547464, Int.negSucc 504762757750,
    Int.negSucc 351904759407, Int.ofNat 409552220729, Int.negSucc 24830783138, Int.negSucc 359530849866, Int.ofNat 256854361182, Int.ofNat 81656502966, Int.negSucc 93142011132, Int.ofNat 33144960922,
    Int.negSucc 75091397882, Int.ofNat 27087207984, Int.ofNat 34132666876, Int.negSucc 18220932438, Int.ofNat 7387786960, Int.negSucc 11589609935, Int.ofNat 1682580143, Int.ofNat 2912431202,
    Int.negSucc 701932540, Int.ofNat 1418820513, Int.negSucc 824798300, Int.ofNat 113280844, Int.negSucc 176288392, Int.ofNat 355330, Int.negSucc 9968599, Int.ofNat 1354852,
    Int.ofNat 864822, Int.ofNat 316459, Int.ofNat 149460, Int.ofNat 26336, Int.ofNat 8805, Int.ofNat 1115, Int.ofNat 274, Int.ofNat 26,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17529901378717209, Int.ofNat 221110187435006539, Int.negSucc 736705408919856468, Int.ofNat 1444613118656581073, Int.negSucc 2107703055447778575, Int.ofNat 2446209158242578155, Int.negSucc 2282629051727401379, Int.ofNat 1681803774784607559,
    Int.negSucc 932062354102120020, Int.ofNat 345395109291004385, Int.negSucc 54107839204189435, Int.negSucc 13720407903458206, Int.negSucc 33789497923176, Int.ofNat 9936816492457684, Int.negSucc 4704984877421049, Int.negSucc 1214758718394625,
    Int.ofNat 1958894805176730, Int.negSucc 510722248924490, Int.negSucc 361712918145201, Int.ofNat 374293780232933, Int.negSucc 66852825133772, Int.negSucc 136709928327096, Int.ofNat 100252651575875, Int.ofNat 24684237257805,
    Int.negSucc 59172094150113, Int.ofNat 10792269565451, Int.ofNat 24727474045989, Int.negSucc 15298622012802, Int.negSucc 6210153450423, Int.ofNat 10687722585164, Int.negSucc 820503792660, Int.negSucc 6183224849857,
    Int.ofNat 3098200261046, Int.ofNat 2883150745652, Int.negSucc 3491999607162, Int.negSucc 472363707423, Int.ofNat 2187372741363, Int.negSucc 329438220058, Int.negSucc 872027837159, Int.ofNat 246680181810,
    Int.ofNat 490383361577, Int.negSucc 300129486408, Int.negSucc 237179328856, Int.ofNat 229993299578, Int.negSucc 76563544038, Int.ofNat 74067544787, Int.ofNat 76349361752, Int.negSucc 149986637040,
    Int.ofNat 26680784422, Int.ofNat 19022195816, Int.ofNat 1028892225, Int.ofNat 18633921202, Int.negSucc 21235522807, Int.ofNat 2374606209, Int.negSucc 191392812, Int.ofNat 261611218,
    Int.ofNat 2612517555, Int.negSucc 1072487602, Int.ofNat 402168530, Int.negSucc 395435052, Int.ofNat 6655084, Int.negSucc 41288470, Int.ofNat 1269794, Int.ofNat 514786,
    Int.ofNat 712175, Int.ofNat 394810, Int.ofNat 82933, Int.ofNat 31462, Int.ofNat 4427, Int.ofNat 1207, Int.ofNat 127, Int.ofNat 25,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 978738562714289143, Int.negSucc 2002895007251177723, Int.ofNat 2107459027068791073, Int.negSucc 2183804007785300169, Int.ofNat 2118195993705009947, Int.negSucc 1829025168721354554, Int.ofNat 1334051539318769547, Int.negSucc 767642548881060737,
    Int.ofNat 306840670538504751, Int.negSucc 54107839204189435, Int.negSucc 16363294936511581, Int.ofNat 4098437299096045, Int.ofNat 10973472743442805, Int.negSucc 8104997038327802, Int.ofNat 120068868472063, Int.ofNat 2641133108331657,
    Int.negSucc 1310085334270716, Int.negSucc 145383189476001, Int.ofNat 499157219658582, Int.negSucc 256122434750737, Int.negSucc 51055277521399, Int.ofNat 157773774925083, Int.negSucc 58090754609452, Int.negSucc 54025882947317,
    Int.ofNat 51815405498706, Int.ofNat 5489858957051, Int.negSucc 27482703743776, Int.ofNat 9017839787281, Int.ofNat 10320867598046, Int.negSucc 9206411005615, Int.negSucc 1987696174456, Int.ofNat 6578272098143,
    Int.negSucc 1779205798835, Int.negSucc 3902792807768, Int.ofNat 3003878257719, Int.ofNat 1168216599688, Int.negSucc 2135541365071, Int.ofNat 157931005422, Int.ofNat 969365642644, Int.negSucc 190360173426,
    Int.negSucc 474936934757, Int.ofNat 249843337463, Int.ofNat 88766956715, Int.negSucc 325913592578, Int.ofNat 224960456793, Int.ofNat 112239084124, Int.negSucc 136978698881, Int.ofNat 23633956752,
    Int.negSucc 43402241721, Int.ofNat 22375635948, Int.ofNat 34062777446, Int.negSucc 22149946856, Int.ofNat 4573674750, Int.negSucc 8016078426, Int.ofNat 1330414311, Int.ofNat 3371252898,
    Int.negSucc 916341279, Int.ofNat 1069818035, Int.negSucc 719738422, Int.ofNat 52948284, Int.negSucc 123166405, Int.negSucc 439220, Int.negSucc 3900384, Int.ofNat 1275192,
    Int.ofNat 847950, Int.ofNat 229334, Int.ofNat 99913, Int.ofNat 15791, Int.ofNat 4800, Int.ofNat 554, Int.ofNat 122, Int.ofNat 10,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 871972348356459644, Int.ofNat 1720929203837134401, Int.negSucc 1641250411590468695, Int.ofNat 1480403007443977321, Int.negSucc 1220755957787914537, Int.ofNat 877920249470097354, Int.negSucc 513658018660245018, Int.ofNat 214359676527086421,
    Int.negSucc 40143967006030893, Int.negSucc 13720407903458206, Int.ofNat 4098437299096045, Int.ofNat 11131199078318508, Int.negSucc 10203318112443049, Int.ofNat 1588044280941728, Int.ofNat 2970822370192850, Int.negSucc 2168194853556477,
    Int.ofNat 217322119046943, Int.ofNat 553538076916273, Int.negSucc 423234721075609, Int.ofNat 84708255401364, Int.ofNat 140095279704138, Int.negSucc 140060155511883, Int.ofNat 3980079815692, Int.ofNat 72469524261352,
    Int.negSucc 34373868356626, Int.negSucc 20926974131541, Int.ofNat 26084389749924, Int.negSucc 1297299293608, Int.negSucc 12718814447886, Int.ofNat 6443390249818, Int.ofNat 4441057241925, Int.negSucc 6115969889979,
    Int.negSucc 177132522050, Int.ofNat 4332570156730, Int.negSucc 2000526252028, Int.negSucc 1940769313935, Int.ofNat 1906737854066, Int.ofNat 509725836080, Int.negSucc 963683410540, Int.negSucc 123653812394,
    Int.ofNat 600434239299, Int.negSucc 162640732390, Int.negSucc 374264312199, Int.ofNat 261666206572, Int.ofNat 23016609757, Int.negSucc 6363378695, Int.ofNat 57087377541, Int.negSucc 130076752538,
    Int.ofNat 26418634254, Int.ofNat 34831383401, Int.negSucc 7876224334, Int.ofNat 12851744203, Int.negSucc 18517471186, Int.ofNat 1762670277, Int.ofNat 1917372248, Int.negSucc 146889798,
    Int.ofNat 2201547043, Int.negSucc 1037995873, Int.ofNat 226846159, Int.negSucc 294321150, Int.negSucc 2242833, Int.negSucc 21736663, Int.ofNat 1546312, Int.ofNat 1268490,
    Int.ofNat 548760, Int.ofNat 279728, Int.ofNat 50578, Int.ofNat 17266, Int.ofNat 2186, Int.ofNat 529, Int.ofNat 49, Int.ofNat 8,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 451530043136457145, Int.negSucc 873257870904221198, Int.ofNat 784564946906427134, Int.negSucc 641991010509268257, Int.ofNat 461368409276840039, Int.negSucc 273409702640481612, Int.ofNat 117523822256582836, Int.negSucc 23549039138724255,
    Int.negSucc 6769445553494112, Int.negSucc 33789497923176, Int.ofNat 10973472743442805, Int.negSucc 10203318112443049, Int.ofNat 2225580845847423, Int.ofNat 3042352600825651, Int.negSucc 2831261880062241, Int.ofNat 621899590824658,
    Int.ofNat 561106055429300, Int.negSucc 559861144849418, Int.ofNat 212650106510582, Int.ofNat 70015986753327, Int.negSucc 174677903523685, Int.ofNat 86475336888278, Int.ofNat 48174085277165, Int.negSucc 72369075551470,
    Int.ofNat 9008677068630, Int.ofNat 32091492523933, Int.negSucc 19177841312343, Int.negSucc 6790873034049, Int.ofNat 13361852775822, Int.negSucc 2697494157756, Int.negSucc 6592794892382, Int.ofNat 4939559601248,
    Int.ofNat 1812479842221, Int.negSucc 4510590717761, Int.ofNat 974268428975, Int.ofNat 2396213890175, Int.negSucc 1386778958122, Int.negSucc 695437478650, Int.ofNat 786018902296, Int.ofNat 250801214989,
    Int.negSucc 485658337756, Int.negSucc 11661151963, Int.ofNat 199894964539, Int.negSucc 224283589287, Int.ofNat 157953060475, Int.ofNat 120567494027, Int.negSucc 166562331757, Int.ofNat 16456165770,
    Int.negSucc 5610793902, Int.ofNat 14676790142, Int.ofNat 29227256822, Int.negSucc 24445117745, Int.ofNat 2227909112, Int.negSucc 3774884506, Int.ofNat 941429851, Int.ofNat 3428087857,
    Int.negSucc 1091379973, Int.ofNat 688735408, Int.negSucc 578696664, Int.ofNat 10236777, Int.negSucc 73192582, Int.ofNat 244068, Int.ofNat 181174, Int.ofNat 1101017,
    Int.ofNat 678007, Int.ofNat 145026, Int.ofNat 56169, Int.ofNat 7846, Int.ofNat 2093, Int.ofNat 213, Int.ofNat 40, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 157516483078032163, Int.ofNat 298987531439288528, Int.negSucc 253649249220751046, Int.ofNat 187616856925628942, Int.negSucc 115012034181554602, Int.ofNat 52693240621480068, Int.negSucc 13936691656730304, Int.ofNat 1285503138383080,
    Int.negSucc 4871092544829274, Int.ofNat 9936816492457684, Int.negSucc 8104997038327802, Int.ofNat 1588044280941728, Int.ofNat 3042352600825651, Int.negSucc 3079810542974885, Int.ofNat 896148361620570, Int.ofNat 545699494836755,
    Int.negSucc 668998432708614, Int.ofNat 307569171797178, Int.negSucc 3316633340446, Int.negSucc 159919961462384, Int.ofNat 149970889785108, Int.negSucc 12716161911396, Int.negSucc 82662326969624, Int.ofNat 52035398239508,
    Int.ofNat 17856415681075, Int.negSucc 34456502954408, Int.ofNat 8138682569317, Int.ofNat 13164786967798, Int.negSucc 10964509215189, Int.negSucc 1813705337024, Int.ofNat 7495878745527, Int.negSucc 2862315154004,
    Int.negSucc 3720938891679, Int.ofNat 4027766006458, Int.ofNat 437169491949, Int.negSucc 2750271275225, Int.ofNat 876187397791, Int.ofNat 1214417034054, Int.negSucc 664871191496, Int.negSucc 514939117026,
    Int.ofNat 521695529213, Int.ofNat 38009014622, Int.negSucc 435013580006, Int.ofNat 249961489159, Int.ofNat 117066905206, Int.negSucc 92900816624, Int.ofNat 29927900605, Int.negSucc 88982742873,
    Int.ofNat 25973790347, Int.ofNat 43363150926, Int.negSucc 17265482228, Int.ofNat 6498956506, Int.negSucc 13747417362, Int.ofNat 1471391954, Int.ofNat 3518032773, Int.negSucc 590411941,
    Int.ofNat 1614542947, Int.negSucc 930062545, Int.ofNat 86467132, Int.negSucc 191506761, Int.negSucc 4241374, Int.negSucc 7302481, Int.ofNat 1712173, Int.ofNat 1363125,
    Int.ofNat 369511, Int.ofNat 164927, Int.ofNat 25637, Int.ofNat 7581, Int.ofNat 839, Int.ofNat 172, Int.ofNat 13, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40337126186358315, Int.negSucc 75269550745148563, Int.ofNat 60655562567639825, Int.negSucc 41229745339416998, Int.ofNat 22866656288356200, Int.negSucc 10613812075938437, Int.ofNat 6140391043206028, Int.negSucc 6712926502336629,
    Int.ofNat 7288938646877119, Int.negSucc 4704984877421049, Int.ofNat 120068868472063, Int.ofNat 2970822370192850, Int.negSucc 2831261880062241, Int.ofNat 896148361620570, Int.ofNat 535283155048568, Int.negSucc 734560964260635,
    Int.ofNat 367625167959643, Int.negSucc 50810357097289, Int.negSucc 124980934176879, Int.ofNat 174896923628707, Int.negSucc 78995433815543, Int.negSucc 57535702055128, Int.ofNat 86436370820882, Int.negSucc 15554134053248,
    Int.negSucc 37841102744741, Int.ofNat 27038271305819, Int.ofNat 4632803648759, Int.negSucc 15988706115478, Int.ofNat 6407552777154, Int.ofNat 5577852169461, Int.negSucc 7047192479740, Int.ofNat 235732850161,
    Int.ofNat 4611575313659, Int.negSucc 2872548021180, Int.negSucc 1617334061080, Int.ofNat 2559277683773, Int.ofNat 44914042450, Int.negSucc 1236890496508, Int.ofNat 194397061137, Int.ofNat 646323455226,
    Int.negSucc 305950194970, Int.negSucc 315007942691, Int.ofNat 265499301896, Int.negSucc 57375535618, Int.ofNat 56652833766, Int.ofNat 95394003809, Int.negSucc 165455050044, Int.ofNat 15362475699,
    Int.ofNat 30232885668, Int.ofNat 3205146397, Int.ofNat 19642566273, Int.negSucc 23548356113, Int.ofNat 971017973, Int.ofNat 460037225, Int.ofNat 445069654, Int.ofNat 2978172080,
    Int.negSucc 1170227434, Int.ofNat 340226889, Int.negSucc 413158298, Int.negSucc 9749842, Int.negSucc 33281655, Int.ofNat 1512857, Int.ofNat 1998156, Int.ofNat 823959,
    Int.ofNat 434623, Int.ofNat 76251, Int.ofNat 25177, Int.ofNat 3034, Int.ofNat 676, Int.ofNat 58, Int.ofNat 8, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10009237892768844, Int.ofNat 18725874168213250, Int.negSucc 15370611380630096, Int.ofNat 11268627622305360, Int.negSucc 7856267759379638, Int.ofNat 5859697935059588, Int.negSucc 4834625318326084, Int.ofNat 3582598345725260,
    Int.negSucc 1357194701227010, Int.negSucc 1214758718394625, Int.ofNat 2641133108331657, Int.negSucc 2168194853556477, Int.ofNat 621899590824658, Int.ofNat 545699494836755, Int.negSucc 734560964260635, Int.ofNat 389218706887092,
    Int.negSucc 70716651440687, Int.negSucc 98106441727017, Int.ofNat 172233473890884, Int.negSucc 126035908564558, Int.negSucc 12731948193575, Int.ofNat 97571707846220, Int.negSucc 55946783695701, Int.negSucc 23611759583045,
    Int.ofNat 42701985473864, Int.negSucc 10671115374048, Int.negSucc 15029689888304, Int.ofNat 14085027256595, Int.negSucc 181230072719, Int.negSucc 8309099598973, Int.ofNat 5002889729853, Int.ofNat 2402934817208,
    Int.negSucc 5080811772891, Int.ofNat 1385198392932, Int.ofNat 2673803605754, Int.negSucc 2085372033813, Int.negSucc 600100227873, Int.ofNat 1270978176259, Int.ofNat 28944474932, Int.negSucc 694550952552,
    Int.ofNat 185229539942, Int.ofNat 233138111113, Int.negSucc 349136110981, Int.ofNat 181964964652, Int.ofNat 165675395024, Int.negSucc 162001047143, Int.ofNat 5570479006, Int.negSucc 30692719469,
    Int.ofNat 22427902634, Int.ofNat 40337345385, Int.negSucc 24756462931, Int.ofNat 1373433444, Int.negSucc 7283619155, Int.ofNat 1332462209, Int.ofNat 4170882551, Int.negSucc 1001578473,
    Int.ofNat 955056649, Int.negSucc 744115740, Int.ofNat 1989989, Int.negSucc 101366540, Int.negSucc 1613411, Int.ofNat 794524, Int.ofNat 1556616, Int.ofNat 1015673,
    Int.ofNat 205950, Int.ofNat 76739, Int.ofNat 10106, Int.ofNat 2461, Int.ofNat 227, Int.ofNat 36, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 2932761822163083, Int.negSucc 5551584671534683, Int.ofNat 4726213473330647, Int.negSucc 3658027233164713, Int.ofNat 2583169961184554, Int.negSucc 1548884752777773, Int.ofNat 447642069870210, Int.ofNat 738710534304243,
    Int.negSucc 1706105848347666, Int.ofNat 1958894805176730, Int.negSucc 1310085334270716, Int.ofNat 217322119046943, Int.ofNat 561106055429300, Int.negSucc 668998432708614, Int.ofNat 367625167959643, Int.negSucc 70716651440687,
    Int.negSucc 89242158866084, Int.ofNat 163557400548215, Int.negSucc 148255489874830, Int.ofNat 28871590404133, Int.ofNat 88710278492540, Int.negSucc 88403441699503, Int.ofNat 3811279391837, Int.ofNat 48782019752990,
    Int.negSucc 29753200114118, Int.negSucc 7600733911482, Int.ofNat 18915193627977, Int.negSucc 7739561773486, Int.negSucc 5589300895471, Int.ofNat 8259293446654, Int.negSucc 1691175271649, Int.negSucc 4643477554392,
    Int.ofNat 4134511364780, Int.ofNat 652277150931, Int.negSucc 3148468072880, Int.ofNat 1156176040790, Int.ofNat 1443393296648, Int.negSucc 981872373749, Int.negSucc 581469700236, Int.ofNat 706433095615,
    Int.ofNat 41933203904, Int.negSucc 510507571078, Int.ofNat 247223178160, Int.ofNat 122209873453, Int.negSucc 60608306618, Int.ofNat 42025698469, Int.negSucc 122637117107, Int.ofNat 20742504517,
    Int.ofNat 52429780935, Int.negSucc 11239047142, Int.ofNat 7953392691, Int.negSucc 18409284414, Int.ofNat 959199348, Int.ofNat 3701877330, Int.negSucc 203274979, Int.ofNat 2101128653,
    Int.negSucc 1101264202, Int.ofNat 89419873, Int.negSucc 246930057, Int.negSucc 10665961, Int.negSucc 7741389, Int.ofNat 2292372, Int.ofNat 2051660, Int.ofNat 502372,
    Int.ofNat 214560, Int.ofNat 31056, Int.ofNat 8296, Int.ofNat 823, Int.ofNat 142, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 298885194435367, Int.ofNat 496911432284952, Int.negSucc 222151873670333, Int.negSucc 160937775807135, Int.ofNat 580302162168118, Int.negSucc 973991317146314, Int.ofNat 1265628780559295, Int.negSucc 1340254038772743,
    Int.ofNat 1083173840517962, Int.negSucc 510722248924490, Int.negSucc 145383189476001, Int.ofNat 553538076916273, Int.negSucc 559861144849418, Int.ofNat 307569171797178, Int.negSucc 50810357097289, Int.negSucc 98106441727017,
    Int.ofNat 163557400548215, Int.negSucc 153648400323483, Int.ofNat 52512753762811, Int.ofNat 73514212165859, Int.negSucc 106551973876485, Int.ofNat 32886756150446, Int.ofNat 43824460997021, Int.negSucc 46960962717623,
    Int.ofNat 5113483030882, Int.ofNat 20476656620892, Int.negSucc 15115122418768, Int.negSucc 436154683226, Int.ofNat 8960972910218, Int.negSucc 6158409599623, Int.negSucc 1878588137371, Int.ofNat 5409740823107,
    Int.negSucc 2432934420229, Int.negSucc 2145943152599, Int.ofNat 2910932495099, Int.ofNat 13764592256, Int.negSucc 1550343967668, Int.ofNat 395361745174, Int.ofNat 739809935717, Int.negSucc 438795914956,
    Int.negSucc 301546726735, Int.ofNat 313251271798, Int.negSucc 108100894017, Int.ofNat 67423016827, Int.ofNat 136517513212, Int.negSucc 184055735317, Int.negSucc 1832371064, Int.ofNat 28904522417,
    Int.ofNat 11767385414, Int.ofNat 25814443101, Int.negSucc 27050938858, Int.negSucc 820823290, Int.negSucc 480184772, Int.ofNat 981526563, Int.ofNat 3696586646, Int.negSucc 1262811702,
    Int.ofNat 380282712, Int.negSucc 504302646, Int.negSucc 25619895, Int.negSucc 36501817, Int.ofNat 1842144, Int.ofNat 3363193, Int.ofNat 1094680, Int.ofNat 549108,
    Int.ofNat 88121, Int.ofNat 25966, Int.ofNat 2776, Int.ofNat 514, Int.ofNat 35, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 410142081057383, Int.ofNat 833930086872143, Int.negSucc 865504795452101, Int.ofNat 889212303253184, Int.negSucc 872307589506957, Int.ofNat 781225749752227, Int.negSucc 590102308071338, Int.ofNat 295605679918147,
    Int.ofNat 56649205079870, Int.negSucc 361712918145201, Int.ofNat 499157219658582, Int.negSucc 423234721075609, Int.ofNat 212650106510582, Int.negSucc 3316633340446, Int.negSucc 124980934176879, Int.ofNat 172233473890884,
    Int.negSucc 148255489874830, Int.ofNat 52512753762811, Int.ofNat 66286977476216, Int.negSucc 113449481694185, Int.ofNat 54176940879439, Int.ofNat 33329862721906, Int.negSucc 57889230642580, Int.ofNat 20169557778018,
    Int.ofNat 18015113583997, Int.negSucc 21356185617245, Int.ofNat 5241432390668, Int.ofNat 7419461211431, Int.negSucc 9063527094712, Int.ofNat 1905068004964, Int.ofNat 4864109967898, Int.negSucc 4947473903056,
    Int.ofNat 120554252685, Int.ofNat 3405178289131, Int.negSucc 2068614200451, Int.negSucc 1010729669696, Int.ofNat 1623591952192, Int.ofNat 70360500779, Int.negSucc 954645495557, Int.ofNat 252508396597,
    Int.ofNat 361553258275, Int.negSucc 430298323366, Int.ofNat 147721265433, Int.ofNat 218919476312, Int.negSucc 157770551765, Int.negSucc 10239813367, Int.negSucc 43934413161, Int.ofNat 25661565371,
    Int.ofNat 51335377844, Int.negSucc 24706629033, Int.negSucc 1102597881, Int.negSucc 9552366386, Int.ofNat 1548429108, Int.ofNat 5041596465, Int.negSucc 909825915, Int.ofNat 1076089255,
    Int.negSucc 871002524, Int.negSucc 31638798, Int.negSucc 109816021, Int.negSucc 2753170, Int.ofNat 3553697, Int.ofNat 2084062, Int.ofNat 1280056, Int.ofNat 230761,
    Int.ofNat 75601, Int.ofNat 8735, Int.ofNat 1740, Int.ofNat 127, Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 165199973793962, Int.negSucc 317059967787069, Int.ofNat 275388073759028, Int.negSucc 201754540136267, Int.ofNat 94362671413816, Int.ofNat 41947696021912, Int.negSucc 191231428942946, Int.ofNat 322821280758936,
    Int.negSucc 395793005124572, Int.ofNat 374293780232933, Int.negSucc 256122434750737, Int.ofNat 84708255401364, Int.ofNat 70015986753327, Int.negSucc 159919961462384, Int.ofNat 174896923628707, Int.negSucc 126035908564558,
    Int.ofNat 28871590404133, Int.ofNat 73514212165859, Int.negSucc 113449481694185, Int.ofNat 62041545916281, Int.ofNat 25549436097997, Int.negSucc 63169962296999, Int.ofNat 33056938770203, Int.ofNat 12442437111872,
    Int.negSucc 26030824515565, Int.ofNat 11279606161696, Int.ofNat 4806479231853, Int.negSucc 9972794340147, Int.ofNat 5416005848918, Int.ofNat 2486330646135, Int.negSucc 5990113282183, Int.ofNat 2655418149758,
    Int.ofNat 2265432437876, Int.negSucc 3340035036129, Int.ofNat 573098869837, Int.ofNat 1912613470759, Int.negSucc 1009798882430, Int.negSucc 858915932109, Int.ofNat 826090517946, Int.ofNat 168680432966,
    Int.negSucc 608809750718, Int.ofNat 219373811526, Int.ofNat 170135305844, Int.negSucc 60457278744, Int.ofNat 42770531070, Int.negSucc 138521279876, Int.ofNat 12215994529, Int.ofNat 65390825356,
    Int.negSucc 7120687487, Int.ofNat 6551513242, Int.negSucc 21595404305, Int.ofNat 114833294, Int.ofNat 4571571599, Int.ofNat 146647498, Int.ofNat 2374750910, Int.negSucc 1250105865,
    Int.ofNat 24227266, Int.negSucc 263927961, Int.negSucc 16655390, Int.negSucc 1914445, Int.ofNat 3293314, Int.ofNat 2692282, Int.ofNat 556625, Int.ofNat 204978,
    Int.ofNat 25676, Int.ofNat 5512, Int.ofNat 429, Int.ofNat 50, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 102186088376300, Int.negSucc 211295515876888, Int.ofNat 229896767230515, Int.negSucc 257281911599825, Int.ofNat 285278032244398, Int.negSucc 304031831603468, Int.ofNat 299330710262570, Int.negSucc 259632884003409,
    Int.ofNat 178896391330613, Int.negSucc 66852825133772, Int.negSucc 51055277521399, Int.ofNat 140095279704138, Int.negSucc 174677903523685, Int.ofNat 149970889785108, Int.negSucc 78995433815543, Int.negSucc 12731948193575,
    Int.ofNat 88710278492540, Int.negSucc 106551973876485, Int.ofNat 54176940879439, Int.ofNat 25549436097997, Int.negSucc 64773991923177, Int.ofNat 40122365139617, Int.ofNat 7412387028717, Int.negSucc 28642072762399,
    Int.ofNat 17094539081774, Int.ofNat 2080165230792, Int.negSucc 10289167976062, Int.ofNat 7848387349365, Int.negSucc 609120854021, Int.negSucc 5567906598171, Int.ofNat 4971198720193, Int.ofNat 112376699561,
    Int.negSucc 3439246076435, Int.ofNat 2430804416624, Int.ofNat 866689376927, Int.negSucc 1870017020928, Int.ofNat 160840322900, Int.ofNat 1013114517189, Int.negSucc 440847313019, Int.negSucc 446545580444,
    Int.ofNat 385632613091, Int.negSucc 69323784958, Int.ofNat 21131010311, Int.ofNat 162642017690, Int.negSucc 191480006799, Int.negSucc 23140617685, Int.ofNat 40290152042, Int.ofNat 17844608811,
    Int.ofNat 28044816799, Int.negSucc 30319274330, Int.negSucc 3548536262, Int.ofNat 196114832, Int.ofNat 1560053529, Int.ofNat 4254056973, Int.negSucc 1401276173, Int.ofNat 264090178,
    Int.negSucc 536406450, Int.negSucc 45266351, Int.negSucc 23984007, Int.ofNat 3670988, Int.ofNat 5012494, Int.ofNat 1231651, Int.ofNat 517818, Int.ofNat 70634,
    Int.ofNat 16384, Int.ofNat 1355, Int.ofNat 168, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98050151060143, Int.ofNat 193431841771222, Int.negSucc 184475883470341, Int.ofNat 167453893289624, Int.negSucc 139386928604396, Int.ofNat 98158408094598, Int.negSucc 43234936942748, Int.negSucc 21276773332367,
    Int.ofNat 86157142049520, Int.negSucc 136709928327096, Int.ofNat 157773774925083, Int.negSucc 140060155511883, Int.ofNat 86475336888278, Int.negSucc 12716161911396, Int.negSucc 57535702055128, Int.ofNat 97571707846220,
    Int.negSucc 88403441699503, Int.ofNat 32886756150446, Int.ofNat 33329862721906, Int.negSucc 63169962296999, Int.ofNat 40122365139617, Int.ofNat 5578970038138, Int.negSucc 29456186595265, Int.ofNat 20861699766704,
    Int.negSucc 428959521238, Int.negSucc 10627359484573, Int.ofNat 9243573169217, Int.negSucc 2802389064560, Int.negSucc 4167061256465, Int.ofNat 6334826904213, Int.negSucc 2203257750362, Int.negSucc 2770675267420,
    Int.ofNat 3714449761040, Int.negSucc 730377185606, Int.negSucc 1956796093428, Int.ofNat 1509271154173, Int.ofNat 591940860968, Int.negSucc 1184152492066, Int.ofNat 57848361296, Int.ofNat 592516292510,
    Int.negSucc 420198852975, Int.ofNat 41568151634, Int.ofNat 280595211868, Int.negSucc 159346123912, Int.negSucc 41676121372, Int.negSucc 35512320390, Int.ofNat 30035658223, Int.ofNat 60180044401,
    Int.negSucc 27188972129, Int.negSucc 6343732905, Int.negSucc 9389248639, Int.ofNat 2118201839, Int.ofNat 6132318575, Int.negSucc 970835407, Int.ofNat 896985430, Int.negSucc 935607784,
    Int.negSucc 86257208, Int.negSucc 84130613, Int.ofNat 219554, Int.ofNat 7914877, Int.ofNat 2480201, Int.ofNat 1218618, Int.ofNat 182103, Int.ofNat 45792,
    Int.ofNat 4027, Int.ofNat 522, Int.ofNat 20, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14833103337333, Int.ofNat 32817275771966, Int.negSucc 42871691826263, Int.ofNat 58340772461789, Int.negSucc 78523265029484, Int.ofNat 99806533375449, Int.negSucc 118692424731813, Int.ofNat 128543352973398,
    Int.negSucc 124115640530548, Int.ofNat 100252651575875, Int.negSucc 58090754609452, Int.ofNat 3980079815692, Int.ofNat 48174085277165, Int.negSucc 82662326969624, Int.ofNat 86436370820882, Int.negSucc 55946783695701,
    Int.ofNat 3811279391837, Int.ofNat 43824460997021, Int.negSucc 57889230642580, Int.ofNat 33056938770203, Int.ofNat 7412387028717, Int.negSucc 29456186595265, Int.ofNat 22000447224166, Int.negSucc 2138952390461,
    Int.negSucc 10458387763094, Int.ofNat 10205092690775, Int.negSucc 3968999559898, Int.negSucc 2582106092832, Int.ofNat 6243791122559, Int.negSucc 4145841990303, Int.negSucc 1402652799951, Int.ofNat 4121146304059,
    Int.negSucc 2100300460244, Int.negSucc 1178170218038, Int.ofNat 2250001586791, Int.negSucc 340774848290, Int.negSucc 1410323470738, Int.ofNat 709980936295, Int.ofNat 540995962667, Int.negSucc 703955618899,
    Int.ofNat 96384839131, Int.ofNat 289619516546, Int.negSucc 79326127461, Int.ofNat 5253692154, Int.negSucc 132377509664, Int.ofNat 10324879459, Int.ofNat 83975796839, Int.negSucc 7723843048,
    Int.negSucc 1059335772, Int.negSucc 22690821406, Int.ofNat 5476330, Int.ofNat 6587348392, Int.ofNat 312557718, Int.ofNat 2179679689, Int.negSucc 1387576541, Int.negSucc 111329738,
    Int.negSucc 217102511, Int.negSucc 13406491, Int.ofNat 9342807, Int.ofNat 4475625, Int.ofNat 2668803, Int.ofNat 440503, Int.ofNat 120570, Int.ofNat 11275,
    Int.ofNat 1530, Int.ofNat 61, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48601137303793, Int.negSucc 97088831563898, Int.ofNat 96282580117713, Int.negSucc 93990976867330, Int.ofNat 88674756420733, Int.negSucc 78585894595649, Int.ofNat 62133401583063, Int.negSucc 38321165842677,
    Int.ofNat 8357713206329, Int.ofNat 24684237257805, Int.negSucc 54025882947317, Int.ofNat 72469524261352, Int.negSucc 72369075551470, Int.ofNat 52035398239508, Int.negSucc 15554134053248, Int.negSucc 23611759583045,
    Int.ofNat 48782019752990, Int.negSucc 46960962717623, Int.ofNat 20169557778018, Int.ofNat 12442437111872, Int.negSucc 28642072762399, Int.ofNat 20861699766704, Int.negSucc 2138952390461, Int.negSucc 10185881525458,
    Int.ofNat 10886415136562, Int.negSucc 4916697865761, Int.negSucc 1576364263066, Int.ofNat 5519144084109, Int.negSucc 5395710890193, Int.ofNat 534076342308, Int.ofNat 3859200332171, Int.negSucc 3265780058596,
    Int.ofNat 71169652098, Int.ofNat 2169824179083, Int.negSucc 1414952030650, Int.negSucc 791504596274, Int.ofNat 1234069395992, Int.negSucc 23908504635, Int.negSucc 760746486447, Int.ofNat 341710017695,
    Int.ofNat 126267471519, Int.negSucc 52715781659, Int.ofNat 131641684805, Int.negSucc 186488691550, Int.negSucc 39140527720, Int.ofNat 70260407233, Int.ofNat 21403660502, Int.ofNat 20376365306,
    Int.negSucc 34048837209, Int.negSucc 5865654001, Int.ofNat 3493146071, Int.ofNat 2250668320, Int.ofNat 4267535662, Int.negSucc 1676551515, Int.negSucc 36388780, Int.negSucc 467418172,
    Int.negSucc 47787361, Int.ofNat 3269334, Int.ofNat 7002426, Int.ofNat 5426265, Int.ofNat 1000656, Int.ofNat 299583, Int.ofNat 29797, Int.ofNat 4223,
    Int.ofNat 172, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 6532048765763, Int.ofNat 11664302504879, Int.negSucc 7246362815733, Int.ofNat 14124118277, Int.ofNat 10055958032679, Int.negSucc 22283698877833, Int.ofNat 35655702154581, Int.negSucc 48148194550154,
    Int.ofNat 57024893383339, Int.negSucc 59172094150113, Int.ofNat 51815405498706, Int.negSucc 34373868356626, Int.ofNat 9008677068630, Int.ofNat 17856415681075, Int.negSucc 37841102744741, Int.ofNat 42701985473864,
    Int.negSucc 29753200114118, Int.ofNat 5113483030882, Int.ofNat 18015113583997, Int.negSucc 26030824515565, Int.ofNat 17094539081774, Int.negSucc 428959521238, Int.negSucc 10458387763094, Int.ofNat 10886415136562,
    Int.negSucc 5408753422551, Int.negSucc 1260664356882, Int.ofNat 5262706780371, Int.negSucc 5835623590014, Int.ofNat 2148914048938, Int.ofNat 3194260013640, Int.negSucc 4315876040645, Int.ofNat 1310671928521,
    Int.ofNat 1806540085588, Int.negSucc 2213951996923, Int.ofNat 246749768166, Int.ofNat 1400010660646, Int.negSucc 919914856636, Int.negSucc 530039747383, Int.ofNat 762291384078, Int.negSucc 180844823175,
    Int.negSucc 130409995498, Int.ofNat 292634319122, Int.negSucc 152582720973, Int.negSucc 86094933150, Int.ofNat 1832246518, Int.ofNat 41269686773, Int.ofNat 59033775876, Int.negSucc 34860171716,
    Int.negSucc 13633636690, Int.negSucc 5069074151, Int.ofNat 3738984599, Int.ofNat 6936582914, Int.negSucc 1424481824, Int.ofNat 311938892, Int.negSucc 872575302, Int.negSucc 116096417,
    Int.negSucc 23784428, Int.ofNat 8701668, Int.ofNat 10198142, Int.ofNat 2135952, Int.ofNat 703575, Int.ofNat 74441, Int.ofNat 11001, Int.ofNat 459,
    Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21169095254676, Int.ofNat 42536801615130, Int.negSucc 43519560521509, Int.ofNat 44427589919976, Int.negSucc 45112181555931, Int.ofNat 44292877189477, Int.negSucc 41324581106221, Int.ofNat 34944632655922,
    Int.negSucc 24713985593546, Int.ofNat 10792269565451, Int.ofNat 5489858957051, Int.negSucc 20926974131541, Int.ofNat 32091492523933, Int.negSucc 34456502954408, Int.ofNat 27038271305819, Int.negSucc 10671115374048,
    Int.negSucc 7600733911482, Int.ofNat 20476656620892, Int.negSucc 21356185617245, Int.ofNat 11279606161696, Int.ofNat 2080165230792, Int.negSucc 10627359484573, Int.ofNat 10205092690775, Int.negSucc 4916697865761,
    Int.negSucc 1260664356882, Int.ofNat 5327903929044, Int.negSucc 5799403555187, Int.ofNat 2751328322834, Int.ofNat 2344189341511, Int.negSucc 4816094766312, Int.ofNat 2352329864076, Int.ofNat 1474155006874,
    Int.negSucc 2572298291985, Int.ofNat 1035431220958, Int.ofNat 1136080433516, Int.negSucc 1591503196139, Int.negSucc 52630876027, Int.ofNat 1067252300152, Int.negSucc 540202323789, Int.negSucc 207644677428,
    Int.ofNat 410354956897, Int.negSucc 65694938035, Int.negSucc 84775030778, Int.negSucc 100303593415, Int.ofNat 30331083147, Int.ofNat 100767889557, Int.negSucc 18316265666, Int.negSucc 16730398557,
    Int.negSucc 19153288427, Int.ofNat 2643384997, Int.ofNat 9255861463, Int.negSucc 179198231, Int.ofNat 1210007653, Int.negSucc 1426631581, Int.negSucc 226626696, Int.negSucc 97036699,
    Int.ofNat 5697532, Int.ofNat 17577785, Int.ofNat 4285578, Int.ofNat 1564068, Int.ofNat 176052, Int.ofNat 27095, Int.ofNat 1159, Int.ofNat 37,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9311027992388, Int.negSucc 17869947799041, Int.ofNat 16388490994844, Int.negSucc 13257717835240, Int.ofNat 9214003467060, Int.negSucc 3345696629282, Int.negSucc 3295316735233, Int.ofNat 11175360852257,
    Int.negSucc 18451241274380, Int.ofNat 24727474045989, Int.negSucc 27482703743776, Int.ofNat 26084389749924, Int.negSucc 19177841312343, Int.ofNat 8138682569317, Int.ofNat 4632803648759, Int.negSucc 15029689888304,
    Int.ofNat 18915193627977, Int.negSucc 15115122418768, Int.ofNat 5241432390668, Int.ofNat 4806479231853, Int.negSucc 10289167976062, Int.ofNat 9243573169217, Int.negSucc 3968999559898, Int.negSucc 1576364263066,
    Int.ofNat 5262706780371, Int.negSucc 5799403555187, Int.ofNat 2785230235938, Int.ofNat 1704740203225, Int.negSucc 4607713709228, Int.ofNat 3201277705507, Int.ofNat 925998770343, Int.negSucc 2660802390883,
    Int.ofNat 1463787127841, Int.ofNat 595425825426, Int.negSucc 1684819656170, Int.ofNat 550931153829, Int.ofNat 926443126899, Int.negSucc 859479914790, Int.negSucc 76456627488, Int.ofNat 428486767008,
    Int.negSucc 41691408377, Int.negSucc 9274209948, Int.negSucc 173183111081, Int.negSucc 19172773891, Int.ofNat 116077407298, Int.ofNat 14243381877, Int.negSucc 4823989403, Int.negSucc 35305396589,
    Int.negSucc 3543124422, Int.ofNat 9425390078, Int.ofNat 2327692984, Int.ofNat 2992536928, Int.negSucc 2024209396, Int.negSucc 365718818, Int.negSucc 257022116, Int.negSucc 10494495,
    Int.ofNat 27382752, Int.ofNat 8082390, Int.ofNat 3295678, Int.ofNat 394628, Int.ofNat 63170, Int.ofNat 2763, Int.ofNat 91, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7627857351839, Int.negSucc 15535888123097, Int.ofNat 16439429007896, Int.negSucc 17751301987490, Int.ofNat 19315956282798, Int.negSucc 20755587862447, Int.ofNat 21600001313781, Int.negSucc 21348801346625,
    Int.ofNat 19330382286085, Int.negSucc 15298622012802, Int.ofNat 9017839787281, Int.negSucc 1297299293608, Int.negSucc 6790873034049, Int.ofNat 13164786967798, Int.negSucc 15988706115478, Int.ofNat 14085027256595,
    Int.negSucc 7739561773486, Int.negSucc 436154683226, Int.ofNat 7419461211431, Int.negSucc 9972794340147, Int.ofNat 7848387349365, Int.negSucc 2802389064560, Int.negSucc 2582106092832, Int.ofNat 5519144084109,
    Int.negSucc 5835623590014, Int.ofNat 2751328322834, Int.ofNat 1704740203225, Int.negSucc 4367802883622, Int.ofNat 3733831307915, Int.ofNat 145164698131, Int.negSucc 2728139552795, Int.ofNat 1925203306711,
    Int.ofNat 73387133765, Int.negSucc 1445289275535, Int.ofNat 1102055096412, Int.ofNat 348292014141, Int.negSucc 1071261092252, Int.ofNat 362511932204, Int.ofNat 341038037441, Int.negSucc 184467864687,
    Int.ofNat 125810321875, Int.negSucc 149079920237, Int.negSucc 90902713218, Int.ofNat 74598115371, Int.ofNat 50076993373, Int.ofNat 30913749240, Int.negSucc 46322096973, Int.negSucc 16021834950,
    Int.ofNat 5075887684, Int.ofNat 5758512601, Int.ofNat 5910777825, Int.negSucc 2397815131, Int.negSucc 469120220, Int.negSucc 559709519, Int.negSucc 55592762, Int.ofNat 37409238,
    Int.ofNat 14322515, Int.ofNat 6590698, Int.ofNat 839340, Int.ofNat 139573, Int.ofNat 6244, Int.ofNat 209, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7102040141694, Int.ofNat 14090338414849, Int.negSucc 13519596174469, Int.ofNat 12631027638874, Int.negSucc 11064926188896, Int.ofNat 8988146538025, Int.negSucc 5964777414036, Int.ofNat 2421116031145,
    Int.ofNat 1968113977271, Int.negSucc 6210153450423, Int.ofNat 10320867598046, Int.negSucc 12718814447886, Int.ofNat 13361852775822, Int.negSucc 10964509215189, Int.ofNat 6407552777154, Int.negSucc 181230072719,
    Int.negSucc 5589300895471, Int.ofNat 8960972910218, Int.negSucc 9063527094712, Int.ofNat 5416005848918, Int.negSucc 609120854021, Int.negSucc 4167061256465, Int.ofNat 6243791122559, Int.negSucc 5395710890193,
    Int.ofNat 2148914048938, Int.ofNat 2344189341511, Int.negSucc 4607713709228, Int.ofNat 3733831307915, Int.negSucc 255923541107, Int.negSucc 2815039992395, Int.ofNat 2528033518065, Int.negSucc 220763018716,
    Int.negSucc 1380065988429, Int.ofNat 1437063249410, Int.negSucc 260505102603, Int.negSucc 1125627048855, Int.ofNat 937108065446, Int.ofNat 171116747419, Int.negSucc 465100167385, Int.ofNat 279482963924,
    Int.negSucc 17804545873, Int.negSucc 151987672084, Int.negSucc 29390088189, Int.ofNat 69349367457, Int.ofNat 89271091718, Int.negSucc 43596072331, Int.negSucc 32373136646, Int.negSucc 5778894764,
    Int.ofNat 8708321075, Int.ofNat 9885431584, Int.negSucc 2076723991, Int.negSucc 385056154, Int.negSucc 1069808405, Int.negSucc 155053887, Int.ofNat 41537262, Int.ofNat 23827550,
    Int.ofNat 12523813, Int.ofNat 1695623, Int.ofNat 292568, Int.ofNat 13380, Int.ofNat 456, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1600575143928, Int.ofNat 3629666926613, Int.negSucc 3990921855755, Int.ofNat 5158951211189, Int.negSucc 6184211423145, Int.ofNat 7805245276773, Int.negSucc 9046141051660, Int.ofNat 10382764218605,
    Int.negSucc 10879060899404, Int.ofNat 10687722585164, Int.negSucc 9206411005615, Int.ofNat 6443390249818, Int.negSucc 2697494157756, Int.negSucc 1813705337024, Int.ofNat 5577852169461, Int.negSucc 8309099598973,
    Int.ofNat 8259293446654, Int.negSucc 6158409599623, Int.ofNat 1905068004964, Int.ofNat 2486330646135, Int.negSucc 5567906598171, Int.ofNat 6334826904213, Int.negSucc 4145841990303, Int.ofNat 534076342308,
    Int.ofNat 3194260013640, Int.negSucc 4816094766312, Int.ofNat 3201277705507, Int.ofNat 145164698131, Int.negSucc 2815039992395, Int.ofNat 2833123238023, Int.negSucc 306814377361, Int.negSucc 1604693021735,
    Int.ofNat 1523985118377, Int.negSucc 495358826955, Int.negSucc 1008395737453, Int.ofNat 1306382548581, Int.negSucc 62682584038, Int.negSucc 698618622371, Int.ofNat 420886828550, Int.ofNat 136667453320,
    Int.negSucc 176219123330, Int.negSucc 156991997916, Int.ofNat 56655313142, Int.ofNat 151865860427, Int.negSucc 21797377400, Int.negSucc 44775992852, Int.negSucc 23302945411, Int.ofNat 8452224968,
    Int.ofNat 14213411387, Int.negSucc 404370293, Int.ofNat 159304691, Int.negSucc 1844998731, Int.negSucc 345272846, Int.ofNat 27416493, Int.ofNat 37160575, Int.ofNat 22638755,
    Int.ofNat 3256551, Int.ofNat 582367, Int.ofNat 27223, Int.ofNat 944, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4375883643681, Int.negSucc 8813037054181, Int.ofNat 8655025951886, Int.negSucc 8570771512564, Int.ofNat 8120705786581, Int.negSucc 7611045307362, Int.ofNat 6493230804817, Int.negSucc 5172409052364,
    Int.ofNat 3073588056050, Int.negSucc 820503792660, Int.negSucc 1987696174456, Int.ofNat 4441057241925, Int.negSucc 6592794892382, Int.ofNat 7495878745527, Int.negSucc 7047192479740, Int.ofNat 5002889729853,
    Int.negSucc 1691175271649, Int.negSucc 1878588137371, Int.ofNat 4864109967898, Int.negSucc 5990113282183, Int.ofNat 4971198720193, Int.negSucc 2203257750362, Int.negSucc 1402652799951, Int.ofNat 3859200332171,
    Int.negSucc 4315876040645, Int.ofNat 2352329864076, Int.ofNat 925998770343, Int.negSucc 2728139552795, Int.ofNat 2528033518065, Int.negSucc 306814377361, Int.negSucc 1761855533034, Int.ofNat 1491920380522,
    Int.negSucc 374731874410, Int.negSucc 788362351168, Int.ofNat 1276274305942, Int.negSucc 342036150312, Int.negSucc 678031766709, Int.ofNat 550130611340, Int.ofNat 172354995642, Int.negSucc 164518897730,
    Int.negSucc 230707648020, Int.ofNat 12728392738, Int.ofNat 183868909239, Int.ofNat 16439413370, Int.negSucc 40333766125, Int.negSucc 44566327271, Int.ofNat 1183783284, Int.ofNat 17369495600,
    Int.ofNat 3357461437, Int.ofNat 1567694968, Int.negSucc 2912288485, Int.negSucc 671972793, Int.negSucc 25576837, Int.ofNat 54202135, Int.ofNat 38971439, Int.ofNat 5950883,
    Int.ofNat 1101755, Int.ofNat 52631, Int.ofNat 1856, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 408443631191, Int.ofNat 727426862289, Int.negSucc 356938731501, Int.negSucc 184250441854, Int.ofNat 1013735115867, Int.negSucc 1959604613811, Int.ofNat 3147040223326, Int.negSucc 4272847561825,
    Int.ofNat 5440583824486, Int.negSucc 6183224849857, Int.ofNat 6578272098143, Int.negSucc 6115969889979, Int.ofNat 4939559601248, Int.negSucc 2862315154004, Int.ofNat 235732850161, Int.ofNat 2402934817208,
    Int.negSucc 4643477554392, Int.ofNat 5409740823107, Int.negSucc 4947473903056, Int.ofNat 2655418149758, Int.ofNat 112376699561, Int.negSucc 2770675267420, Int.ofNat 4121146304059, Int.negSucc 3265780058596,
    Int.ofNat 1310671928521, Int.ofNat 1474155006874, Int.negSucc 2660802390883, Int.ofNat 1925203306711, Int.negSucc 220763018716, Int.negSucc 1604693021735, Int.ofNat 1491920380522, Int.negSucc 262315287582,
    Int.negSucc 613779942582, Int.ofNat 1005555882456, Int.negSucc 614578501403, Int.negSucc 368736942263, Int.ofNat 680789717338, Int.negSucc 9115842085, Int.negSucc 143310152295, Int.negSucc 173380734112,
    Int.negSucc 43283655478, Int.ofNat 146356702517, Int.ofNat 59306042165, Int.negSucc 4554610757, Int.negSucc 63392200565, Int.negSucc 17097626579, Int.ofNat 17089982548, Int.ofNat 9839679108,
    Int.ofNat 4337285992, Int.negSucc 4242992695, Int.negSucc 1184495965, Int.negSucc 146933056, Int.ofNat 73674228, Int.ofNat 63953254, Int.ofNat 10354324, Int.ofNat 1982564,
    Int.ofNat 96774, Int.ofNat 3473, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2688561555334, Int.ofNat 5445367403179, Int.negSucc 5475972262345, Int.ofNat 5592858243583, Int.negSucc 5638289046081, Int.ofNat 5615446358880, Int.negSucc 5458524426591, Int.ofNat 4984712609914,
    Int.negSucc 4329123935072, Int.ofNat 3098200261046, Int.negSucc 1779205798835, Int.negSucc 177132522050, Int.ofNat 1812479842221, Int.negSucc 3720938891679, Int.ofNat 4611575313659, Int.negSucc 5080811772891,
    Int.ofNat 4134511364780, Int.negSucc 2432934420229, Int.ofNat 120554252685, Int.ofNat 2265432437876, Int.negSucc 3439246076435, Int.ofNat 3714449761040, Int.negSucc 2100300460244, Int.ofNat 71169652098,
    Int.ofNat 1806540085588, Int.negSucc 2572298291985, Int.ofNat 1463787127841, Int.ofNat 73387133765, Int.negSucc 1380065988429, Int.ofNat 1523985118377, Int.negSucc 374731874410, Int.negSucc 613779942582,
    Int.ofNat 853518321565, Int.negSucc 789112512485, Int.ofNat 23242612815, Int.ofNat 805289986288, Int.negSucc 368358041556, Int.negSucc 140331441595, Int.ofNat 38349425831, Int.negSucc 85010656671,
    Int.ofNat 17088865367, Int.ofNat 90296212908, Int.ofNat 72481987536, Int.negSucc 72017459296, Int.negSucc 49170890909, Int.ofNat 10876954429, Int.ofNat 19337184943, Int.ofNat 8958142553,
    Int.negSucc 5737597436, Int.negSucc 1925677290, Int.negSucc 372731509, Int.ofNat 92797324, Int.ofNat 100143848, Int.ofNat 17165965, Int.ofNat 3395673, Int.ofNat 169355,
    Int.ofNat 6187, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1129895617706, Int.negSucc 2435745991359, Int.ofNat 2002914714968, Int.negSucc 1915629468364, Int.ofNat 1194440038244, Int.negSucc 809111049079, Int.negSucc 216873104493, Int.ofNat 890126113691,
    Int.negSucc 2105465570984, Int.ofNat 2883150745652, Int.negSucc 3902792807768, Int.ofNat 4332570156730, Int.negSucc 4510590717761, Int.ofNat 4027766006458, Int.negSucc 2872548021180, Int.ofNat 1385198392932,
    Int.ofNat 652277150931, Int.negSucc 2145943152599, Int.ofNat 3405178289131, Int.negSucc 3340035036129, Int.ofNat 2430804416624, Int.negSucc 730377185606, Int.negSucc 1178170218038, Int.ofNat 2169824179083,
    Int.negSucc 2213951996923, Int.ofNat 1035431220958, Int.ofNat 595425825426, Int.negSucc 1445289275535, Int.ofNat 1437063249410, Int.negSucc 495358826955, Int.negSucc 788362351168, Int.ofNat 1005555882456,
    Int.negSucc 789112512485, Int.ofNat 200440043669, Int.ofNat 886035615088, Int.negSucc 726771826261, Int.negSucc 159762663002, Int.ofNat 342631156736, Int.negSucc 96724228148, Int.negSucc 190825296544,
    Int.ofNat 96961840185, Int.ofNat 189590358844, Int.negSucc 64361517609, Int.negSucc 95086985414, Int.negSucc 3105354219, Int.ofNat 31619227360, Int.ofNat 15755156895, Int.negSucc 7232513149,
    Int.negSucc 2918593903, Int.negSucc 739406783, Int.ofNat 107327788, Int.ofNat 149773050, Int.ofNat 27131853, Int.ofNat 5539262, Int.ofNat 282258, Int.ofNat 10500,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1477769922666, Int.negSucc 3031557771496, Int.ofNat 3105950367080, Int.negSucc 3300363200390, Int.ofNat 3490487913016, Int.negSucc 3699220383185, Int.ofNat 3887279968649, Int.negSucc 3918651874973,
    Int.ofNat 3892102671769, Int.negSucc 3491999607162, Int.ofNat 3003878257719, Int.negSucc 2000526252028, Int.ofNat 974268428975, Int.ofNat 437169491949, Int.negSucc 1617334061080, Int.ofNat 2673803605754,
    Int.negSucc 3148468072880, Int.ofNat 2910932495099, Int.negSucc 2068614200451, Int.ofNat 573098869837, Int.ofNat 866689376927, Int.negSucc 1956796093428, Int.ofNat 2250001586791, Int.negSucc 1414952030650,
    Int.ofNat 246749768166, Int.ofNat 1136080433516, Int.negSucc 1684819656170, Int.ofNat 1102055096412, Int.negSucc 260505102603, Int.negSucc 1008395737453, Int.ofNat 1276274305942, Int.negSucc 614578501403,
    Int.ofNat 23242612815, Int.ofNat 886035615088, Int.negSucc 876698319763, Int.negSucc 180748390198, Int.ofNat 611928026190, Int.negSucc 84107972671, Int.negSucc 424915388859, Int.ofNat 78877554995,
    Int.ofNat 330931781063, Int.negSucc 39549416536, Int.negSucc 151193068666, Int.negSucc 25006915299, Int.ofNat 45858768672, Int.ofNat 24707995914, Int.negSucc 8534715857, Int.negSucc 4153214390,
    Int.negSucc 1273586809, Int.ofNat 112188337, Int.ofNat 214127181, Int.ofNat 40905837, Int.ofNat 8610867, Int.ofNat 448293, Int.ofNat 16985, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1337993056879, Int.ofNat 2678211748037, Int.negSucc 2566777576216, Int.ofNat 2442462718912, Int.negSucc 2195846015519, Int.ofNat 1889074929222, Int.negSucc 1460318224620, Int.ofNat 913550671704,
    Int.negSucc 292193432789, Int.negSucc 472363707423, Int.ofNat 1168216599688, Int.negSucc 1940769313935, Int.ofNat 2396213890175, Int.negSucc 2750271275225, Int.ofNat 2559277683773, Int.negSucc 2085372033813,
    Int.ofNat 1156176040790, Int.ofNat 13764592256, Int.negSucc 1010729669696, Int.ofNat 1912613470759, Int.negSucc 1870017020928, Int.ofNat 1509271154173, Int.negSucc 340774848290, Int.negSucc 791504596274,
    Int.ofNat 1400010660646, Int.negSucc 1591503196139, Int.ofNat 550931153829, Int.ofNat 348292014141, Int.negSucc 1125627048855, Int.ofNat 1306382548581, Int.negSucc 342036150312, Int.negSucc 368736942263,
    Int.ofNat 805289986288, Int.negSucc 726771826261, Int.negSucc 180748390198, Int.ofNat 719322338380, Int.negSucc 68491157561, Int.negSucc 610143873310, Int.ofNat 49104928185, Int.ofNat 468118390055,
    Int.negSucc 3701085616, Int.negSucc 210220492151, Int.negSucc 52589016608, Int.ofNat 60721444108, Int.ofNat 35310713536, Int.negSucc 9478072061, Int.negSucc 5577042025, Int.negSucc 1979781498,
    Int.ofNat 102733029, Int.ofNat 292884556, Int.ofNat 58855687, Int.ofNat 12762174, Int.ofNat 678843, Int.ofNat 26205, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 450358185183, Int.ofNat 790741042483, Int.negSucc 1019657642610, Int.ofNat 1027171674410, Int.negSucc 1351655246773, Int.ofNat 1449474153105, Int.negSucc 1803278200207, Int.ofNat 1921972084182,
    Int.negSucc 2171272736912, Int.ofNat 2187372741363, Int.negSucc 2135541365071, Int.ofNat 1906737854066, Int.negSucc 1386778958122, Int.ofNat 876187397791, Int.ofNat 44914042450, Int.negSucc 600100227873,
    Int.ofNat 1443393296648, Int.negSucc 1550343967668, Int.ofNat 1623591952192, Int.negSucc 1009798882430, Int.ofNat 160840322900, Int.ofNat 591940860968, Int.negSucc 1410323470738, Int.ofNat 1234069395992,
    Int.negSucc 919914856636, Int.negSucc 52630876027, Int.ofNat 926443126899, Int.negSucc 1071261092252, Int.ofNat 937108065446, Int.negSucc 62682584038, Int.negSucc 678031766709, Int.ofNat 680789717338,
    Int.negSucc 368358041556, Int.negSucc 159762663002, Int.ofNat 611928026190, Int.negSucc 68491157561, Int.negSucc 680608568508, Int.ofNat 27131567899, Int.ofNat 568220906345, Int.ofNat 31487542609,
    Int.negSucc 262614740867, Int.negSucc 81283016162, Int.ofNat 74591878216, Int.ofNat 46539376678, Int.negSucc 9981755554, Int.negSucc 7093591744, Int.negSucc 2829494776, Int.ofNat 76405331,
    Int.ofNat 383565522, Int.ofNat 80847379, Int.ofNat 18041513, Int.ofNat 980552, Int.ofNat 38581, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 853598079797, Int.negSucc 1603674052741, Int.ofNat 1688973798457, Int.negSucc 1541508531050, Int.ofNat 1604876292741, Int.negSucc 1362610335498, Int.ofNat 1374669361840, Int.negSucc 978992659924,
    Int.ofNat 902109524522, Int.negSucc 329438220058, Int.ofNat 157931005422, Int.ofNat 509725836080, Int.negSucc 695437478650, Int.ofNat 1214417034054, Int.negSucc 1236890496508, Int.ofNat 1270978176259,
    Int.negSucc 981872373749, Int.ofNat 395361745174, Int.ofNat 70360500779, Int.negSucc 858915932109, Int.ofNat 1013114517189, Int.negSucc 1184152492066, Int.ofNat 709980936295, Int.negSucc 23908504635,
    Int.negSucc 530039747383, Int.ofNat 1067252300152, Int.negSucc 859479914790, Int.ofNat 362511932204, Int.ofNat 171116747419, Int.negSucc 698618622371, Int.ofNat 550130611340, Int.negSucc 9115842085,
    Int.negSucc 140331441595, Int.ofNat 342631156736, Int.negSucc 84107972671, Int.negSucc 610143873310, Int.ofNat 27131567899, Int.ofNat 604933453574, Int.ofNat 53231641068, Int.negSucc 298806822756,
    Int.negSucc 105194588511, Int.ofNat 85863368508, Int.ofNat 56973034398, Int.negSucc 10084388815, Int.negSucc 8570806083, Int.negSucc 3756263439, Int.ofNat 34260034, Int.ofNat 481285964,
    Int.ofNat 106064565, Int.ofNat 24336305, Int.ofNat 1351572, Int.ofNat 54222, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35502548515, Int.ofNat 116513680379, Int.ofNat 130404508665, Int.negSucc 10030896082, Int.ofNat 303153062087, Int.negSucc 254057135560, Int.ofNat 562364132499, Int.negSucc 575844198786,
    Int.ofNat 832916547464, Int.negSucc 872027837159, Int.ofNat 969365642644, Int.negSucc 963683410540, Int.ofNat 786018902296, Int.negSucc 664871191496, Int.ofNat 194397061137, Int.ofNat 28944474932,
    Int.negSucc 581469700236, Int.ofNat 739809935717, Int.negSucc 954645495557, Int.ofNat 826090517946, Int.negSucc 440847313019, Int.ofNat 57848361296, Int.ofNat 540995962667, Int.negSucc 760746486447,
    Int.ofNat 762291384078, Int.negSucc 540202323789, Int.negSucc 76456627488, Int.ofNat 341038037441, Int.negSucc 465100167385, Int.ofNat 420886828550, Int.ofNat 172354995642, Int.negSucc 143310152295,
    Int.ofNat 38349425831, Int.negSucc 96724228148, Int.negSucc 424915388859, Int.ofNat 49104928185, Int.ofNat 568220906345, Int.ofNat 53231641068, Int.negSucc 311736731135, Int.negSucc 118814264941,
    Int.ofNat 93205186052, Int.ofNat 65063375244, Int.negSucc 9933527044, Int.negSucc 9858811643, Int.negSucc 4660377397, Int.negSucc 18315159, Int.ofNat 578968874, Int.ofNat 132932302,
    Int.ofNat 31333493, Int.ofNat 1778384, Int.ofNat 72771, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 355628523041, Int.ofNat 653503589370, Int.negSucc 715373154314, Int.ofNat 646639812285, Int.negSucc 713372982299, Int.ofNat 607393799637, Int.negSucc 663315371921, Int.ofNat 489720449887,
    Int.negSucc 504762757750, Int.ofNat 246680181810, Int.negSucc 190360173426, Int.negSucc 123653812394, Int.ofNat 250801214989, Int.negSucc 514939117026, Int.ofNat 646323455226, Int.negSucc 694550952552,
    Int.ofNat 706433095615, Int.negSucc 438795914956, Int.ofNat 252508396597, Int.ofNat 168680432966, Int.negSucc 446545580444, Int.ofNat 592516292510, Int.negSucc 703955618899, Int.ofNat 341710017695,
    Int.negSucc 180844823175, Int.negSucc 207644677428, Int.ofNat 428486767008, Int.negSucc 184467864687, Int.ofNat 279482963924, Int.ofNat 136667453320, Int.negSucc 164518897730, Int.negSucc 173380734112,
    Int.negSucc 85010656671, Int.negSucc 190825296544, Int.ofNat 78877554995, Int.ofNat 468118390055, Int.ofNat 31487542609, Int.negSucc 298806822756, Int.negSucc 118814264941, Int.ofNat 95751968348,
    Int.ofNat 69489169664, Int.negSucc 9728609484, Int.negSucc 10813706118, Int.negSucc 5424396103, Int.negSucc 72195483, Int.ofNat 668073411, Int.ofNat 159203590, Int.ofNat 38516933,
    Int.ofNat 2234380, Int.ofNat 93296, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 10918124658, Int.negSucc 44014540692, Int.negSucc 3439144494, Int.ofNat 15971340112, Int.negSucc 79495561230, Int.ofNat 136392225389, Int.negSucc 202512640878, Int.ofNat 307520365881,
    Int.negSucc 351904759407, Int.ofNat 490383361577, Int.negSucc 474936934757, Int.ofNat 600434239299, Int.negSucc 485658337756, Int.ofNat 521695529213, Int.negSucc 305950194970, Int.ofNat 185229539942,
    Int.ofNat 41933203904, Int.negSucc 301546726735, Int.ofNat 361553258275, Int.negSucc 608809750718, Int.ofNat 385632613091, Int.negSucc 420198852975, Int.ofNat 96384839131, Int.ofNat 126267471519,
    Int.negSucc 130409995498, Int.ofNat 410354956897, Int.negSucc 41691408377, Int.ofNat 125810321875, Int.negSucc 17804545873, Int.negSucc 176219123330, Int.negSucc 230707648020, Int.negSucc 43283655478,
    Int.ofNat 17088865367, Int.ofNat 96961840185, Int.ofNat 330931781063, Int.negSucc 3701085616, Int.negSucc 262614740867, Int.negSucc 105194588511, Int.ofNat 93205186052, Int.ofNat 69489169664,
    Int.negSucc 9638377334, Int.negSucc 11322287085, Int.negSucc 5936757477, Int.negSucc 116511300, Int.ofNat 739766037, Int.ofNat 182230704, Int.ofNat 45214468, Int.ofNat 2681256,
    Int.ofNat 114288, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 239905026440, Int.negSucc 357512163102, Int.ofNat 484344461792, Int.negSucc 367445744197, Int.ofNat 490835870471, Int.negSucc 376742837546, Int.ofNat 477538898022, Int.negSucc 363948798851,
    Int.ofNat 409552220729, Int.negSucc 300129486408, Int.ofNat 249843337463, Int.negSucc 162640732390, Int.negSucc 11661151963, Int.ofNat 38009014622, Int.negSucc 315007942691, Int.ofNat 233138111113,
    Int.negSucc 510507571078, Int.ofNat 313251271798, Int.negSucc 430298323366, Int.ofNat 219373811526, Int.negSucc 69323784958, Int.ofNat 41568151634, Int.ofNat 289619516546, Int.negSucc 52715781659,
    Int.ofNat 292634319122, Int.negSucc 65694938035, Int.negSucc 9274209948, Int.negSucc 149079920237, Int.negSucc 151987672084, Int.negSucc 156991997916, Int.ofNat 12728392738, Int.ofNat 146356702517,
    Int.ofNat 90296212908, Int.ofNat 189590358844, Int.negSucc 39549416536, Int.negSucc 210220492151, Int.negSucc 81283016162, Int.ofNat 85863368508, Int.ofNat 65063375244, Int.negSucc 9728609484,
    Int.negSucc 11322287085, Int.negSucc 6117273037, Int.negSucc 141538703, Int.ofNat 786323444, Int.ofNat 199388156, Int.ofNat 50694239, Int.ofNat 3073635, Int.ofNat 133801,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 108548914034, Int.ofNat 141896224690, Int.negSucc 207077556955, Int.ofNat 104687258723, Int.negSucc 174790768053, Int.ofNat 27357051309, Int.negSucc 115086709797, Int.negSucc 90687315409,
    Int.negSucc 24830783138, Int.negSucc 237179328856, Int.ofNat 88766956715, Int.negSucc 374264312199, Int.ofNat 199894964539, Int.negSucc 435013580006, Int.ofNat 265499301896, Int.negSucc 349136110981,
    Int.ofNat 247223178160, Int.negSucc 108100894017, Int.ofNat 147721265433, Int.ofNat 170135305844, Int.ofNat 21131010311, Int.ofNat 280595211868, Int.negSucc 79326127461, Int.ofNat 131641684805,
    Int.negSucc 152582720973, Int.negSucc 84775030778, Int.negSucc 173183111081, Int.negSucc 90902713218, Int.negSucc 29390088189, Int.ofNat 56655313142, Int.ofNat 183868909239, Int.ofNat 59306042165,
    Int.ofNat 72481987536, Int.negSucc 64361517609, Int.negSucc 151193068666, Int.negSucc 52589016608, Int.ofNat 74591878216, Int.ofNat 56973034398, Int.negSucc 9933527044, Int.negSucc 10813706118,
    Int.negSucc 5936757477, Int.negSucc 141538703, Int.ofNat 802467660, Int.ofNat 208558497, Int.ofNat 54293368, Int.ofNat 3366362, Int.ofNat 149730, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 143923085889, Int.ofNat 63339223631, Int.negSucc 297043823503, Int.ofNat 84569300422, Int.negSucc 321131307373, Int.ofNat 124771251809, Int.negSucc 348771669011, Int.ofNat 177586761099,
    Int.negSucc 359530849866, Int.ofNat 229993299578, Int.negSucc 325913592578, Int.ofNat 261666206572, Int.negSucc 224283589287, Int.ofNat 249961489159, Int.negSucc 57375535618, Int.ofNat 181964964652,
    Int.ofNat 122209873453, Int.ofNat 67423016827, Int.ofNat 218919476312, Int.negSucc 60457278744, Int.ofNat 162642017690, Int.negSucc 159346123912, Int.ofNat 5253692154, Int.negSucc 186488691550,
    Int.negSucc 86094933150, Int.negSucc 100303593415, Int.negSucc 19172773891, Int.ofNat 74598115371, Int.ofNat 69349367457, Int.ofNat 151865860427, Int.ofNat 16439413370, Int.negSucc 4554610757,
    Int.negSucc 72017459296, Int.negSucc 95086985414, Int.negSucc 25006915299, Int.ofNat 60721444108, Int.ofNat 46539376678, Int.negSucc 10084388815, Int.negSucc 9858811643, Int.negSucc 5424396103,
    Int.negSucc 116511300, Int.ofNat 786323444, Int.ofNat 208558497, Int.ofNat 55548555, Int.ofNat 3522937, Int.ofNat 160176, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 122986414851, Int.negSucc 253602799440, Int.ofNat 249369094043, Int.negSucc 240566676748, Int.ofNat 257380209359, Int.negSucc 210350058774, Int.ofNat 263424440115, Int.negSucc 156779426372,
    Int.ofNat 256854361182, Int.negSucc 76563544038, Int.ofNat 224960456793, Int.ofNat 23016609757, Int.ofNat 157953060475, Int.ofNat 117066905206, Int.ofNat 56652833766, Int.ofNat 165675395024,
    Int.negSucc 60608306618, Int.ofNat 136517513212, Int.negSucc 157770551765, Int.ofNat 42770531070, Int.negSucc 191480006799, Int.negSucc 41676121372, Int.negSucc 132377509664, Int.negSucc 39140527720,
    Int.ofNat 1832246518, Int.ofNat 30331083147, Int.ofNat 116077407298, Int.ofNat 50076993373, Int.ofNat 89271091718, Int.negSucc 21797377400, Int.negSucc 40333766125, Int.negSucc 63392200565,
    Int.negSucc 49170890909, Int.negSucc 3105354219, Int.ofNat 45858768672, Int.ofNat 35310713536, Int.negSucc 9981755554, Int.negSucc 8570806083, Int.negSucc 4660377397, Int.negSucc 72195483,
    Int.ofNat 739766037, Int.ofNat 199388156, Int.ofNat 54293368, Int.ofNat 3522937, Int.ofNat 163816, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8823311521, Int.ofNat 212774854615, Int.negSucc 10249124291, Int.ofNat 202065658389, Int.ofNat 11251490342, Int.ofNat 177960482464, Int.ofNat 44079635270, Int.ofNat 136289122087,
    Int.ofNat 81656502966, Int.ofNat 74067544787, Int.ofNat 112239084124, Int.negSucc 6363378695, Int.ofNat 120567494027, Int.negSucc 92900816624, Int.ofNat 95394003809, Int.negSucc 162001047143,
    Int.ofNat 42025698469, Int.negSucc 184055735317, Int.negSucc 10239813367, Int.negSucc 138521279876, Int.negSucc 23140617685, Int.negSucc 35512320390, Int.ofNat 10324879459, Int.ofNat 70260407233,
    Int.ofNat 41269686773, Int.ofNat 100767889557, Int.ofNat 14243381877, Int.ofNat 30913749240, Int.negSucc 43596072331, Int.negSucc 44775992852, Int.negSucc 44566327271, Int.negSucc 17097626579,
    Int.ofNat 10876954429, Int.ofNat 31619227360, Int.ofNat 24707995914, Int.negSucc 9478072061, Int.negSucc 7093591744, Int.negSucc 3756263439, Int.negSucc 18315159, Int.ofNat 668073411,
    Int.ofNat 182230704, Int.ofNat 50694239, Int.ofNat 3366362, Int.ofNat 160176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7966366833, Int.ofNat 79284644331, Int.ofNat 8412178975, Int.ofNat 81942542775, Int.negSucc 13803019803, Int.ofNat 85103245573, Int.negSucc 49110762707, Int.ofNat 84786151673,
    Int.negSucc 93142011132, Int.ofNat 76349361752, Int.negSucc 136978698881, Int.ofNat 57087377541, Int.negSucc 166562331757, Int.ofNat 29927900605, Int.negSucc 165455050044, Int.ofNat 5570479006,
    Int.negSucc 122637117107, Int.negSucc 1832371064, Int.negSucc 43934413161, Int.ofNat 12215994529, Int.ofNat 40290152042, Int.ofNat 30035658223, Int.ofNat 83975796839, Int.ofNat 21403660502,
    Int.ofNat 59033775876, Int.negSucc 18316265666, Int.negSucc 4823989403, Int.negSucc 46322096973, Int.negSucc 32373136646, Int.negSucc 23302945411, Int.ofNat 1183783284, Int.ofNat 17089982548,
    Int.ofNat 19337184943, Int.ofNat 15755156895, Int.negSucc 8534715857, Int.negSucc 5577042025, Int.negSucc 2829494776, Int.ofNat 34260034, Int.ofNat 578968874, Int.ofNat 159203590,
    Int.ofNat 45214468, Int.ofNat 3073635, Int.ofNat 149730, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25951913044, Int.negSucc 133170661205, Int.ofNat 50882539906, Int.negSucc 138567389566, Int.ofNat 47599572525, Int.negSucc 146870752249, Int.ofNat 41648582035, Int.negSucc 153059081849,
    Int.ofNat 33144960922, Int.negSucc 149986637040, Int.ofNat 23633956752, Int.negSucc 130076752538, Int.ofNat 16456165770, Int.negSucc 88982742873, Int.ofNat 15362475699, Int.negSucc 30692719469,
    Int.ofNat 20742504517, Int.ofNat 28904522417, Int.ofNat 25661565371, Int.ofNat 65390825356, Int.ofNat 17844608811, Int.ofNat 60180044401, Int.negSucc 7723843048, Int.ofNat 20376365306,
    Int.negSucc 34860171716, Int.negSucc 16730398557, Int.negSucc 35305396589, Int.negSucc 16021834950, Int.negSucc 5778894764, Int.ofNat 8452224968, Int.ofNat 17369495600, Int.ofNat 9839679108,
    Int.ofNat 8958142553, Int.negSucc 7232513149, Int.negSucc 4153214390, Int.negSucc 1979781498, Int.ofNat 76405331, Int.ofNat 481285964, Int.ofNat 132932302, Int.ofNat 38516933,
    Int.ofNat 2681256, Int.ofNat 133801, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 60262616187, Int.ofNat 31284193775, Int.negSucc 118410937503, Int.ofNat 30509387153, Int.negSucc 111367531326, Int.ofNat 29163934968, Int.negSucc 97586011238, Int.ofNat 27690409912,
    Int.negSucc 75091397882, Int.ofNat 26680784422, Int.negSucc 43402241721, Int.ofNat 26418634254, Int.negSucc 5610793902, Int.ofNat 25973790347, Int.ofNat 30232885668, Int.ofNat 22427902634,
    Int.ofNat 52429780935, Int.ofNat 11767385414, Int.ofNat 51335377844, Int.negSucc 7120687487, Int.ofNat 28044816799, Int.negSucc 27188972129, Int.negSucc 1059335772, Int.negSucc 34048837209,
    Int.negSucc 13633636690, Int.negSucc 19153288427, Int.negSucc 3543124422, Int.ofNat 5075887684, Int.ofNat 8708321075, Int.ofNat 14213411387, Int.ofNat 3357461437, Int.ofNat 4337285992,
    Int.negSucc 5737597436, Int.negSucc 2918593903, Int.negSucc 1273586809, Int.ofNat 102733029, Int.ofNat 383565522, Int.ofNat 106064565, Int.ofNat 31333493, Int.ofNat 2234380,
    Int.ofNat 114288, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16273792227, Int.negSucc 31684507437, Int.ofNat 32287180972, Int.negSucc 25872890725, Int.ofNat 31454146304, Int.negSucc 14568159405, Int.ofNat 29860381586, Int.ofNat 1189695447,
    Int.ofNat 27087207984, Int.ofNat 19022195816, Int.ofNat 22375635948, Int.ofNat 34831383401, Int.ofNat 14676790142, Int.ofNat 43363150926, Int.ofNat 3205146397, Int.ofNat 40337345385,
    Int.negSucc 11239047142, Int.ofNat 25814443101, Int.negSucc 24706629033, Int.ofNat 6551513242, Int.negSucc 30319274330, Int.negSucc 6343732905, Int.negSucc 22690821406, Int.negSucc 5865654001,
    Int.negSucc 5069074151, Int.ofNat 2643384997, Int.ofNat 9425390078, Int.ofNat 5758512601, Int.ofNat 9885431584, Int.negSucc 404370293, Int.ofNat 1567694968, Int.negSucc 4242992695,
    Int.negSucc 1925677290, Int.negSucc 739406783, Int.ofNat 112188337, Int.ofNat 292884556, Int.ofNat 80847379, Int.ofNat 24336305, Int.ofNat 1778384, Int.ofNat 93296,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11400911129, Int.ofNat 18524423118, Int.ofNat 23973671943, Int.ofNat 16903154233, Int.ofNat 27115427342, Int.ofNat 13545040737, Int.ofNat 31103136731, Int.ofNat 8278194693,
    Int.ofNat 34132666876, Int.ofNat 1028892225, Int.ofNat 34062777446, Int.negSucc 7876224334, Int.ofNat 29227256822, Int.negSucc 17265482228, Int.ofNat 19642566273, Int.negSucc 24756462931,
    Int.ofNat 7953392691, Int.negSucc 27050938858, Int.negSucc 1102597881, Int.negSucc 21595404305, Int.negSucc 3548536262, Int.negSucc 9389248639, Int.ofNat 5476330, Int.ofNat 3493146071,
    Int.ofNat 3738984599, Int.ofNat 9255861463, Int.ofNat 2327692984, Int.ofNat 5910777825, Int.negSucc 2076723991, Int.ofNat 159304691, Int.negSucc 2912288485, Int.negSucc 1184495965,
    Int.negSucc 372731509, Int.ofNat 107327788, Int.ofNat 214127181, Int.ofNat 58855687, Int.ofNat 18041513, Int.ofNat 1351572, Int.ofNat 72771, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3729998622, Int.ofNat 26907976797, Int.negSucc 8244541160, Int.ofNat 26489699251, Int.negSucc 10522272397, Int.ofNat 25308934491, Int.negSucc 14030002110, Int.ofNat 22829196483,
    Int.negSucc 18220932438, Int.ofNat 18633921202, Int.negSucc 22149946856, Int.ofNat 12851744203, Int.negSucc 24445117745, Int.ofNat 6498956506, Int.negSucc 23548356113, Int.ofNat 1373433444,
    Int.negSucc 18409284414, Int.negSucc 820823290, Int.negSucc 9552366386, Int.ofNat 114833294, Int.ofNat 196114832, Int.ofNat 2118201839, Int.ofNat 6587348392, Int.ofNat 2250668320,
    Int.ofNat 6936582914, Int.negSucc 179198231, Int.ofNat 2992536928, Int.negSucc 2397815131, Int.negSucc 385056154, Int.negSucc 1844998731, Int.negSucc 671972793, Int.negSucc 146933056,
    Int.ofNat 92797324, Int.ofNat 149773050, Int.ofNat 40905837, Int.ofNat 12762174, Int.ofNat 980552, Int.ofNat 54222, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6861730395, Int.negSucc 21487316526, Int.ofNat 13307594511, Int.negSucc 21818276793, Int.ofNat 12060676649, Int.negSucc 22233802332, Int.ofNat 10025363669, Int.negSucc 22255726269,
    Int.ofNat 7387786960, Int.negSucc 21235522807, Int.ofNat 4573674750, Int.negSucc 18517471186, Int.ofNat 2227909112, Int.negSucc 13747417362, Int.ofNat 971017973, Int.negSucc 7283619155,
    Int.ofNat 959199348, Int.negSucc 480184772, Int.ofNat 1548429108, Int.ofNat 4571571599, Int.ofNat 1560053529, Int.ofNat 6132318575, Int.ofNat 312557718, Int.ofNat 4267535662,
    Int.negSucc 1424481824, Int.ofNat 1210007653, Int.negSucc 2024209396, Int.negSucc 469120220, Int.negSucc 1069808405, Int.negSucc 345272846, Int.negSucc 25576837, Int.ofNat 73674228,
    Int.ofNat 100143848, Int.ofNat 27131853, Int.ofNat 8610867, Int.ofNat 678843, Int.ofNat 38581, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8569573531, Int.ofNat 5282930247, Int.negSucc 16849508106, Int.ofNat 4876456301, Int.negSucc 15924104399, Int.ofNat 4141679502, Int.negSucc 14220009566, Int.ofNat 3235769502,
    Int.negSucc 11589609935, Int.ofNat 2374606209, Int.negSucc 8016078426, Int.ofNat 1762670277, Int.negSucc 3774884506, Int.ofNat 1471391954, Int.ofNat 460037225, Int.ofNat 1332462209,
    Int.ofNat 3701877330, Int.ofNat 981526563, Int.ofNat 5041596465, Int.ofNat 146647498, Int.ofNat 4254056973, Int.negSucc 970835407, Int.ofNat 2179679689, Int.negSucc 1676551515,
    Int.ofNat 311938892, Int.negSucc 1426631581, Int.negSucc 365718818, Int.negSucc 559709519, Int.negSucc 155053887, Int.ofNat 27416493, Int.ofNat 54202135, Int.ofNat 63953254,
    Int.ofNat 17165965, Int.ofNat 5539262, Int.ofNat 448293, Int.ofNat 26205, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1306046651, Int.negSucc 6136451807, Int.ofNat 2536034956, Int.negSucc 5469477977, Int.ofNat 2324884053, Int.negSucc 4170397098, Int.ofNat 2023158672, Int.negSucc 2339843351,
    Int.ofNat 1682580143, Int.negSucc 191392812, Int.ofNat 1330414311, Int.ofNat 1917372248, Int.ofNat 941429851, Int.ofNat 3518032773, Int.ofNat 445069654, Int.ofNat 4170882551,
    Int.negSucc 203274979, Int.ofNat 3696586646, Int.negSucc 909825915, Int.ofNat 2374750910, Int.negSucc 1401276173, Int.ofNat 896985430, Int.negSucc 1387576541, Int.negSucc 36388780,
    Int.negSucc 872575302, Int.negSucc 226626696, Int.negSucc 257022116, Int.negSucc 55592762, Int.ofNat 41537262, Int.ofNat 37160575, Int.ofNat 38971439, Int.ofNat 10354324,
    Int.ofNat 3395673, Int.ofNat 282258, Int.ofNat 16985, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 497815031, Int.ofNat 1175779553, Int.ofNat 1158785321, Int.ofNat 1075740038, Int.ofNat 1613487454, Int.ofNat 883045385, Int.ofNat 2254974165, Int.ofNat 608449427,
    Int.ofNat 2912431202, Int.ofNat 261611218, Int.ofNat 3371252898, Int.negSucc 146889798, Int.ofNat 3428087857, Int.negSucc 590411941, Int.ofNat 2978172080, Int.negSucc 1001578473,
    Int.ofNat 2101128653, Int.negSucc 1262811702, Int.ofNat 1076089255, Int.negSucc 1250105865, Int.ofNat 264090178, Int.negSucc 935607784, Int.negSucc 111329738, Int.negSucc 467418172,
    Int.negSucc 116096417, Int.negSucc 97036699, Int.negSucc 10494495, Int.ofNat 37409238, Int.ofNat 23827550, Int.ofNat 22638755, Int.ofNat 5950883, Int.ofNat 1982564,
    Int.ofNat 169355, Int.ofNat 10500, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r2_e0_M : List (List Int) := bx_LHA_3_r2_e0_p0 ++ bx_LHA_3_r2_e0_p1 ++ bx_LHA_3_r2_e0_p2 ++ bx_LHA_3_r2_e0_p3 ++ bx_LHA_3_r2_e0_p4 ++ bx_LHA_3_r2_e0_p5 ++ bx_LHA_3_r2_e0_p6
private def bx_LHA_3_r2_e0 : List (List Int) × Nat := (bx_LHA_3_r2_e0_M, 2502375962041284)
private def bx_LHA_3_r2 : List (List (List Int) × Nat) := [bx_LHA_3_r2_e0]

private def bx_LHA_3_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 622549115561975767, Int.negSucc 679047417228564465, Int.negSucc 233375883396768695, Int.ofNat 158612744973901118, Int.ofNat 1064567777562181223, Int.negSucc 2208969075241112417, Int.ofNat 2095108496323990241, Int.negSucc 811363733928734662,
    Int.negSucc 588608712842558037, Int.ofNat 1243497498532888775, Int.negSucc 1107005947423231063, Int.ofNat 645321105384711198, Int.negSucc 263724372545883750, Int.ofNat 75731337946332446, Int.negSucc 16030324508221818, Int.ofNat 3815521548401666,
    Int.negSucc 1388902340576316, Int.ofNat 202248281832185, Int.ofNat 229275094343125, Int.negSucc 114061572674666, Int.negSucc 57714947183421, Int.ofNat 63310555183139, Int.ofNat 7082441466781, Int.negSucc 30080141664055,
    Int.ofNat 5607816436722, Int.ofNat 12576982599622, Int.negSucc 6990550687333, Int.negSucc 4197884481845, Int.ofNat 5028306139162, Int.ofNat 718934460041, Int.negSucc 2973791889906, Int.ofNat 528164125181,
    Int.ofNat 1728984807244, Int.negSucc 1040784214829, Int.negSucc 758956784444, Int.ofNat 971245469892, Int.ofNat 156996317609, Int.negSucc 593296548743, Int.ofNat 7437806328, Int.ofNat 322573990582,
    Int.negSucc 92909430683, Int.negSucc 122383310264, Int.ofNat 104536706942, Int.ofNat 6033709597, Int.negSucc 8730311646, Int.negSucc 32181276510, Int.negSucc 22218272095, Int.ofNat 48887586846,
    Int.negSucc 1619688107, Int.negSucc 8206242783, Int.negSucc 4337142468, Int.negSucc 6575872622, Int.ofNat 7576862066, Int.ofNat 1560488572, Int.ofNat 907689205, Int.negSucc 1382381742,
    Int.negSucc 1200853612, Int.negSucc 2284626, Int.negSucc 205320454, Int.ofNat 334351441, Int.ofNat 16907053, Int.ofNat 95254256, Int.ofNat 4262459, Int.ofNat 11537398,
    Int.negSucc 72535, Int.ofNat 724174, Int.negSucc 59809, Int.ofNat 23306, Int.negSucc 5371, Int.ofNat 243, Int.negSucc 238, Int.negSucc 7,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 679047417228564465, Int.ofNat 485376988054953232, Int.ofNat 763702585381785921, Int.negSucc 138548662594166724, Int.negSucc 2421355868944034597, Int.ofNat 4529604355632484417, Int.negSucc 4080327838863644076, Int.ofNat 1431857753459918079,
    Int.ofNat 1307981992225897842, Int.negSucc 2518060628909514899, Int.ofNat 2185055567960744987, Int.negSucc 1252299974277289044, Int.ofNat 503425739550586488, Int.negSucc 141725010049626416, Int.ofNat 29404688432184686, Int.negSucc 7119477786694946,
    Int.ofNat 2660628942913029, Int.negSucc 355901371468833, Int.negSucc 467718758343305, Int.ofNat 220647273187723, Int.ofNat 120036413720840, Int.negSucc 125239984671156, Int.negSucc 16202219486157, Int.ofNat 60074684128945,
    Int.negSucc 10398705968379, Int.negSucc 25350588415712, Int.ofNat 13503753662826, Int.ofNat 8664859992281, Int.negSucc 9968226167002, Int.negSucc 1669733119864, Int.ofNat 6079192301302, Int.negSucc 993753013222,
    Int.negSucc 3507512855311, Int.ofNat 2187400200198, Int.ofNat 1497150576967, Int.negSucc 1986060555138, Int.negSucc 246589435589, Int.ofNat 1105185045267, Int.negSucc 113116624804, Int.negSucc 564424041057,
    Int.ofNat 210745812130, Int.ofNat 178574718356, Int.negSucc 142037161651, Int.ofNat 101762684042, Int.negSucc 42420478757, Int.negSucc 73675310439, Int.ofNat 36758090073, Int.negSucc 3667262019,
    Int.ofNat 50338243818, Int.negSucc 15511487451, Int.negSucc 32458077450, Int.ofNat 8376334036, Int.ofNat 2394705116, Int.ofNat 9711226352, Int.negSucc 1177821658, Int.negSucc 2219147265,
    Int.negSucc 1555107460, Int.negSucc 1279194236, Int.ofNat 696075789, Int.negSucc 41967044, Int.ofNat 406319255, Int.ofNat 24020364, Int.ofNat 71719900, Int.ofNat 1550209,
    Int.ofNat 6170319, Int.negSucc 251105, Int.ofNat 279511, Int.negSucc 39589, Int.ofNat 5816, Int.negSucc 2396, Int.negSucc 16, Int.negSucc 79,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 233375883396768695, Int.ofNat 763702585381785921, Int.negSucc 778714592118097369, Int.negSucc 744460661494137935, Int.ofNat 3296173809681025232, Int.negSucc 4749732544466146731, Int.ofNat 3673925892285886094, Int.negSucc 852968920558963337,
    Int.negSucc 1670957223481295197, Int.ofNat 2584447616591871677, Int.negSucc 2087435829383239541, Int.ofNat 1137766771823044350, Int.negSucc 434900831406128949, Int.ofNat 114999518114326292, Int.negSucc 22445968140519960, Int.ofNat 5848105797518555,
    Int.negSucc 2355081155201001, Int.ofNat 220476110649293, Int.ofNat 490580668944949, Int.negSucc 197188662609114, Int.negSucc 132724257259786, Int.ofNat 120133556404040, Int.ofNat 22588276969932, Int.negSucc 59907956653424,
    Int.ofNat 7656246517417, Int.ofNat 26110063584492, Int.negSucc 12672814897436, Int.negSucc 9265101549980, Int.ofNat 9687519667175, Int.ofNat 1991228177610, Int.negSucc 5925051109590, Int.ofNat 747079696922,
    Int.ofNat 3557380652408, Int.negSucc 1929911962014, Int.negSucc 1640662414634, Int.ofNat 1892669796570, Int.ofNat 399860568563, Int.negSucc 1182985724223, Int.negSucc 29061468561, Int.ofNat 653452146214,
    Int.negSucc 167243892382, Int.negSucc 253371083304, Int.ofNat 207244555925, Int.ofNat 14384086238, Int.negSucc 21447850440, Int.negSucc 62603029269, Int.negSucc 42914630095, Int.ofNat 98064113135,
    Int.negSucc 3486130912, Int.negSucc 18102206409, Int.negSucc 8196528506, Int.negSucc 12468357352, Int.ofNat 15179395139, Int.ofNat 3053570978, Int.ofNat 1594445566, Int.negSucc 2771623227,
    Int.negSucc 2384922348, Int.ofNat 34925189, Int.negSucc 389309404, Int.ofNat 663791754, Int.ofNat 34913897, Int.ofNat 185023278, Int.ofNat 8162497, Int.ofNat 22034327,
    Int.negSucc 173217, Int.ofNat 1357721, Int.negSucc 116415, Int.ofNat 42528, Int.negSucc 10196, Int.ofNat 402, Int.negSucc 443, Int.negSucc 15,
    Int.negSucc 11, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 158612744973901118, Int.negSucc 138548662594166724, Int.negSucc 744460661494137935, Int.ofNat 2578043605271915010, Int.negSucc 4423991810430038995, Int.ofNat 4680705188674428762, Int.negSucc 2781406630894582944, Int.negSucc 95251708187848004,
    Int.ofNat 2167336126513606595, Int.negSucc 2610611430221058086, Int.ofNat 1895719399006979521, Int.negSucc 951839065554178027, Int.ofNat 332964530599133478, Int.negSucc 78270415701071187, Int.ofNat 13811629529783580, Int.negSucc 4440692855319085,
    Int.ofNat 1957175232054371, Int.negSucc 21117627451663, Int.negSucc 514125955372017, Int.ofNat 155036228324066, Int.ofNat 151768635622156, Int.negSucc 110448314744516, Int.negSucc 32569629764109, Int.ofNat 58776246698291,
    Int.negSucc 3230537615219, Int.negSucc 26976913328900, Int.ofNat 10782587114020, Int.ofNat 10321181071141, Int.negSucc 9164202615031, Int.negSucc 2746462138952, Int.ofNat 5996249069257, Int.negSucc 381983222126,
    Int.negSucc 3674824833995, Int.ofNat 1872367287044, Int.ofNat 1722008327472, Int.negSucc 1869459241812, Int.negSucc 417459186744, Int.ofNat 1082000070287, Int.negSucc 16462000045, Int.negSucc 571510319201,
    Int.ofNat 165404650654, Int.ofNat 196842447542, Int.negSucc 129286915483, Int.ofNat 91125827932, Int.negSucc 45919893099, Int.negSucc 74629389535, Int.ofNat 43743618003, Int.negSucc 1989453543,
    Int.ofNat 45497980504, Int.negSucc 15703748577, Int.negSucc 32232723487, Int.ofNat 9293036924, Int.ofNat 2991702360, Int.ofNat 9198586745, Int.negSucc 1393569592, Int.negSucc 2363851553,
    Int.negSucc 1454873588, Int.negSucc 1209172729, Int.ofNat 717760843, Int.negSucc 27586593, Int.ofNat 390360306, Int.ofNat 23143269, Int.ofNat 66462192, Int.ofNat 1285583,
    Int.ofNat 5524175, Int.negSucc 249357, Int.ofNat 239656, Int.negSucc 36419, Int.ofNat 4577, Int.negSucc 2113, Int.negSucc 28, Int.negSucc 67,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1064567777562181223, Int.negSucc 2421355868944034597, Int.ofNat 3296173809681025232, Int.negSucc 4423991810430038995, Int.ofNat 4873169997232910546, Int.negSucc 3764181436744873101, Int.ofNat 1285947443854747710, Int.ofNat 1267920832615975037,
    Int.negSucc 2614217119243748978, Int.ofNat 2493908707422995986, Int.negSucc 1589804119983175523, Int.ofNat 711560898620904521, Int.negSucc 216508668942852239, Int.ofNat 41348848636784008, Int.negSucc 6625313245001653, Int.ofNat 3477214937972714,
    Int.negSucc 1526410799975859, Int.negSucc 215635863602422, Int.ofNat 519939644907571, Int.negSucc 92047411399508, Int.negSucc 172546938720074, Int.ofNat 93799518491717, Int.ofNat 45664353530315, Int.negSucc 56081118547048,
    Int.negSucc 3062898485981, Int.ofNat 27791638552001, Int.negSucc 8369188620508, Int.negSucc 11481411519874, Int.ofNat 8287415037523, Int.ofNat 3559550765640, Int.negSucc 5688603217908, Int.negSucc 188830680811,
    Int.ofNat 3768726012643, Int.negSucc 1439290765517, Int.negSucc 1970823578945, Int.ofNat 1709286866780, Int.ofNat 645815511238, Int.negSucc 1150472438815, Int.negSucc 159601762468, Int.ofNat 667441888575,
    Int.negSucc 109617434876, Int.negSucc 274933880827, Int.ofNat 199693368810, Int.ofNat 20200390125, Int.negSucc 32749342540, Int.negSucc 56625461863, Int.negSucc 38177242965, Int.ofNat 98176093720,
    Int.negSucc 4343274351, Int.negSucc 22861229102, Int.negSucc 6696721376, Int.negSucc 10396332302, Int.ofNat 15173946091, Int.ofNat 2805348038, Int.ofNat 952087883, Int.negSucc 2774967081,
    Int.negSucc 2323064554, Int.ofNat 149274370, Int.negSucc 328192880, Int.ofNat 647144269, Int.ofNat 37450390, Int.ofNat 169093863, Int.ofNat 7104867, Int.ofNat 19132517,
    Int.negSucc 245167, Int.ofNat 1113821, Int.negSucc 106736, Int.ofNat 32002, Int.negSucc 8682, Int.ofNat 202, Int.negSucc 355, Int.negSucc 14,
    Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2208969075241112417, Int.ofNat 4529604355632484417, Int.negSucc 4749732544466146731, Int.ofNat 4680705188674428762, Int.negSucc 3764181436744873101, Int.ofNat 1810927145971898493, Int.ofNat 573328215345982480, Int.negSucc 2323917172815560398,
    Int.ofNat 2780330063917117070, Int.negSucc 2155316763883025440, Int.ofNat 1182780275486142935, Int.negSucc 452458901539515015, Int.ofNat 109560513937759974, Int.negSucc 13690921640194083, Int.ofNat 2991162758694639, Int.negSucc 3080985536645540,
    Int.ofNat 1033962531660587, Int.ofNat 460376594873850, Int.negSucc 486661854882481, Int.ofNat 9249579139299, Int.ofNat 188938021600401, Int.negSucc 68884259077776, Int.negSucc 59820654680248, Int.ofNat 50301941999805,
    Int.ofNat 10748255234621, Int.negSucc 27825919750424, Int.ofNat 4740579410655, Int.ofNat 12788826057516, Int.negSucc 7015493717100, Int.negSucc 4674188794873, Int.ofNat 5496464876396, Int.ofNat 838317323751,
    Int.negSucc 3831132344583, Int.ofNat 1176664306245, Int.ofNat 2092429225389, Int.negSucc 1570414774363, Int.negSucc 735210220699, Int.ofNat 994927932589, Int.ofNat 174897402838, Int.negSucc 566383721500,
    Int.ofNat 71167073714, Int.ofNat 227019111317, Int.negSucc 101178889678, Int.ofNat 69503250132, Int.negSucc 52904061461, Int.negSucc 75111869573, Int.ofNat 57204622837, Int.ofNat 890033146,
    Int.ofNat 35411536935, Int.negSucc 15895866702, Int.negSucc 31235531743, Int.ofNat 11008383392, Int.ofNat 4007216232, Int.ofNat 8125238956, Int.negSucc 1806926267, Int.negSucc 2602044457,
    Int.negSucc 1245999199, Int.negSucc 1069181735, Int.ofNat 752096698, Int.negSucc 2797218, Int.ofNat 358490279, Int.ofNat 21153398, Int.ofNat 56787266, Int.ofNat 818914,
    Int.ofNat 4398006, Int.negSucc 240838, Int.ofNat 174091, Int.negSucc 30565, Int.ofNat 2706, Int.negSucc 1631, Int.negSucc 41, Int.negSucc 48,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2095108496323990241, Int.negSucc 4080327838863644076, Int.ofNat 3673925892285886094, Int.negSucc 2781406630894582944, Int.ofNat 1285947443854747710, Int.ofNat 573328215345982480, Int.negSucc 2159756155134801365, Int.ofNat 2844350724452499744,
    Int.negSucc 2508841863660914630, Int.ofNat 1606381047183565911, Int.negSucc 738375188811420311, Int.ofNat 223733734280730447, Int.negSucc 33688677318135184, Int.ofNat 360636644835802, Int.negSucc 2836050350877173, Int.ofNat 2824814862294696,
    Int.negSucc 419735133876050, Int.negSucc 662878330232737, Int.ofNat 394626584981307, Int.ofNat 85742029780197, Int.negSucc 192080398274343, Int.ofNat 34571262234419, Int.ofNat 72752126502492, Int.negSucc 40740051174250,
    Int.negSucc 19339536350612, Int.ofNat 26590103387208, Int.negSucc 558660580519, Int.negSucc 13658462099088, Int.ofNat 5169019528167, Int.ofNat 5716785005898, Int.negSucc 4769852198137, Int.negSucc 1693281845485,
    Int.ofNat 3821592728657, Int.negSucc 541781436733, Int.negSucc 2374805796682, Int.ofNat 1305338374481, Int.ofNat 1002113109426, Int.negSucc 1027484922121, Int.negSucc 365037506427, Int.ofNat 654143128431,
    Int.negSucc 10442080774, Int.negSucc 295951681240, Int.ofNat 180941480574, Int.ofNat 25813742243, Int.negSucc 49182878870, Int.negSucc 44391163607, Int.negSucc 29916166582, Int.ofNat 95857680326,
    Int.negSucc 6091805586, Int.negSucc 29661950396, Int.negSucc 4006296366, Int.negSucc 6941160932, Int.ofNat 14896720664, Int.ofNat 2256844028, Int.negSucc 41179099, Int.negSucc 2723973711,
    Int.negSucc 2186201811, Int.ofNat 324545940, Int.negSucc 236263180, Int.ofNat 613787793, Int.ofNat 39446275, Int.ofNat 144364107, Int.ofNat 5464989, Int.ofNat 14974639,
    Int.negSucc 327960, Int.ofNat 788904, Int.negSucc 90806, Int.ofNat 19212, Int.negSucc 6555, Int.ofNat 2, Int.negSucc 242, Int.negSucc 11,
    Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 811363733928734662, Int.ofNat 1431857753459918079, Int.negSucc 852968920558963337, Int.negSucc 95251708187848004, Int.ofNat 1267920832615975037, Int.negSucc 2323917172815560398, Int.ofNat 2844350724452499744, Int.negSucc 2623133494409371767,
    Int.ofNat 1851852805965416695, Int.negSucc 975005647316695894, Int.ofNat 353191887744441657, Int.negSucc 68084440724995855, Int.negSucc 2126034880187347, Int.ofNat 548752344694228, Int.ofNat 4047239137605594, Int.negSucc 2114459449845091,
    Int.negSucc 273922415537199, Int.ofNat 747798377999976, Int.negSucc 237121734878169, Int.negSucc 176026310309853, Int.ofNat 173586791336667, Int.ofNat 6782176572748, Int.negSucc 80360103791703, Int.ofNat 26278029951169,
    Int.ofNat 27580793874986, Int.negSucc 23318509565602, Int.negSucc 4547551086182, Int.ofNat 14061643859447, Int.negSucc 2863655051746, Int.negSucc 6730507083074, Int.ofNat 4014451506120, Int.ofNat 2501177632163,
    Int.negSucc 3615226017942, Int.ofNat 50046392547, Int.ofNat 2418391545016, Int.negSucc 991514390458, Int.negSucc 1124014103466, Int.ofNat 773227832721, Int.ofNat 440417621346, Int.negSucc 511830579091,
    Int.negSucc 71347147736, Int.ofNat 255026461758, Int.negSucc 55212400608, Int.ofNat 37392874395, Int.negSucc 62477457714, Int.negSucc 72542974601, Int.ofNat 75497950306, Int.ofNat 3931440933,
    Int.ofNat 19721583095, Int.negSucc 15640498226, Int.negSucc 28509037008, Int.ofNat 13232267749, Int.ofNat 5068524497, Int.ofNat 6434155964, Int.negSucc 2360350461, Int.negSucc 2836046935,
    Int.negSucc 919372093, Int.negSucc 863925037, Int.ofNat 782018269, Int.ofNat 25241030, Int.ofNat 311547910, Int.ofNat 17810977, Int.ofNat 44265705, Int.ofNat 267204,
    Int.ofNat 3068094, Int.negSucc 218947, Int.ofNat 104119, Int.negSucc 23020, Int.ofNat 1011, Int.negSucc 1082, Int.negSucc 42, Int.negSucc 28,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_3_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 588608712842558037, Int.ofNat 1307981992225897842, Int.negSucc 1670957223481295197, Int.ofNat 2167336126513606595, Int.negSucc 2614217119243748978, Int.ofNat 2780330063917117070, Int.negSucc 2508841863660914630, Int.ofNat 1851852805965416695,
    Int.negSucc 1066729997454823241, Int.ofNat 440755888567251992, Int.negSucc 103530344197230283, Int.negSucc 2377671025851646, Int.ofNat 6347351972517364, Int.ofNat 3684707269801233, Int.negSucc 4167656248146833, Int.ofNat 808272804161392,
    Int.ofNat 832502665806166, Int.negSucc 647725108784901, Int.ofNat 35361428416373, Int.ofNat 237055697333032, Int.negSucc 128097427865432, Int.negSucc 50077702808371, Int.ofNat 78955352577444, Int.negSucc 7888473623518,
    Int.negSucc 33805193709671, Int.ofNat 17594166798080, Int.ofNat 9505226880070, Int.negSucc 13221896460531, Int.negSucc 29018207462, Int.ofNat 7377017623314, Int.negSucc 2615792431248, Int.negSucc 3416112254144,
    Int.ofNat 3285407769991, Int.ofNat 738076834196, Int.negSucc 2589244781418, Int.ofNat 596857244784, Int.ofNat 1345257430600, Int.negSucc 731511352561, Int.negSucc 601758792814, Int.ofNat 562287913467,
    Int.ofNat 123757901374, Int.negSucc 293196968316, Int.ofNat 144669216013, Int.ofNat 24631058529, Int.negSucc 66672673029, Int.negSucc 22928322359, Int.negSucc 18278755523, Int.ofNat 87550561805,
    Int.negSucc 8946046713, Int.negSucc 36552038982, Int.ofNat 35890869, Int.negSucc 2332476019, Int.ofNat 13981590231, Int.ofNat 1275671864, Int.negSucc 1242872067, Int.negSucc 2540576464,
    Int.negSucc 1939686574, Int.ofNat 533488616, Int.negSucc 128950034, Int.ofNat 557969276, Int.ofNat 38579436, Int.ofNat 113692379, Int.ofNat 3484241, Int.ofNat 10397127,
    Int.negSucc 381133, Int.ofNat 469707, Int.negSucc 70026, Int.ofNat 8439, Int.negSucc 4296, Int.negSucc 103, Int.negSucc 136, Int.negSucc 7,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1243497498532888775, Int.negSucc 2518060628909514899, Int.ofNat 2584447616591871677, Int.negSucc 2610611430221058086, Int.ofNat 2493908707422995986, Int.negSucc 2155316763883025440, Int.ofNat 1606381047183565911, Int.negSucc 975005647316695894,
    Int.ofNat 440755888567251992, Int.negSucc 118828177754391043, Int.negSucc 1314959930041253, Int.ofNat 11826611034820616, Int.ofNat 1915550650247905, Int.negSucc 5922021944945277, Int.ofNat 2403562300097114, Int.ofNat 552291970929842,
    Int.negSucc 1001921372010346, Int.ofNat 372673089816544, Int.ofNat 156114178952022, Int.negSucc 244851091902192, Int.ofNat 58733431280106, Int.ofNat 85659426265273, Int.negSucc 65018565906302, Int.negSucc 12943029626958,
    Int.ofNat 36075007348852, Int.negSucc 9459174976885, Int.negSucc 14029416704217, Int.ofNat 11236682352030, Int.ofNat 3021748972209, Int.negSucc 7444099972394, Int.ofNat 1136283538797, Int.ofNat 4024068006677,
    Int.negSucc 2576678745857, Int.negSucc 1374111801734, Int.ofNat 2385163406331, Int.negSucc 92199599140, Int.negSucc 1419207125099, Int.ofNat 352251351982, Int.ofNat 712796414194, Int.negSucc 363006641822,
    Int.negSucc 242444124093, Int.ofNat 259106718273, Int.ofNat 5326271171, Int.negSucc 1926546821, Int.negSucc 71124617875, Int.negSucc 63939611489, Int.ofNat 94711669292, Int.ofNat 5519987114,
    Int.negSucc 962183702, Int.negSucc 14174059437, Int.negSucc 23033906933, Int.ofNat 15419828433, Int.ofNat 5623624171, Int.ofNat 4136123919, Int.negSucc 2925720583, Int.negSucc 2937401772,
    Int.negSucc 480219939, Int.negSucc 609786575, Int.ofNat 785394912, Int.ofNat 47956891, Int.ofNat 252310991, Int.ofNat 13208328, Int.ofNat 30937285, Int.negSucc 223636,
    Int.ofNat 1827166, Int.negSucc 180657, Int.ofNat 48208, Int.negSucc 15172, Int.ofNat 6, Int.negSucc 599, Int.negSucc 31, Int.negSucc 12,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1107005947423231063, Int.ofNat 2185055567960744987, Int.negSucc 2087435829383239541, Int.ofNat 1895719399006979521, Int.negSucc 1589804119983175523, Int.ofNat 1182780275486142935, Int.negSucc 738375188811420311, Int.ofNat 353191887744441657,
    Int.negSucc 103530344197230283, Int.negSucc 1314959930041253, Int.ofNat 14058965713060210, Int.ofNat 265473994384938, Int.negSucc 6964122762307055, Int.ofNat 4022561488927608, Int.negSucc 5597302227113, Int.negSucc 1235017399103083,
    Int.ofNat 731467045179936, Int.negSucc 34647464157764, Int.negSucc 273400662442995, Int.ofNat 190927974751598, Int.ofNat 20632305309927, Int.negSucc 103114273031117, Int.ofNat 38617984257895, Int.ofNat 31669881128498,
    Int.negSucc 32498748215893, Int.negSucc 443425861024, Int.ofNat 16669177493925, Int.negSucc 7538174568389, Int.negSucc 6033555383170, Int.ofNat 6791873178462, Int.ofNat 824657962473, Int.negSucc 4494069046463,
    Int.ofNat 1767169698876, Int.ofNat 2091306512066, Int.negSucc 2249915080732, Int.negSucc 381409463297, Int.ofNat 1456370168380, Int.negSucc 212915897057, Int.negSucc 771162001873, Int.ofNat 341847789247,
    Int.ofNat 263733407395, Int.negSucc 238808344965, Int.ofNat 88733516350, Int.ofNat 8629709658, Int.negSucc 79357163529, Int.ofNat 10238935073, Int.negSucc 4688834057, Int.ofNat 69230036764,
    Int.negSucc 12638680441, Int.negSucc 40606028964, Int.ofNat 5362790686, Int.ofNat 2724735351, Int.ofNat 12028641373, Int.negSucc 176103660, Int.negSucc 2421793016, Int.negSucc 2140403632,
    Int.negSucc 1565605560, Int.ofNat 733322540, Int.negSucc 26886393, Int.ofNat 476651389, Int.ofNat 33367151, Int.ofNat 81030685, Int.ofNat 1534439, Int.ofNat 6238538,
    Int.negSucc 375089, Int.ofNat 223390, Int.negSucc 47459, Int.ofNat 1965, Int.negSucc 2368, Int.negSucc 108, Int.negSucc 61, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 645321105384711198, Int.negSucc 1252299974277289044, Int.ofNat 1137766771823044350, Int.negSucc 951839065554178027, Int.ofNat 711560898620904521, Int.negSucc 452458901539515015, Int.ofNat 223733734280730447, Int.negSucc 68084440724995855,
    Int.negSucc 2377671025851646, Int.ofNat 11826611034820616, Int.ofNat 265473994384938, Int.negSucc 7285287579149625, Int.ofNat 5046456895700130, Int.negSucc 569310052576091, Int.negSucc 1351851191353380, Int.ofNat 1043668202534542,
    Int.negSucc 251690162669522, Int.negSucc 218425561726356, Int.ofNat 281433867235002, Int.negSucc 90096898348023, Int.negSucc 88287692611251, Int.ofNat 94224035288115, Int.negSucc 3753041288295, Int.negSucc 43863348093823,
    Int.ofNat 22694462769884, Int.ofNat 10207995307042, Int.negSucc 16758166207049, Int.ofNat 2828262767920, Int.ofNat 8139623167513, Int.negSucc 5079198818724, Int.negSucc 2625697202844, Int.ofNat 4328104050677,
    Int.negSucc 518748883816, Int.negSucc 2591410219797, Int.ofNat 1657894001812, Int.ofNat 966739043463, Int.negSucc 1372403356699, Int.negSucc 249784369707, Int.ofNat 858786857959, Int.negSucc 97648844573,
    Int.negSucc 387608157646, Int.ofNat 216423818018, Int.ofNat 64240093700, Int.negSucc 41017402607, Int.negSucc 70758884827, Int.negSucc 47346649384, Int.ofNat 107535821833, Int.ofNat 3828530436,
    Int.negSucc 23844697396, Int.negSucc 10500289819, Int.negSucc 14367754070, Int.ofNat 16726857980, Int.ofNat 5065770515, Int.ofNat 1409626864, Int.negSucc 3289479837, Int.negSucc 2781731326,
    Int.ofNat 32945448, Int.negSucc 339835844, Int.ofNat 741141265, Int.ofNat 58169356, Int.ofNat 186374207, Int.ofNat 7989851, Int.ofNat 18874036, Int.negSucc 526736,
    Int.ofNat 887299, Int.negSucc 130252, Int.ofNat 14659, Int.negSucc 8441, Int.negSucc 298, Int.negSucc 265, Int.negSucc 16, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 263724372545883750, Int.ofNat 503425739550586488, Int.negSucc 434900831406128949, Int.ofNat 332964530599133478, Int.negSucc 216508668942852239, Int.ofNat 109560513937759974, Int.negSucc 33688677318135184, Int.negSucc 2126034880187347,
    Int.ofNat 6347351972517364, Int.ofNat 1915550650247905, Int.negSucc 6964122762307055, Int.ofNat 5046456895700130, Int.negSucc 807810029614649, Int.negSucc 1391391507809977, Int.ofNat 1261742755359812, Int.negSucc 428232644734921,
    Int.negSucc 136222417749431, Int.ofNat 310315143427516, Int.negSucc 194977590378457, Int.negSucc 23121349369916, Int.ofNat 122008818809803, Int.negSucc 58834217576235, Int.negSucc 30425707433073, Int.ofNat 44318687417193,
    Int.negSucc 7716049157163, Int.negSucc 17802582610875, Int.ofNat 13546982958143, Int.ofNat 2605369250877, Int.negSucc 9140058149352, Int.ofNat 2708475796602, Int.ofNat 4274002347920, Int.negSucc 3746442223583,
    Int.negSucc 611413331599, Int.ofNat 2816854140609, Int.negSucc 1098749142618, Int.negSucc 1333788633115, Int.ofNat 1084654681023, Int.ofNat 450410923516, Int.negSucc 727122770913, Int.negSucc 9699522846,
    Int.ofNat 350103389608, Int.negSucc 117580765335, Int.ofNat 21308434758, Int.negSucc 25904912755, Int.negSucc 80939475223, Int.ofNat 53822085590, Int.ofNat 7548708943, Int.ofNat 38481404603,
    Int.negSucc 15922368417, Int.negSucc 38478551891, Int.ofNat 11352763202, Int.ofNat 6916279870, Int.ofNat 8788457868, Int.negSucc 1910212224, Int.negSucc 3275588203, Int.negSucc 1475918574,
    Int.negSucc 1085947519, Int.ofNat 869991908, Int.ofNat 48597351, Int.ofNat 373220243, Int.ofNat 24167575, Int.ofNat 50825736, Int.ofNat 23432, Int.ofNat 3097997,
    Int.negSucc 306944, Int.ofNat 75712, Int.negSucc 27158, Int.negSucc 490, Int.negSucc 1045, Int.negSucc 63, Int.negSucc 20, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75731337946332446, Int.negSucc 141725010049626416, Int.ofNat 114999518114326292, Int.negSucc 78270415701071187, Int.ofNat 41348848636784008, Int.negSucc 13690921640194083, Int.ofNat 360636644835802, Int.ofNat 548752344694228,
    Int.ofNat 3684707269801233, Int.negSucc 5922021944945277, Int.ofNat 4022561488927608, Int.negSucc 569310052576091, Int.negSucc 1391391507809977, Int.ofNat 1341046364323412, Int.negSucc 526286451574760, Int.negSucc 74703935952853,
    Int.ofNat 302220678452305, Int.negSucc 259899801229198, Int.ofNat 59142872036713, Int.ofNat 110105044297194, Int.negSucc 109715413535043, Int.ofNat 7118591720757, Int.ofNat 52512179617211, Int.negSucc 32014830732478,
    Int.negSucc 8366172244149, Int.ofNat 20414250722389, Int.negSucc 7339111501625, Int.negSucc 7254866613189, Int.ofNat 8183811687110, Int.ofNat 471446904285, Int.negSucc 5207664410918, Int.ofNat 2436975400541,
    Int.ofNat 1942487252755, Int.negSucc 2768623241985, Int.ofNat 192961258144, Int.ofNat 1715334640140, Int.negSucc 777670171155, Int.negSucc 837387867633, Int.ofNat 713488822265, Int.ofNat 233805358663,
    Int.negSucc 419972530393, Int.ofNat 120191148306, Int.ofNat 90433194438, Int.negSucc 69551703067, Int.negSucc 49015158005, Int.negSucc 23749800273, Int.ofNat 103533905054, Int.negSucc 2164085059,
    Int.negSucc 43084686519, Int.negSucc 3820665749, Int.negSucc 3472994447, Int.ofNat 16123492019, Int.ofNat 3028887724, Int.negSucc 1321855264, Int.negSucc 3192970138, Int.negSucc 2303991540,
    Int.ofNat 535640552, Int.negSucc 100984292, Int.ofNat 638360921, Int.ofNat 53200588, Int.ofNat 121895305, Int.ofNat 3240183, Int.ofNat 9636409, Int.negSucc 589665,
    Int.ofNat 320621, Int.negSucc 78600, Int.ofNat 804, Int.negSucc 3764, Int.negSucc 223, Int.negSucc 87, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16030324508221818, Int.ofNat 29404688432184686, Int.negSucc 22445968140519960, Int.ofNat 13811629529783580, Int.negSucc 6625313245001653, Int.ofNat 2991162758694639, Int.negSucc 2836050350877173, Int.ofNat 4047239137605594,
    Int.negSucc 4167656248146833, Int.ofNat 2403562300097114, Int.negSucc 5597302227113, Int.negSucc 1351851191353380, Int.ofNat 1261742755359812, Int.negSucc 526286451574760, Int.negSucc 52882523468148, Int.ofNat 289806867955203,
    Int.negSucc 286694058286462, Int.ofNat 124432114992063, Int.ofNat 72248131390603, Int.negSucc 138655965813750, Int.ofNat 55067624635119, Int.ofNat 41592387708493, Int.negSucc 53550002519076, Int.ofNat 9909184191206,
    Int.ofNat 20683036630890, Int.negSucc 17268511024762, Int.negSucc 287575709646, Int.ofNat 10079369304713, Int.negSucc 5552841159096, Int.negSucc 3294599695617, Int.ofNat 5125731362964, Int.negSucc 747991525913,
    Int.negSucc 2726187780126, Int.ofNat 2127646930611, Int.ofNat 615705341723, Int.negSucc 1694308878284, Int.ofNat 162838219882, Int.ofNat 974331650934, Int.negSucc 360661930338, Int.negSucc 387519973733,
    Int.ofNat 313178771242, Int.ofNat 44255196196, Int.negSucc 37421495429, Int.negSucc 68063716982, Int.negSucc 67407094852, Int.ofNat 97891814919, Int.ofNat 13649019764, Int.negSucc 2072673916,
    Int.negSucc 16371025687, Int.negSucc 27969327463, Int.ofNat 16538244222, Int.ofNat 8573622384, Int.ofNat 4427121047, Int.negSucc 3436328303, Int.negSucc 3512028418, Int.negSucc 594610593,
    Int.negSucc 574535122, Int.ofNat 893419361, Int.ofNat 83156032, Int.ofNat 259422734, Int.ofNat 13342821, Int.ofNat 26901709, Int.negSucc 779600, Int.ofNat 1175692,
    Int.negSucc 203134, Int.ofNat 11749, Int.negSucc 12417, Int.negSucc 690, Int.negSucc 342, Int.negSucc 22, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3815521548401666, Int.negSucc 7119477786694946, Int.ofNat 5848105797518555, Int.negSucc 4440692855319085, Int.ofNat 3477214937972714, Int.negSucc 3080985536645540, Int.ofNat 2824814862294696, Int.negSucc 2114459449845091,
    Int.ofNat 808272804161392, Int.ofNat 552291970929842, Int.negSucc 1235017399103083, Int.ofNat 1043668202534542, Int.negSucc 428232644734921, Int.negSucc 74703935952853, Int.ofNat 289806867955203, Int.negSucc 292928035116613,
    Int.ofNat 157517769609558, Int.ofNat 35699649093091, Int.negSucc 145481190812252, Int.ofNat 97445723529994, Int.ofNat 16458433930527, Int.negSucc 65293159715373, Int.ofNat 32350141015302, Int.ofNat 13170497445761,
    Int.negSucc 24219827786798, Int.ofNat 8670707811689, Int.ofNat 7386670214246, Int.negSucc 9985004253644, Int.ofNat 1496827186945, Int.ofNat 5626619845970, Int.negSucc 4019247265056, Int.negSucc 1109052599564,
    Int.ofNat 3200579077484, Int.negSucc 1350850402413, Int.negSucc 1380785251400, Int.ofNat 1534187791404, Int.ofNat 260134479096, Int.negSucc 1035469005554, Int.ofNat 211754013177, Int.ofNat 475696892564,
    Int.negSucc 268851220918, Int.ofNat 473984076, Int.ofNat 52993556711, Int.negSucc 79314456368, Int.ofNat 3788874872, Int.ofNat 1467657607, Int.ofNat 73109930191, Int.negSucc 11106226258,
    Int.negSucc 50637877137, Int.ofNat 5581982796, Int.ofNat 6759031509, Int.ofNat 12798869971, Int.negSucc 204560537, Int.negSucc 3418989085, Int.negSucc 2456228509, Int.negSucc 1556265974,
    Int.ofNat 907648040, Int.ofNat 60553885, Int.ofNat 485327252, Int.ofNat 36634742, Int.ofNat 67640399, Int.negSucc 1027, Int.ofNat 3827308, Int.negSucc 461561,
    Int.ofNat 66008, Int.negSucc 37522, Int.negSucc 1834, Int.negSucc 1241, Int.negSucc 85, Int.negSucc 18, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1388902340576316, Int.ofNat 2660628942913029, Int.negSucc 2355081155201001, Int.ofNat 1957175232054371, Int.negSucc 1526410799975859, Int.ofNat 1033962531660587, Int.negSucc 419735133876050, Int.negSucc 273922415537199,
    Int.ofNat 832502665806166, Int.negSucc 1001921372010346, Int.ofNat 731467045179936, Int.negSucc 251690162669522, Int.negSucc 136222417749431, Int.ofNat 302220678452305, Int.negSucc 286694058286462, Int.ofNat 157517769609558,
    Int.ofNat 21394395660135, Int.negSucc 142919908909534, Int.ofNat 123703193421357, Int.negSucc 10808893648397, Int.negSucc 66986537798907, Int.ofNat 52943607054760, Int.negSucc 52054454666, Int.negSucc 26984273723206,
    Int.ofNat 17870668109594, Int.ofNat 1695387775864, Int.negSucc 11050486516570, Int.ofNat 6807234289545, Int.ofNat 2810528894268, Int.negSucc 6147741653549, Int.ofNat 1757895140197, Int.ofNat 2745472833381,
    Int.negSucc 2839530500211, Int.ofNat 45208599299, Int.ofNat 1888516309584, Int.negSucc 991057565214, Int.negSucc 907852112183, Int.ofNat 954717948535, Int.ofNat 235850924182, Int.negSucc 572368140693,
    Int.ofNat 134970180559, Int.ofNat 162003285573, Int.negSucc 65917367016, Int.negSucc 85228140879, Int.negSucc 39867737815, Int.ofNat 120998833358, Int.ofNat 9548840242, Int.negSucc 41566654979,
    Int.negSucc 11155960357, Int.negSucc 10398845224, Int.ofNat 18703310374, Int.ofNat 6525507076, Int.negSucc 251107526, Int.negSucc 4073592823, Int.negSucc 2994605331, Int.ofNat 322810283,
    Int.negSucc 141458374, Int.ofNat 782282311, Int.ofNat 76970046, Int.ofNat 153231162, Int.ofNat 4183879, Int.ofNat 11209965, Int.negSucc 891020, Int.ofNat 280144,
    Int.negSucc 103749, Int.negSucc 3906, Int.negSucc 4172, Int.negSucc 298, Int.negSucc 72, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 202248281832185, Int.negSucc 355901371468833, Int.ofNat 220476110649293, Int.negSucc 21117627451663, Int.negSucc 215635863602422, Int.ofNat 460376594873850, Int.negSucc 662878330232737, Int.ofNat 747798377999976,
    Int.negSucc 647725108784901, Int.ofNat 372673089816544, Int.negSucc 34647464157764, Int.negSucc 218425561726356, Int.ofNat 310315143427516, Int.negSucc 259899801229198, Int.ofNat 124432114992063, Int.ofNat 35699649093091,
    Int.negSucc 142919908909534, Int.ofNat 131990282280123, Int.negSucc 28049177246797, Int.negSucc 63135102760753, Int.ofNat 67460434493054, Int.negSucc 14295458119761, Int.negSucc 25779226823219, Int.ofNat 25638478360030,
    Int.negSucc 5100053454084, Int.negSucc 9838831149056, Int.ofNat 10532421914973, Int.negSucc 1771069195370, Int.negSucc 5906016209109, Int.ofNat 5045856395448, Int.ofNat 723800461306, Int.negSucc 3481917446227,
    Int.ofNat 1850446960444, Int.ofNat 941535929609, Int.negSucc 1868439917053, Int.ofNat 255847941453, Int.ofNat 1124923596318, Int.negSucc 540894719558, Int.negSucc 431229603339, Int.ofNat 434309920822,
    Int.ofNat 24897349588, Int.negSucc 77921156440, Int.negSucc 41189843841, Int.negSucc 69621571084, Int.ofNat 78780501868, Int.ofNat 19037996472, Int.ofNat 16565412508, Int.negSucc 18154669015,
    Int.negSucc 40248607219, Int.ofNat 15331948749, Int.ofNat 12174824246, Int.ofNat 6852385923, Int.negSucc 3465822045, Int.negSucc 4247214838, Int.negSucc 1153590551, Int.negSucc 726259586,
    Int.ofNat 1038925763, Int.ofNat 121867126, Int.ofNat 311795901, Int.ofNat 16896120, Int.ofNat 29768080, Int.negSucc 1332148, Int.ofNat 1006709, Int.negSucc 261619,
    Int.negSucc 5004, Int.negSucc 13011, Int.negSucc 959, Int.negSucc 262, Int.negSucc 16, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 229275094343125, Int.negSucc 467718758343305, Int.ofNat 490580668944949, Int.negSucc 514125955372017, Int.ofNat 519939644907571, Int.negSucc 486661854882481, Int.ofNat 394626584981307, Int.negSucc 237121734878169,
    Int.ofNat 35361428416373, Int.ofNat 156114178952022, Int.negSucc 273400662442995, Int.ofNat 281433867235002, Int.negSucc 194977590378457, Int.ofNat 59142872036713, Int.ofNat 72248131390603, Int.negSucc 145481190812252,
    Int.ofNat 123703193421357, Int.negSucc 28049177246797, Int.negSucc 60581892450582, Int.ofNat 74647074750417, Int.negSucc 25472839854063, Int.negSucc 22536118772699, Int.ofNat 30805987370627, Int.negSucc 11699667319932,
    Int.negSucc 7259092792674, Int.ofNat 12325471026823, Int.negSucc 5775411393006, Int.negSucc 3542893418210, Int.ofNat 6949376574408, Int.negSucc 2261297398478, Int.negSucc 3074510036752, Int.ofNat 3363311236134,
    Int.negSucc 489570894298, Int.negSucc 1870581610320, Int.ofNat 1545672315506, Int.ofNat 462861855566, Int.negSucc 1284091702105, Int.ofNat 239728640584, Int.ofNat 672126684352, Int.negSucc 373543571468,
    Int.negSucc 82728027277, Int.ofNat 134601278541, Int.negSucc 62558011039, Int.negSucc 37798004203, Int.negSucc 5612904895, Int.ofNat 97495355156, Int.negSucc 4196275263, Int.negSucc 62116406795,
    Int.ofNat 703883434, Int.ofNat 7788875896, Int.ofNat 15820259013, Int.ofNat 1311958312, Int.negSucc 3879823160, Int.negSucc 3331933665, Int.negSucc 1886156456, Int.ofNat 1000497144,
    Int.ofNat 116008663, Int.ofNat 565419019, Int.ofNat 46202682, Int.ofNat 71968908, Int.negSucc 980797, Int.ofNat 3194501, Int.negSucc 597487, Int.ofNat 7142,
    Int.negSucc 37713, Int.negSucc 2849, Int.negSucc 888, Int.negSucc 59, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 114061572674666, Int.ofNat 220647273187723, Int.negSucc 197188662609114, Int.ofNat 155036228324066, Int.negSucc 92047411399508, Int.ofNat 9249579139299, Int.ofNat 85742029780197, Int.negSucc 176026310309853,
    Int.ofNat 237055697333032, Int.negSucc 244851091902192, Int.ofNat 190927974751598, Int.negSucc 90096898348023, Int.negSucc 23121349369916, Int.ofNat 110105044297194, Int.negSucc 138655965813750, Int.ofNat 97445723529994,
    Int.negSucc 10808893648397, Int.negSucc 63135102760753, Int.ofNat 74647074750417, Int.negSucc 29873895037735, Int.negSucc 20004439677750, Int.ofNat 33943536644259, Int.negSucc 16913039270956, Int.negSucc 4151584376466,
    Int.ofNat 12918800305982, Int.negSucc 8770580541294, Int.negSucc 453368854665, Int.ofNat 6712122782906, Int.negSucc 5082133053567, Int.negSucc 1175866328720, Int.ofNat 4098565642073, Int.negSucc 1980985040931,
    Int.negSucc 1093617765686, Int.ofNat 2051668589502, Int.negSucc 633087493937, Int.negSucc 1199459267604, Int.ofNat 1013356988827, Int.ofNat 410779090069, Int.negSucc 721726966943, Int.ofNat 85915438531,
    Int.ofNat 253562532092, Int.negSucc 69066027360, Int.negSucc 115075250732, Int.negSucc 45784084791, Int.ofNat 134127785242, Int.ofNat 19604648325, Int.negSucc 45891363907, Int.negSucc 16278012493,
    Int.negSucc 14034126210, Int.ofNat 20884903044, Int.ofNat 9843133916, Int.negSucc 100584255, Int.negSucc 5073323115, Int.negSucc 3570120485, Int.ofNat 290553051, Int.negSucc 71005547,
    Int.ofNat 899079222, Int.ofNat 99823132, Int.ofNat 158656211, Int.ofNat 2501160, Int.ofNat 9135758, Int.negSucc 1219041, Int.ofNat 81347, Int.negSucc 101684,
    Int.negSucc 7814, Int.negSucc 2813, Int.negSucc 198, Int.negSucc 25, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57714947183421, Int.ofNat 120036413720840, Int.negSucc 132724257259786, Int.ofNat 151768635622156, Int.negSucc 172546938720074, Int.ofNat 188938021600401, Int.negSucc 192080398274343, Int.ofNat 173586791336667,
    Int.negSucc 128097427865432, Int.ofNat 58733431280106, Int.ofNat 20632305309927, Int.negSucc 88287692611251, Int.ofNat 122008818809803, Int.negSucc 109715413535043, Int.ofNat 55067624635119, Int.ofNat 16458433930527,
    Int.negSucc 66986537798907, Int.ofNat 67460434493054, Int.negSucc 25472839854063, Int.negSucc 20004439677750, Int.ofNat 35153720243831, Int.negSucc 19739137452266, Int.negSucc 2094344419999, Int.ofNat 12944026243625,
    Int.negSucc 10915798089830, Int.ofNat 2162622464731, Int.ofNat 5538871805448, Int.negSucc 6800171928548, Int.ofNat 1596812534376, Int.ofNat 3753643126252, Int.negSucc 3584418554486, Int.ofNat 181005276539,
    Int.ofNat 1904817198771, Int.negSucc 1605427817494, Int.negSucc 271134428171, Int.ofNat 1356646003352, Int.negSucc 434243679999, Int.negSucc 651260417784, Int.ofNat 509694858583, Int.ofNat 101597466523,
    Int.negSucc 156344223576, Int.negSucc 36230864719, Int.negSucc 52025703686, Int.ofNat 72314965180, Int.ofNat 22623138950, Int.ofNat 21487269959, Int.negSucc 19017374297, Int.negSucc 49237949003,
    Int.ofNat 15414204167, Int.ofNat 17047405332, Int.ofNat 7845773839, Int.negSucc 4245153130, Int.negSucc 5147538321, Int.negSucc 1409034662, Int.negSucc 654986385, Int.ofNat 1210715276,
    Int.ofNat 173968394, Int.ofNat 318611349, Int.ofNat 14321346, Int.ofNat 23818254, Int.negSucc 2158861, Int.ofNat 374275, Int.negSucc 255072, Int.negSucc 19747,
    Int.negSucc 8361, Int.negSucc 623, Int.negSucc 86, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 63310555183139, Int.negSucc 125239984671156, Int.ofNat 120133556404040, Int.negSucc 110448314744516, Int.ofNat 93799518491717, Int.negSucc 68884259077776, Int.ofNat 34571262234419, Int.ofNat 6782176572748,
    Int.negSucc 50077702808371, Int.ofNat 85659426265273, Int.negSucc 103114273031117, Int.ofNat 94224035288115, Int.negSucc 58834217576235, Int.ofNat 7118591720757, Int.ofNat 41592387708493, Int.negSucc 65293159715373,
    Int.ofNat 52943607054760, Int.negSucc 14295458119761, Int.negSucc 22536118772699, Int.ofNat 33943536644259, Int.negSucc 19739137452266, Int.negSucc 1530810654628, Int.ofNat 12798927725309, Int.negSucc 11822413654580,
    Int.ofNat 3934297156903, Int.ofNat 4393155374928, Int.negSucc 7347826080265, Int.ofNat 3792078878408, Int.ofNat 2456306271290, Int.negSucc 4749129148625, Int.ofNat 1716807075598, Int.ofNat 1560457380525,
    Int.negSucc 2210138449458, Int.ofNat 732910027718, Int.ofNat 1109308871267, Int.negSucc 1292664554363, Int.negSucc 102146578471, Int.ofNat 921016137952, Int.negSucc 325485975202, Int.negSucc 255643065140,
    Int.ofNat 184648366470, Int.negSucc 18178944487, Int.negSucc 63386760303, Int.negSucc 11063692867, Int.ofNat 111024287415, Int.ofNat 1097753548, Int.negSucc 76641459108, Int.negSucc 1626276975,
    Int.ofNat 13584771429, Int.ofNat 17795747808, Int.ofNat 1326110531, Int.negSucc 5196000789, Int.negSucc 3982508319, Int.negSucc 1874817868, Int.ofNat 1260830806, Int.ofNat 230432554,
    Int.ofNat 580470677, Int.ofNat 43806624, Int.ofNat 57003420, Int.negSucc 3085350, Int.ofNat 1321098, Int.negSucc 594848, Int.negSucc 45756, Int.negSucc 23363,
    Int.negSucc 1837, Int.negSucc 267, Int.negSucc 10, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7082441466781, Int.negSucc 16202219486157, Int.ofNat 22588276969932, Int.negSucc 32569629764109, Int.ofNat 45664353530315, Int.negSucc 59820654680248, Int.ofNat 72752126502492, Int.negSucc 80360103791703,
    Int.ofNat 78955352577444, Int.negSucc 65018565906302, Int.ofNat 38617984257895, Int.negSucc 3753041288295, Int.negSucc 30425707433073, Int.ofNat 52512179617211, Int.negSucc 53550002519076, Int.ofNat 32350141015302,
    Int.negSucc 52054454666, Int.negSucc 25779226823219, Int.ofNat 30805987370627, Int.negSucc 16913039270956, Int.negSucc 2094344419999, Int.ofNat 12798927725309, Int.negSucc 11918147283590, Int.ofNat 4850233115951,
    Int.ofNat 3272824810989, Int.negSucc 7314361054490, Int.ofNat 5053386942874, Int.ofNat 825264344883, Int.negSucc 4809093485898, Int.ofNat 3218143708682, Int.ofNat 832292015919, Int.negSucc 2479183627531,
    Int.ofNat 1361739248492, Int.ofNat 506947750239, Int.negSucc 1522224611222, Int.ofNat 629772733509, Int.ofNat 857070057184, Int.negSucc 778020615929, Int.negSucc 140564174704, Int.ofNat 376285188963,
    Int.negSucc 31675560233, Int.negSucc 163273246725, Int.negSucc 48468077876, Int.ofNat 157492453601, Int.ofNat 28427465649, Int.negSucc 66090078418, Int.negSucc 20260953450, Int.negSucc 8924101315,
    Int.ofNat 23911340011, Int.ofNat 11793693519, Int.negSucc 1810760571, Int.negSucc 6431055010, Int.negSucc 3806291372, Int.ofNat 668514802, Int.ofNat 163722112, Int.ofNat 950941409,
    Int.ofNat 103983671, Int.ofNat 125754991, Int.negSucc 2656782, Int.ofNat 3999122, Int.negSucc 1287185, Int.negSucc 96281, Int.negSucc 61504, Int.negSucc 5108,
    Int.negSucc 782, Int.negSucc 32, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30080141664055, Int.ofNat 60074684128945, Int.negSucc 59907956653424, Int.ofNat 58776246698291, Int.negSucc 56081118547048, Int.ofNat 50301941999805, Int.negSucc 40740051174250, Int.ofNat 26278029951169,
    Int.negSucc 7888473623518, Int.negSucc 12943029626958, Int.ofNat 31669881128498, Int.negSucc 43863348093823, Int.ofNat 44318687417193, Int.negSucc 32014830732478, Int.ofNat 9909184191206, Int.ofNat 13170497445761,
    Int.negSucc 26984273723206, Int.ofNat 25638478360030, Int.negSucc 11699667319932, Int.negSucc 4151584376466, Int.ofNat 12944026243625, Int.negSucc 11822413654580, Int.ofNat 4850233115951, Int.ofNat 2708081392409,
    Int.negSucc 7216580832668, Int.ofNat 5960050050987, Int.negSucc 460450742333, Int.negSucc 4244016285777, Int.ofNat 4336425771418, Int.negSucc 469457388625, Int.negSucc 2461232970958, Int.ofNat 1936194126222,
    Int.negSucc 157173127240, Int.negSucc 1189732545424, Int.ofNat 1188783860442, Int.ofNat 202892094349, Int.negSucc 962464736461, Int.ofNat 327828216288, Int.ofNat 342796332892, Int.negSucc 194218718515,
    Int.negSucc 112108773157, Int.negSucc 27189563710, Int.ofNat 104633368438, Int.ofNat 28278213122, Int.negSucc 766978594, Int.negSucc 22705473566, Int.negSucc 49301209190, Int.ofNat 19050115708,
    Int.ofNat 23080427395, Int.ofNat 6247049587, Int.negSucc 6692778821, Int.negSucc 6056817997, Int.negSucc 978844168, Int.negSucc 226887742, Int.ofNat 1375893498, Int.ofNat 206537177,
    Int.ofNat 256290299, Int.ofNat 2647151, Int.ofNat 10820159, Int.negSucc 2574653, Int.negSucc 180549, Int.negSucc 152799, Int.negSucc 13404, Int.negSucc 2158,
    Int.negSucc 93, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 5607816436722, Int.negSucc 10398705968379, Int.ofNat 7656246517417, Int.negSucc 3230537615219, Int.negSucc 3062898485981, Int.ofNat 10748255234621, Int.negSucc 19339536350612, Int.ofNat 27580793874986,
    Int.negSucc 33805193709671, Int.ofNat 36075007348852, Int.negSucc 32498748215893, Int.ofNat 22694462769884, Int.negSucc 7716049157163, Int.negSucc 8366172244149, Int.ofNat 20683036630890, Int.negSucc 24219827786798,
    Int.ofNat 17870668109594, Int.negSucc 5100053454084, Int.negSucc 7259092792674, Int.ofNat 12918800305982, Int.negSucc 10915798089830, Int.ofNat 3934297156903, Int.ofNat 3272824810989, Int.negSucc 7216580832668,
    Int.ofNat 6389294775459, Int.negSucc 1098721371382, Int.negSucc 3973287124263, Int.ofNat 4911492486226, Int.negSucc 1708562963238, Int.negSucc 2173102880098, Int.ofNat 2676624843969, Int.negSucc 769719872515,
    Int.negSucc 885020546753, Int.ofNat 1445038984079, Int.negSucc 580155001963, Int.negSucc 783904915884, Int.ofNat 936890357312, Int.ofNat 33357886642, Int.negSucc 456539951033, Int.ofNat 108007818728,
    Int.ofNat 64366203779, Int.negSucc 41686191683, Int.negSucc 18092866753, Int.ofNat 101115523792, Int.ofNat 1776902152, Int.negSucc 90896462944, Int.ofNat 616841187, Int.ofNat 26496699566,
    Int.ofNat 17776537495, Int.negSucc 2181484909, Int.negSucc 7470539660, Int.negSucc 3854182519, Int.negSucc 1227668375, Int.ofNat 1690382092, Int.ofNat 348329022, Int.ofNat 482743707,
    Int.ofNat 20243124, Int.ofNat 26705636, Int.negSucc 4727498, Int.negSucc 289289, Int.negSucc 358807, Int.negSucc 33259, Int.negSucc 5621, Int.negSucc 248,
    Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12576982599622, Int.negSucc 25350588415712, Int.ofNat 26110063584492, Int.negSucc 26976913328900, Int.ofNat 27791638552001, Int.negSucc 27825919750424, Int.ofNat 26590103387208, Int.negSucc 23318509565602,
    Int.ofNat 17594166798080, Int.negSucc 9459174976885, Int.negSucc 443425861024, Int.ofNat 10207995307042, Int.negSucc 17802582610875, Int.ofNat 20414250722389, Int.negSucc 17268511024762, Int.ofNat 8670707811689,
    Int.ofNat 1695387775864, Int.negSucc 9838831149056, Int.ofNat 12325471026823, Int.negSucc 8770580541294, Int.ofNat 2162622464731, Int.ofNat 4393155374928, Int.negSucc 7314361054490, Int.ofNat 5960050050987,
    Int.negSucc 1098721371382, Int.negSucc 3988028572746, Int.ofNat 5087438972383, Int.negSucc 2230928142644, Int.negSucc 1736084542575, Int.ofNat 3159663555270, Int.negSucc 1338526564891, Int.negSucc 821208756917,
    Int.ofNat 1503896015204, Int.negSucc 968012149213, Int.negSucc 384588304237, Int.ofNat 1243151769281, Int.negSucc 417622868110, Int.negSucc 576018470206, Int.ofNat 389943658420, Int.ofNat 126338915215,
    Int.negSucc 201925179404, Int.negSucc 75458287924, Int.ofNat 186234348711, Int.ofNat 39368316697, Int.negSucc 105500789542, Int.negSucc 23324172748, Int.ofNat 11947397337, Int.ofNat 27812513822,
    Int.ofNat 8741335157, Int.negSucc 6118865753, Int.negSucc 7495673674, Int.negSucc 3118996216, Int.ofNat 1580185652, Int.ofNat 486771456, Int.ofNat 839165327, Int.ofNat 63372422,
    Int.ofNat 60845411, Int.negSucc 7866794, Int.negSucc 350154, Int.negSucc 797559, Int.negSucc 78137, Int.negSucc 13841, Int.negSucc 626, Int.negSucc 20,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6990550687333, Int.ofNat 13503753662826, Int.negSucc 12672814897436, Int.ofNat 10782587114020, Int.negSucc 8369188620508, Int.ofNat 4740579410655, Int.negSucc 558660580519, Int.negSucc 4547551086182,
    Int.ofNat 9505226880070, Int.negSucc 14029416704217, Int.ofNat 16669177493925, Int.negSucc 16758166207049, Int.ofNat 13546982958143, Int.negSucc 7339111501625, Int.negSucc 287575709646, Int.ofNat 7386670214246,
    Int.negSucc 11050486516570, Int.ofNat 10532421914973, Int.negSucc 5775411393006, Int.negSucc 453368854665, Int.ofNat 5538871805448, Int.negSucc 7347826080265, Int.ofNat 5053386942874, Int.negSucc 460450742333,
    Int.negSucc 3973287124263, Int.ofNat 5087438972383, Int.negSucc 2283767479933, Int.negSucc 1406584842438, Int.ofNat 3104465338471, Int.negSucc 1830380485543, Int.negSucc 640768749520, Int.ofNat 1522556401755,
    Int.negSucc 999710696984, Int.ofNat 14369045107, Int.ofNat 1045700820459, Int.negSucc 807501032936, Int.negSucc 326422308998, Int.ofNat 579010945109, Int.ofNat 5537276217, Int.negSucc 271395282442,
    Int.negSucc 61757048183, Int.ofNat 194996447411, Int.ofNat 50256302664, Int.negSucc 68497928680, Int.negSucc 33843830487, Int.negSucc 25647470233, Int.ofNat 28408518671, Int.ofNat 24791347343,
    Int.ofNat 103943965, Int.negSucc 10465673089, Int.negSucc 5970604892, Int.ofNat 594768131, Int.ofNat 505873775, Int.ofNat 1340844202, Int.ofNat 152310951, Int.ofNat 128961927,
    Int.negSucc 11560097, Int.negSucc 134523, Int.negSucc 1680413, Int.negSucc 174027, Int.negSucc 32258, Int.negSucc 1492, Int.negSucc 48, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4197884481845, Int.ofNat 8664859992281, Int.negSucc 9265101549980, Int.ofNat 10321181071141, Int.negSucc 11481411519874, Int.ofNat 12788826057516, Int.negSucc 13658462099088, Int.ofNat 14061643859447,
    Int.negSucc 13221896460531, Int.ofNat 11236682352030, Int.negSucc 7538174568389, Int.ofNat 2828262767920, Int.ofNat 2605369250877, Int.negSucc 7254866613189, Int.ofNat 10079369304713, Int.negSucc 9985004253644,
    Int.ofNat 6807234289545, Int.negSucc 1771069195370, Int.negSucc 3542893418210, Int.ofNat 6712122782906, Int.negSucc 6800171928548, Int.ofNat 3792078878408, Int.ofNat 825264344883, Int.negSucc 4244016285777,
    Int.ofNat 4911492486226, Int.negSucc 2230928142644, Int.negSucc 1406584842438, Int.ofNat 2957740497301, Int.negSucc 2129609068315, Int.negSucc 198132523619, Int.ofNat 1567352070768, Int.negSucc 1122256841887,
    Int.ofNat 278493787927, Int.ofNat 643524197863, Int.negSucc 1013077187447, Int.ofNat 223860301684, Int.ofNat 583746893811, Int.negSucc 342749572486, Int.negSucc 191913234114, Int.ofNat 81476032281,
    Int.ofNat 101229444999, Int.negSucc 4425431289, Int.ofNat 23118782559, Int.negSucc 11482926603, Int.negSucc 80180064096, Int.ofNat 12643851210, Int.ofNat 40456294228, Int.ofNat 12154663985,
    Int.negSucc 10356217576, Int.negSucc 9342095759, Int.negSucc 1744244239, Int.ofNat 182738006, Int.ofNat 1953223688, Int.ofNat 313325542, Int.ofNat 255666454, Int.negSucc 14093891,
    Int.ofNat 907773, Int.negSucc 3360272, Int.negSucc 367863, Int.negSucc 71253, Int.negSucc 3372, Int.negSucc 112, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5028306139162, Int.negSucc 9968226167002, Int.ofNat 9687519667175, Int.negSucc 9164202615031, Int.ofNat 8287415037523, Int.negSucc 7015493717100, Int.ofNat 5169019528167, Int.negSucc 2863655051746,
    Int.negSucc 29018207462, Int.ofNat 3021748972209, Int.negSucc 6033555383170, Int.ofNat 8139623167513, Int.negSucc 9140058149352, Int.ofNat 8183811687110, Int.negSucc 5552841159096, Int.ofNat 1496827186945,
    Int.ofNat 2810528894268, Int.negSucc 5906016209109, Int.ofNat 6949376574408, Int.negSucc 5082133053567, Int.ofNat 1596812534376, Int.ofNat 2456306271290, Int.negSucc 4809093485898, Int.ofNat 4336425771418,
    Int.negSucc 1708562963238, Int.negSucc 1736084542575, Int.ofNat 3104465338471, Int.negSucc 2129609068315, Int.ofNat 61302068297, Int.ofNat 1611617816362, Int.negSucc 1472480635962, Int.ofNat 400002413475,
    Int.ofNat 490167055304, Int.negSucc 1042370843836, Int.ofNat 712438314670, Int.ofNat 424334686892, Int.negSucc 751379714626, Int.ofNat 12988689595, Int.ofNat 306960732237, Int.negSucc 68450350747,
    Int.negSucc 119740536093, Int.ofNat 143557718487, Int.ofNat 45719341391, Int.negSucc 133359995185, Int.negSucc 19038762283, Int.ofNat 46734344761, Int.ofNat 28121387039, Int.negSucc 4398819013,
    Int.negSucc 11987983391, Int.negSucc 5720300026, Int.negSucc 827194658, Int.ofNat 2552251152, Int.ofNat 573678842, Int.ofNat 476050894, Int.negSucc 11398766, Int.ofNat 3898575,
    Int.negSucc 6384959, Int.negSucc 738772, Int.negSucc 149318, Int.negSucc 7227, Int.negSucc 244, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 718934460041, Int.negSucc 1669733119864, Int.ofNat 1991228177610, Int.negSucc 2746462138952, Int.ofNat 3559550765640, Int.negSucc 4674188794873, Int.ofNat 5716785005898, Int.negSucc 6730507083074,
    Int.ofNat 7377017623314, Int.negSucc 7444099972394, Int.ofNat 6791873178462, Int.negSucc 5079198818724, Int.ofNat 2708475796602, Int.ofNat 471446904285, Int.negSucc 3294599695617, Int.ofNat 5626619845970,
    Int.negSucc 6147741653549, Int.ofNat 5045856395448, Int.negSucc 2261297398478, Int.negSucc 1175866328720, Int.ofNat 3753643126252, Int.negSucc 4749129148625, Int.ofNat 3218143708682, Int.negSucc 469457388625,
    Int.negSucc 2173102880098, Int.ofNat 3159663555270, Int.negSucc 1830380485543, Int.negSucc 198132523619, Int.ofNat 1611617816362, Int.negSucc 1679026169111, Int.ofNat 436511028074, Int.ofNat 650457201837,
    Int.negSucc 983582812219, Int.ofNat 832117993688, Int.ofNat 194797955505, Int.negSucc 947194121752, Int.ofNat 263811118136, Int.ofNat 458156711626, Int.negSucc 251920948051, Int.negSucc 224873596263,
    Int.ofNat 249635093463, Int.ofNat 108571558212, Int.negSucc 161493026555, Int.negSucc 53650994112, Int.ofNat 34425424960, Int.ofNat 41987944122, Int.ofNat 9331759757, Int.negSucc 11740280100,
    Int.negSucc 11127081500, Int.negSucc 2964502198, Int.ofNat 2888384419, Int.ofNat 951845026, Int.ofNat 835269703, Int.ofNat 4227938, Int.ofNat 10846732, Int.negSucc 11541408,
    Int.negSucc 1410900, Int.negSucc 297150, Int.negSucc 14703, Int.negSucc 506, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2973791889906, Int.ofNat 6079192301302, Int.negSucc 5925051109590, Int.ofNat 5996249069257, Int.negSucc 5688603217908, Int.ofNat 5496464876396, Int.negSucc 4769852198137, Int.ofNat 4014451506120,
    Int.negSucc 2615792431248, Int.ofNat 1136283538797, Int.ofNat 824657962473, Int.negSucc 2625697202844, Int.ofNat 4274002347920, Int.negSucc 5207664410918, Int.ofNat 5125731362964, Int.negSucc 4019247265056,
    Int.ofNat 1757895140197, Int.ofNat 723800461306, Int.negSucc 3074510036752, Int.ofNat 4098565642073, Int.negSucc 3584418554486, Int.ofNat 1716807075598, Int.ofNat 832292015919, Int.negSucc 2461232970958,
    Int.ofNat 2676624843969, Int.negSucc 1338526564891, Int.negSucc 640768749520, Int.ofNat 1567352070768, Int.negSucc 1472480635962, Int.ofNat 436511028074, Int.ofNat 779353289289, Int.negSucc 928472469380,
    Int.ofNat 654797147919, Int.negSucc 6824108562, Int.negSucc 805210254382, Int.ofNat 481517021643, Int.ofNat 380708456706, Int.negSucc 391233740659, Int.negSucc 214299239573, Int.ofNat 304501577559,
    Int.ofNat 122007200901, Int.negSucc 147240220063, Int.negSucc 66291468547, Int.negSucc 1228946488, Int.ofNat 43995992462, Int.ofNat 30562871630, Int.negSucc 5750754318, Int.negSucc 17022359363,
    Int.negSucc 6685950908, Int.ofNat 2574567559, Int.ofNat 1444286731, Int.ofNat 1384793764, Int.ofNat 45200081, Int.ofNat 24951533, Int.negSucc 19867489, Int.negSucc 2564540,
    Int.negSucc 562040, Int.negSucc 28426, Int.negSucc 996, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 528164125181, Int.negSucc 993753013222, Int.ofNat 747079696922, Int.negSucc 381983222126, Int.negSucc 188830680811, Int.ofNat 838317323751, Int.negSucc 1693281845485, Int.ofNat 2501177632163,
    Int.negSucc 3416112254144, Int.ofNat 4024068006677, Int.negSucc 4494069046463, Int.ofNat 4328104050677, Int.negSucc 3746442223583, Int.ofNat 2436975400541, Int.negSucc 747991525913, Int.negSucc 1109052599564,
    Int.ofNat 2745472833381, Int.negSucc 3481917446227, Int.ofNat 3363311236134, Int.negSucc 1980985040931, Int.ofNat 181005276539, Int.ofNat 1560457380525, Int.negSucc 2479183627531, Int.ofNat 1936194126222,
    Int.negSucc 769719872515, Int.negSucc 821208756917, Int.ofNat 1522556401755, Int.negSucc 1122256841887, Int.ofNat 400002413475, Int.ofNat 650457201837, Int.negSucc 928472469380, Int.ofNat 529919000512,
    Int.negSucc 119537473953, Int.negSucc 495161462949, Int.ofNat 625687188040, Int.ofNat 69307630609, Int.negSucc 463481183783, Int.negSucc 24281961033, Int.ofNat 297343776858, Int.ofNat 33823665640,
    Int.negSucc 89171254753, Int.negSucc 29207956018, Int.negSucc 57199259716, Int.ofNat 23293746126, Int.ofNat 56101664586, Int.ofNat 8823446268, Int.negSucc 21702086543, Int.negSucc 12337214094,
    Int.ofNat 1120997826, Int.ofNat 2013194316, Int.ofNat 2174520142, Int.ofNat 128852879, Int.ofNat 50745339, Int.negSucc 32602762, Int.negSucc 4439974, Int.negSucc 1011163,
    Int.negSucc 52268, Int.negSucc 1864, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 1728984807244, Int.negSucc 3507512855311, Int.ofNat 3557380652408, Int.negSucc 3674824833995, Int.ofNat 3768726012643, Int.negSucc 3831132344583, Int.ofNat 3821592728657, Int.negSucc 3615226017942,
    Int.ofNat 3285407769991, Int.negSucc 2576678745857, Int.ofNat 1767169698876, Int.negSucc 518748883816, Int.negSucc 611413331599, Int.ofNat 1942487252755, Int.negSucc 2726187780126, Int.ofNat 3200579077484,
    Int.negSucc 2839530500211, Int.ofNat 1850446960444, Int.negSucc 489570894298, Int.negSucc 1093617765686, Int.ofNat 1904817198771, Int.negSucc 2210138449458, Int.ofNat 1361739248492, Int.negSucc 157173127240,
    Int.negSucc 885020546753, Int.ofNat 1503896015204, Int.negSucc 999710696984, Int.ofNat 278493787927, Int.ofNat 490167055304, Int.negSucc 983582812219, Int.ofNat 654797147919, Int.negSucc 119537473953,
    Int.negSucc 338249551059, Int.ofNat 693235422401, Int.negSucc 290547257313, Int.negSucc 483174964828, Int.ofNat 300117419458, Int.ofNat 246214199336, Int.negSucc 166897280971, Int.negSucc 2728319362,
    Int.ofNat 73157694116, Int.negSucc 123066272596, Int.negSucc 27540212202, Int.ofNat 80453115218, Int.ofNat 33801008471, Int.negSucc 23035268036, Int.negSucc 20011199345, Int.negSucc 1968835630,
    Int.ofNat 2582021190, Int.ofNat 3241081678, Int.ofNat 275995040, Int.ofNat 93871825, Int.negSucc 51052319, Int.negSucc 7326669, Int.negSucc 1731571, Int.negSucc 91469,
    Int.negSucc 3321, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1040784214829, Int.ofNat 2187400200198, Int.negSucc 1929911962014, Int.ofNat 1872367287044, Int.negSucc 1439290765517, Int.ofNat 1176664306245, Int.negSucc 541781436733, Int.ofNat 50046392547,
    Int.ofNat 738076834196, Int.negSucc 1374111801734, Int.ofNat 2091306512066, Int.negSucc 2591410219797, Int.ofNat 2816854140609, Int.negSucc 2768623241985, Int.ofNat 2127646930611, Int.negSucc 1350850402413,
    Int.ofNat 45208599299, Int.ofNat 941535929609, Int.negSucc 1870581610320, Int.ofNat 2051668589502, Int.negSucc 1605427817494, Int.ofNat 732910027718, Int.ofNat 506947750239, Int.negSucc 1189732545424,
    Int.ofNat 1445038984079, Int.negSucc 968012149213, Int.ofNat 14369045107, Int.ofNat 643524197863, Int.negSucc 1042370843836, Int.ofNat 832117993688, Int.negSucc 6824108562, Int.negSucc 495161462949,
    Int.ofNat 693235422401, Int.negSucc 448904693256, Int.negSucc 481522588175, Int.ofNat 609343906515, Int.ofNat 184864739919, Int.negSucc 428186566810, Int.ofNat 87707971637, Int.ofNat 230791850327,
    Int.negSucc 185441617340, Int.negSucc 107801443876, Int.ofNat 97863131000, Int.ofNat 68943026627, Int.negSucc 19162614144, Int.negSucc 29443012623, Int.negSucc 7047177043, Int.ofNat 3045404142,
    Int.ofNat 4594276031, Int.ofNat 507218055, Int.ofNat 160305836, Int.negSucc 76353308, Int.negSucc 11530656, Int.negSucc 2824197, Int.negSucc 152448, Int.negSucc 5636,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 758956784444, Int.ofNat 1497150576967, Int.negSucc 1640662414634, Int.ofNat 1722008327472, Int.negSucc 1970823578945, Int.ofNat 2092429225389, Int.negSucc 2374805796682, Int.ofNat 2418391545016,
    Int.negSucc 2589244781418, Int.ofNat 2385163406331, Int.negSucc 2249915080732, Int.ofNat 1657894001812, Int.negSucc 1098749142618, Int.ofNat 192961258144, Int.ofNat 615705341723, Int.negSucc 1380785251400,
    Int.ofNat 1888516309584, Int.negSucc 1868439917053, Int.ofNat 1545672315506, Int.negSucc 633087493937, Int.negSucc 271134428171, Int.ofNat 1109308871267, Int.negSucc 1522224611222, Int.ofNat 1188783860442,
    Int.negSucc 580155001963, Int.negSucc 384588304237, Int.ofNat 1045700820459, Int.negSucc 1013077187447, Int.ofNat 712438314670, Int.ofNat 194797955505, Int.negSucc 805210254382, Int.ofNat 625687188040,
    Int.negSucc 290547257313, Int.negSucc 481522588175, Int.ofNat 736576383641, Int.ofNat 145133087375, Int.negSucc 650952181090, Int.ofNat 159560865464, Int.ofNat 405373449701, Int.negSucc 233854894651,
    Int.negSucc 206181773602, Int.ofNat 104959500458, Int.ofNat 111330443194, Int.negSucc 9357340357, Int.negSucc 39988520967, Int.negSucc 14150614162, Int.ofNat 3295708334, Int.ofNat 6204950571,
    Int.ofNat 837018255, Int.ofNat 254938485, Int.negSucc 109162058, Int.negSucc 17316494, Int.negSucc 4389614, Int.negSucc 242124, Int.negSucc 9117, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 971245469892, Int.negSucc 1986060555138, Int.ofNat 1892669796570, Int.negSucc 1869459241812, Int.ofNat 1709286866780, Int.negSucc 1570414774363, Int.ofNat 1305338374481, Int.negSucc 991514390458,
    Int.ofNat 596857244784, Int.negSucc 92199599140, Int.negSucc 381409463297, Int.ofNat 966739043463, Int.negSucc 1333788633115, Int.ofNat 1715334640140, Int.negSucc 1694308878284, Int.ofNat 1534187791404,
    Int.negSucc 991057565214, Int.ofNat 255847941453, Int.ofNat 462861855566, Int.negSucc 1199459267604, Int.ofNat 1356646003352, Int.negSucc 1292664554363, Int.ofNat 629772733509, Int.ofNat 202892094349,
    Int.negSucc 783904915884, Int.ofNat 1243151769281, Int.negSucc 807501032936, Int.ofNat 223860301684, Int.ofNat 424334686892, Int.negSucc 947194121752, Int.ofNat 481517021643, Int.ofNat 69307630609,
    Int.negSucc 483174964828, Int.ofNat 609343906515, Int.ofNat 145133087375, Int.negSucc 738540984938, Int.ofNat 198490974780, Int.ofNat 542491039863, Int.negSucc 264295603202, Int.negSucc 302358857167,
    Int.ofNat 102550618502, Int.ofNat 155501370052, Int.ofNat 5320926530, Int.negSucc 50704526430, Int.negSucc 22866507539, Int.ofNat 3260627293, Int.ofNat 7998240368, Int.ofNat 1266777276,
    Int.ofNat 379684137, Int.negSucc 149315223, Int.negSucc 24827549, Int.negSucc 6505011, Int.negSucc 366646, Int.negSucc 14066, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 156996317609, Int.negSucc 246589435589, Int.ofNat 399860568563, Int.negSucc 417459186744, Int.ofNat 645815511238, Int.negSucc 735210220699, Int.ofNat 1002113109426, Int.negSucc 1124014103466,
    Int.ofNat 1345257430600, Int.negSucc 1419207125099, Int.ofNat 1456370168380, Int.negSucc 1372403356699, Int.ofNat 1084654681023, Int.negSucc 777670171155, Int.ofNat 162838219882, Int.ofNat 260134479096,
    Int.negSucc 907852112183, Int.ofNat 1124923596318, Int.negSucc 1284091702105, Int.ofNat 1013356988827, Int.negSucc 434243679999, Int.negSucc 102146578471, Int.ofNat 857070057184, Int.negSucc 962464736461,
    Int.ofNat 936890357312, Int.negSucc 417622868110, Int.negSucc 326422308998, Int.ofNat 583746893811, Int.negSucc 751379714626, Int.ofNat 263811118136, Int.ofNat 380708456706, Int.negSucc 463481183783,
    Int.ofNat 300117419458, Int.ofNat 184864739919, Int.negSucc 650952181090, Int.ofNat 198490974780, Int.ofNat 594495620800, Int.negSucc 278210221817, Int.negSucc 372777771248, Int.ofNat 95366073545,
    Int.ofNat 194445925215, Int.ofNat 21958543896, Int.negSucc 60507803874, Int.negSucc 32300600647, Int.ofNat 2938305858, Int.ofNat 9855300877, Int.ofNat 1778648539, Int.ofNat 531557633,
    Int.negSucc 195549193, Int.negSucc 33998433, Int.negSucc 9194910, Int.negSucc 529599, Int.negSucc 20709, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 593296548743, Int.ofNat 1105185045267, Int.negSucc 1182985724223, Int.ofNat 1082000070287, Int.negSucc 1150472438815, Int.ofNat 994927932589, Int.negSucc 1027484922121, Int.ofNat 773227832721,
    Int.negSucc 731511352561, Int.ofNat 352251351982, Int.negSucc 212915897057, Int.negSucc 249784369707, Int.ofNat 450410923516, Int.negSucc 837387867633, Int.ofNat 974331650934, Int.negSucc 1035469005554,
    Int.ofNat 954717948535, Int.negSucc 540894719558, Int.ofNat 239728640584, Int.ofNat 410779090069, Int.negSucc 651260417784, Int.ofNat 921016137952, Int.negSucc 778020615929, Int.ofNat 327828216288,
    Int.ofNat 33357886642, Int.negSucc 576018470206, Int.ofNat 579010945109, Int.negSucc 342749572486, Int.ofNat 12988689595, Int.ofNat 458156711626, Int.negSucc 391233740659, Int.negSucc 24281961033,
    Int.ofNat 246214199336, Int.negSucc 428186566810, Int.ofNat 159560865464, Int.ofNat 542491039863, Int.negSucc 278210221817, Int.negSucc 398639828075, Int.ofNat 89618781878, Int.ofNat 221232247259,
    Int.ofNat 36483841818, Int.negSucc 68360440855, Int.negSucc 41186911649, Int.ofNat 2413146834, Int.ofNat 11624684616, Int.ofNat 2332901438, Int.ofNat 701397830, Int.negSucc 245374177,
    Int.negSucc 44482912, Int.negSucc 12401873, Int.negSucc 729988, Int.negSucc 29105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7437806328, Int.negSucc 113116624804, Int.negSucc 29061468561, Int.negSucc 16462000045, Int.negSucc 159601762468, Int.ofNat 174897402838, Int.negSucc 365037506427, Int.ofNat 440417621346,
    Int.negSucc 601758792814, Int.ofNat 712796414194, Int.negSucc 771162001873, Int.ofNat 858786857959, Int.negSucc 727122770913, Int.ofNat 713488822265, Int.negSucc 360661930338, Int.ofNat 211754013177,
    Int.ofNat 235850924182, Int.negSucc 431229603339, Int.ofNat 672126684352, Int.negSucc 721726966943, Int.ofNat 509694858583, Int.negSucc 325485975202, Int.negSucc 140564174704, Int.ofNat 342796332892,
    Int.negSucc 456539951033, Int.ofNat 389943658420, Int.ofNat 5537276217, Int.negSucc 191913234114, Int.ofNat 306960732237, Int.negSucc 251920948051, Int.negSucc 214299239573, Int.ofNat 297343776858,
    Int.negSucc 166897280971, Int.ofNat 87707971637, Int.ofNat 405373449701, Int.negSucc 264295603202, Int.negSucc 372777771248, Int.ofNat 89618781878, Int.ofNat 230781881052, Int.ofNat 44956002207,
    Int.negSucc 73427311291, Int.negSucc 48134575086, Int.ofNat 1840356709, Int.ofNat 13141935674, Int.ofNat 2870826775, Int.ofNat 873931741, Int.negSucc 295181847, Int.negSucc 55625079,
    Int.negSucc 15966375, Int.negSucc 960511, Int.negSucc 39062, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 322573990582, Int.negSucc 564424041057, Int.ofNat 653452146214, Int.negSucc 571510319201, Int.ofNat 667441888575, Int.negSucc 566383721500, Int.ofNat 654143128431, Int.negSucc 511830579091,
    Int.ofNat 562287913467, Int.negSucc 363006641822, Int.ofNat 341847789247, Int.negSucc 97648844573, Int.negSucc 9699522846, Int.ofNat 233805358663, Int.negSucc 387519973733, Int.ofNat 475696892564,
    Int.negSucc 572368140693, Int.ofNat 434309920822, Int.negSucc 373543571468, Int.ofNat 85915438531, Int.ofNat 101597466523, Int.negSucc 255643065140, Int.ofNat 376285188963, Int.negSucc 194218718515,
    Int.ofNat 108007818728, Int.ofNat 126338915215, Int.negSucc 271395282442, Int.ofNat 81476032281, Int.negSucc 68450350747, Int.negSucc 224873596263, Int.ofNat 304501577559, Int.ofNat 33823665640,
    Int.negSucc 2728319362, Int.ofNat 230791850327, Int.negSucc 233854894651, Int.negSucc 302358857167, Int.ofNat 95366073545, Int.ofNat 221232247259, Int.ofNat 44956002207, Int.negSucc 75176709382,
    Int.negSucc 51952206610, Int.ofNat 1399836804, Int.ofNat 14253740944, Int.ofNat 3323794799, Int.ofNat 1029590310, Int.negSucc 340616954, Int.negSucc 66496934, Int.negSucc 19625497,
    Int.negSucc 1206796, Int.negSucc 50079, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 92909430683, Int.ofNat 210745812130, Int.negSucc 167243892382, Int.ofNat 165404650654, Int.negSucc 109617434876, Int.ofNat 71167073714, Int.negSucc 10442080774, Int.negSucc 71347147736,
    Int.ofNat 123757901374, Int.negSucc 242444124093, Int.ofNat 263733407395, Int.negSucc 387608157646, Int.ofNat 350103389608, Int.negSucc 419972530393, Int.ofNat 313178771242, Int.negSucc 268851220918,
    Int.ofNat 134970180559, Int.ofNat 24897349588, Int.negSucc 82728027277, Int.ofNat 253562532092, Int.negSucc 156344223576, Int.ofNat 184648366470, Int.negSucc 31675560233, Int.negSucc 112108773157,
    Int.ofNat 64366203779, Int.negSucc 201925179404, Int.negSucc 61757048183, Int.ofNat 101229444999, Int.negSucc 119740536093, Int.ofNat 249635093463, Int.ofNat 122007200901, Int.negSucc 89171254753,
    Int.ofNat 73157694116, Int.negSucc 185441617340, Int.negSucc 206181773602, Int.ofNat 102550618502, Int.ofNat 194445925215, Int.ofNat 36483841818, Int.negSucc 73427311291, Int.negSucc 51952206610,
    Int.ofNat 1234821240, Int.ofNat 14841814051, Int.ofNat 3626889133, Int.ofNat 1147938588, Int.negSucc 377174551, Int.negSucc 76010537, Int.negSucc 23036917, Int.negSucc 1448156,
    Int.negSucc 61347, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 122383310264, Int.ofNat 178574718356, Int.negSucc 253371083304, Int.ofNat 196842447542, Int.negSucc 274933880827, Int.ofNat 227019111317, Int.negSucc 295951681240, Int.ofNat 255026461758,
    Int.negSucc 293196968316, Int.ofNat 259106718273, Int.negSucc 238808344965, Int.ofNat 216423818018, Int.negSucc 117580765335, Int.ofNat 120191148306, Int.ofNat 44255196196, Int.ofNat 473984076,
    Int.ofNat 162003285573, Int.negSucc 77921156440, Int.ofNat 134601278541, Int.negSucc 69066027360, Int.negSucc 36230864719, Int.negSucc 18178944487, Int.negSucc 163273246725, Int.negSucc 27189563710,
    Int.negSucc 41686191683, Int.negSucc 75458287924, Int.ofNat 194996447411, Int.negSucc 4425431289, Int.ofNat 143557718487, Int.ofNat 108571558212, Int.negSucc 147240220063, Int.negSucc 29207956018,
    Int.negSucc 123066272596, Int.negSucc 107801443876, Int.ofNat 104959500458, Int.ofNat 155501370052, Int.ofNat 21958543896, Int.negSucc 68360440855, Int.negSucc 48134575086, Int.ofNat 1399836804,
    Int.ofNat 14841814051, Int.ofNat 3733561577, Int.ofNat 1211954789, Int.negSucc 400915605, Int.negSucc 83090712, Int.negSucc 25827945, Int.negSucc 1660081, Int.negSucc 71821,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 104536706942, Int.negSucc 142037161651, Int.ofNat 207244555925, Int.negSucc 129286915483, Int.ofNat 199693368810, Int.negSucc 101178889678, Int.ofNat 180941480574, Int.negSucc 55212400608,
    Int.ofNat 144669216013, Int.ofNat 5326271171, Int.ofNat 88733516350, Int.ofNat 64240093700, Int.ofNat 21308434758, Int.ofNat 90433194438, Int.negSucc 37421495429, Int.ofNat 52993556711,
    Int.negSucc 65917367016, Int.negSucc 41189843841, Int.negSucc 62558011039, Int.negSucc 115075250732, Int.negSucc 52025703686, Int.negSucc 63386760303, Int.negSucc 48468077876, Int.ofNat 104633368438,
    Int.negSucc 18092866753, Int.ofNat 186234348711, Int.ofNat 50256302664, Int.ofNat 23118782559, Int.ofNat 45719341391, Int.negSucc 161493026555, Int.negSucc 66291468547, Int.negSucc 57199259716,
    Int.negSucc 27540212202, Int.ofNat 97863131000, Int.ofNat 111330443194, Int.ofNat 5320926530, Int.negSucc 60507803874, Int.negSucc 41186911649, Int.ofNat 1840356709, Int.ofNat 14253740944,
    Int.ofNat 3626889133, Int.ofNat 1211954789, Int.negSucc 409148116, Int.negSucc 86872239, Int.negSucc 27661050, Int.negSucc 1818184, Int.negSucc 80372, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6033709597, Int.ofNat 101762684042, Int.ofNat 14384086238, Int.ofNat 91125827932, Int.ofNat 20200390125, Int.ofNat 69503250132, Int.ofNat 25813742243, Int.ofNat 37392874395,
    Int.ofNat 24631058529, Int.negSucc 1926546821, Int.ofNat 8629709658, Int.negSucc 41017402607, Int.negSucc 25904912755, Int.negSucc 69551703067, Int.negSucc 68063716982, Int.negSucc 79314456368,
    Int.negSucc 85228140879, Int.negSucc 69621571084, Int.negSucc 37798004203, Int.negSucc 45784084791, Int.ofNat 72314965180, Int.negSucc 11063692867, Int.ofNat 157492453601, Int.ofNat 28278213122,
    Int.ofNat 101115523792, Int.ofNat 39368316697, Int.negSucc 68497928680, Int.negSucc 11482926603, Int.negSucc 133359995185, Int.negSucc 53650994112, Int.negSucc 1228946488, Int.ofNat 23293746126,
    Int.ofNat 80453115218, Int.ofNat 68943026627, Int.negSucc 9357340357, Int.negSucc 50704526430, Int.negSucc 32300600647, Int.ofNat 2413146834, Int.ofNat 13141935674, Int.ofNat 3323794799,
    Int.ofNat 1147938588, Int.negSucc 400915605, Int.negSucc 86872239, Int.negSucc 28300331, Int.negSucc 1902751, Int.negSucc 85979, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8730311646, Int.negSucc 42420478757, Int.negSucc 21447850440, Int.negSucc 45919893099, Int.negSucc 32749342540, Int.negSucc 52904061461, Int.negSucc 49182878870, Int.negSucc 62477457714,
    Int.negSucc 66672673029, Int.negSucc 71124617875, Int.negSucc 79357163529, Int.negSucc 70758884827, Int.negSucc 80939475223, Int.negSucc 49015158005, Int.negSucc 67407094852, Int.ofNat 3788874872,
    Int.negSucc 39867737815, Int.ofNat 78780501868, Int.negSucc 5612904895, Int.ofNat 134127785242, Int.ofNat 22623138950, Int.ofNat 111024287415, Int.ofNat 28427465649, Int.negSucc 766978594,
    Int.ofNat 1776902152, Int.negSucc 105500789542, Int.negSucc 33843830487, Int.negSucc 80180064096, Int.negSucc 19038762283, Int.ofNat 34425424960, Int.ofNat 43995992462, Int.ofNat 56101664586,
    Int.ofNat 33801008471, Int.negSucc 19162614144, Int.negSucc 39988520967, Int.negSucc 22866507539, Int.ofNat 2938305858, Int.ofNat 11624684616, Int.ofNat 2870826775, Int.ofNat 1029590310,
    Int.negSucc 377174551, Int.negSucc 83090712, Int.negSucc 27661050, Int.negSucc 1902751, Int.negSucc 87933, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32181276510, Int.negSucc 73675310439, Int.negSucc 62603029269, Int.negSucc 74629389535, Int.negSucc 56625461863, Int.negSucc 75111869573, Int.negSucc 44391163607, Int.negSucc 72542974601,
    Int.negSucc 22928322359, Int.negSucc 63939611489, Int.ofNat 10238935073, Int.negSucc 47346649384, Int.ofNat 53822085590, Int.negSucc 23749800273, Int.ofNat 97891814919, Int.ofNat 1467657607,
    Int.ofNat 120998833358, Int.ofNat 19037996472, Int.ofNat 97495355156, Int.ofNat 19604648325, Int.ofNat 21487269959, Int.ofNat 1097753548, Int.negSucc 66090078418, Int.negSucc 22705473566,
    Int.negSucc 90896462944, Int.negSucc 23324172748, Int.negSucc 25647470233, Int.ofNat 12643851210, Int.ofNat 46734344761, Int.ofNat 41987944122, Int.ofNat 30562871630, Int.ofNat 8823446268,
    Int.negSucc 23035268036, Int.negSucc 29443012623, Int.negSucc 14150614162, Int.ofNat 3260627293, Int.ofNat 9855300877, Int.ofNat 2332901438, Int.ofNat 873931741, Int.negSucc 340616954,
    Int.negSucc 76010537, Int.negSucc 25827945, Int.negSucc 1818184, Int.negSucc 85979, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22218272095, Int.ofNat 36758090073, Int.negSucc 42914630095, Int.ofNat 43743618003, Int.negSucc 38177242965, Int.ofNat 57204622837, Int.negSucc 29916166582, Int.ofNat 75497950306,
    Int.negSucc 18278755523, Int.ofNat 94711669292, Int.negSucc 4688834057, Int.ofNat 107535821833, Int.ofNat 7548708943, Int.ofNat 103533905054, Int.ofNat 13649019764, Int.ofNat 73109930191,
    Int.ofNat 9548840242, Int.ofNat 16565412508, Int.negSucc 4196275263, Int.negSucc 45891363907, Int.negSucc 19017374297, Int.negSucc 76641459108, Int.negSucc 20260953450, Int.negSucc 49301209190,
    Int.ofNat 616841187, Int.ofNat 11947397337, Int.ofNat 28408518671, Int.ofNat 40456294228, Int.ofNat 28121387039, Int.ofNat 9331759757, Int.negSucc 5750754318, Int.negSucc 21702086543,
    Int.negSucc 20011199345, Int.negSucc 7047177043, Int.ofNat 3295708334, Int.ofNat 7998240368, Int.ofNat 1778648539, Int.ofNat 701397830, Int.negSucc 295181847, Int.negSucc 66496934,
    Int.negSucc 23036917, Int.negSucc 1660081, Int.negSucc 80372, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48887586846, Int.negSucc 3667262019, Int.ofNat 98064113135, Int.negSucc 1989453543, Int.ofNat 98176093720, Int.ofNat 890033146, Int.ofNat 95857680326, Int.ofNat 3931440933,
    Int.ofNat 87550561805, Int.ofNat 5519987114, Int.ofNat 69230036764, Int.ofNat 3828530436, Int.ofNat 38481404603, Int.negSucc 2164085059, Int.negSucc 2072673916, Int.negSucc 11106226258,
    Int.negSucc 41566654979, Int.negSucc 18154669015, Int.negSucc 62116406795, Int.negSucc 16278012493, Int.negSucc 49237949003, Int.negSucc 1626276975, Int.negSucc 8924101315, Int.ofNat 19050115708,
    Int.ofNat 26496699566, Int.ofNat 27812513822, Int.ofNat 24791347343, Int.ofNat 12154663985, Int.negSucc 4398819013, Int.negSucc 11740280100, Int.negSucc 17022359363, Int.negSucc 12337214094,
    Int.negSucc 1968835630, Int.ofNat 3045404142, Int.ofNat 6204950571, Int.ofNat 1266777276, Int.ofNat 531557633, Int.negSucc 245374177, Int.negSucc 55625079, Int.negSucc 19625497,
    Int.negSucc 1448156, Int.negSucc 71821, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 1619688107, Int.ofNat 50338243818, Int.negSucc 3486130912, Int.ofNat 45497980504, Int.negSucc 4343274351, Int.ofNat 35411536935, Int.negSucc 6091805586, Int.ofNat 19721583095,
    Int.negSucc 8946046713, Int.negSucc 962183702, Int.negSucc 12638680441, Int.negSucc 23844697396, Int.negSucc 15922368417, Int.negSucc 43084686519, Int.negSucc 16371025687, Int.negSucc 50637877137,
    Int.negSucc 11155960357, Int.negSucc 40248607219, Int.ofNat 703883434, Int.negSucc 14034126210, Int.ofNat 15414204167, Int.ofNat 13584771429, Int.ofNat 23911340011, Int.ofNat 23080427395,
    Int.ofNat 17776537495, Int.ofNat 8741335157, Int.ofNat 103943965, Int.negSucc 10356217576, Int.negSucc 11987983391, Int.negSucc 11127081500, Int.negSucc 6685950908, Int.ofNat 1120997826,
    Int.ofNat 2582021190, Int.ofNat 4594276031, Int.ofNat 837018255, Int.ofNat 379684137, Int.negSucc 195549193, Int.negSucc 44482912, Int.negSucc 15966375, Int.negSucc 1206796,
    Int.negSucc 61347, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8206242783, Int.negSucc 15511487451, Int.negSucc 18102206409, Int.negSucc 15703748577, Int.negSucc 22861229102, Int.negSucc 15895866702, Int.negSucc 29661950396, Int.negSucc 15640498226,
    Int.negSucc 36552038982, Int.negSucc 14174059437, Int.negSucc 40606028964, Int.negSucc 10500289819, Int.negSucc 38478551891, Int.negSucc 3820665749, Int.negSucc 27969327463, Int.ofNat 5581982796,
    Int.negSucc 10398845224, Int.ofNat 15331948749, Int.ofNat 7788875896, Int.ofNat 20884903044, Int.ofNat 17047405332, Int.ofNat 17795747808, Int.ofNat 11793693519, Int.ofNat 6247049587,
    Int.negSucc 2181484909, Int.negSucc 6118865753, Int.negSucc 10465673089, Int.negSucc 9342095759, Int.negSucc 5720300026, Int.negSucc 2964502198, Int.ofNat 2574567559, Int.ofNat 2013194316,
    Int.ofNat 3241081678, Int.ofNat 507218055, Int.ofNat 254938485, Int.negSucc 149315223, Int.negSucc 33998433, Int.negSucc 12401873, Int.negSucc 960511, Int.negSucc 50079,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4337142468, Int.negSucc 32458077450, Int.negSucc 8196528506, Int.negSucc 32232723487, Int.negSucc 6696721376, Int.negSucc 31235531743, Int.negSucc 4006296366, Int.negSucc 28509037008,
    Int.ofNat 35890869, Int.negSucc 23033906933, Int.ofNat 5362790686, Int.negSucc 14367754070, Int.ofNat 11352763202, Int.negSucc 3472994447, Int.ofNat 16538244222, Int.ofNat 6759031509,
    Int.ofNat 18703310374, Int.ofNat 12174824246, Int.ofNat 15820259013, Int.ofNat 9843133916, Int.ofNat 7845773839, Int.ofNat 1326110531, Int.negSucc 1810760571, Int.negSucc 6692778821,
    Int.negSucc 7470539660, Int.negSucc 7495673674, Int.negSucc 5970604892, Int.negSucc 1744244239, Int.negSucc 827194658, Int.ofNat 2888384419, Int.ofNat 1444286731, Int.ofNat 2174520142,
    Int.ofNat 275995040, Int.ofNat 160305836, Int.negSucc 109162058, Int.negSucc 24827549, Int.negSucc 9194910, Int.negSucc 729988, Int.negSucc 39062, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6575872622, Int.ofNat 8376334036, Int.negSucc 12468357352, Int.ofNat 9293036924, Int.negSucc 10396332302, Int.ofNat 11008383392, Int.negSucc 6941160932, Int.ofNat 13232267749,
    Int.negSucc 2332476019, Int.ofNat 15419828433, Int.ofNat 2724735351, Int.ofNat 16726857980, Int.ofNat 6916279870, Int.ofNat 16123492019, Int.ofNat 8573622384, Int.ofNat 12798869971,
    Int.ofNat 6525507076, Int.ofNat 6852385923, Int.ofNat 1311958312, Int.negSucc 100584255, Int.negSucc 4245153130, Int.negSucc 5196000789, Int.negSucc 6431055010, Int.negSucc 6056817997,
    Int.negSucc 3854182519, Int.negSucc 3118996216, Int.ofNat 594768131, Int.ofNat 182738006, Int.ofNat 2552251152, Int.ofNat 951845026, Int.ofNat 1384793764, Int.ofNat 128852879,
    Int.ofNat 93871825, Int.negSucc 76353308, Int.negSucc 17316494, Int.negSucc 6505011, Int.negSucc 529599, Int.negSucc 29105, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7576862066, Int.ofNat 2394705116, Int.ofNat 15179395139, Int.ofNat 2991702360, Int.ofNat 15173946091, Int.ofNat 4007216232, Int.ofNat 14896720664, Int.ofNat 5068524497,
    Int.ofNat 13981590231, Int.ofNat 5623624171, Int.ofNat 12028641373, Int.ofNat 5065770515, Int.ofNat 8788457868, Int.ofNat 3028887724, Int.ofNat 4427121047, Int.negSucc 204560537,
    Int.negSucc 251107526, Int.negSucc 3465822045, Int.negSucc 3879823160, Int.negSucc 5073323115, Int.negSucc 5147538321, Int.negSucc 3982508319, Int.negSucc 3806291372, Int.negSucc 978844168,
    Int.negSucc 1227668375, Int.ofNat 1580185652, Int.ofNat 505873775, Int.ofNat 1953223688, Int.ofNat 573678842, Int.ofNat 835269703, Int.ofNat 45200081, Int.ofNat 50745339,
    Int.negSucc 51052319, Int.negSucc 11530656, Int.negSucc 4389614, Int.negSucc 366646, Int.negSucc 20709, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1560488572, Int.ofNat 9711226352, Int.ofNat 3053570978, Int.ofNat 9198586745, Int.ofNat 2805348038, Int.ofNat 8125238956, Int.ofNat 2256844028, Int.ofNat 6434155964,
    Int.ofNat 1275671864, Int.ofNat 4136123919, Int.negSucc 176103660, Int.ofNat 1409626864, Int.negSucc 1910212224, Int.negSucc 1321855264, Int.negSucc 3436328303, Int.negSucc 3418989085,
    Int.negSucc 4073592823, Int.negSucc 4247214838, Int.negSucc 3331933665, Int.negSucc 3570120485, Int.negSucc 1409034662, Int.negSucc 1874817868, Int.ofNat 668514802, Int.negSucc 226887742,
    Int.ofNat 1690382092, Int.ofNat 486771456, Int.ofNat 1340844202, Int.ofNat 313325542, Int.ofNat 476050894, Int.ofNat 4227938, Int.ofNat 24951533, Int.negSucc 32602762,
    Int.negSucc 7326669, Int.negSucc 2824197, Int.negSucc 242124, Int.negSucc 14066, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 907689205, Int.negSucc 1177821658, Int.ofNat 1594445566, Int.negSucc 1393569592, Int.ofNat 952087883, Int.negSucc 1806926267, Int.negSucc 41179099, Int.negSucc 2360350461,
    Int.negSucc 1242872067, Int.negSucc 2925720583, Int.negSucc 2421793016, Int.negSucc 3289479837, Int.negSucc 3275588203, Int.negSucc 3192970138, Int.negSucc 3512028418, Int.negSucc 2456228509,
    Int.negSucc 2994605331, Int.negSucc 1153590551, Int.negSucc 1886156456, Int.ofNat 290553051, Int.negSucc 654986385, Int.ofNat 1260830806, Int.ofNat 163722112, Int.ofNat 1375893498,
    Int.ofNat 348329022, Int.ofNat 839165327, Int.ofNat 152310951, Int.ofNat 255666454, Int.negSucc 11398766, Int.ofNat 10846732, Int.negSucc 19867489, Int.negSucc 4439974,
    Int.negSucc 1731571, Int.negSucc 152448, Int.negSucc 9117, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1382381742, Int.negSucc 2219147265, Int.negSucc 2771623227, Int.negSucc 2363851553, Int.negSucc 2774967081, Int.negSucc 2602044457, Int.negSucc 2723973711, Int.negSucc 2836046935,
    Int.negSucc 2540576464, Int.negSucc 2937401772, Int.negSucc 2140403632, Int.negSucc 2781731326, Int.negSucc 1475918574, Int.negSucc 2303991540, Int.negSucc 594610593, Int.negSucc 1556265974,
    Int.ofNat 322810283, Int.negSucc 726259586, Int.ofNat 1000497144, Int.negSucc 71005547, Int.ofNat 1210715276, Int.ofNat 230432554, Int.ofNat 950941409, Int.ofNat 206537177,
    Int.ofNat 482743707, Int.ofNat 63372422, Int.ofNat 128961927, Int.negSucc 14093891, Int.ofNat 3898575, Int.negSucc 11541408, Int.negSucc 2564540, Int.negSucc 1011163,
    Int.negSucc 91469, Int.negSucc 5636, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_3_r3_e0_M : List (List Int) := bx_LHA_3_r3_e0_p0 ++ bx_LHA_3_r3_e0_p1 ++ bx_LHA_3_r3_e0_p2 ++ bx_LHA_3_r3_e0_p3 ++ bx_LHA_3_r3_e0_p4 ++ bx_LHA_3_r3_e0_p5 ++ bx_LHA_3_r3_e0_p6
private def bx_LHA_3_r3_e0 : List (List Int) × Nat := (bx_LHA_3_r3_e0_M, 2841283345813243)
private def bx_LHA_3_r3 : List (List (List Int) × Nat) := [bx_LHA_3_r3_e0]

private def bx_LHA_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x199b9191b4e1316e70 0x3396bfe46d91dfb63c9f true 0x8c8982b0f2bc333ad298abfcb82c977fc5beb3ab8ba211d7d70a2ebada5c644fd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eedc9eecf6a9bc466d160c42264f04c765c2a1ec5ea9795b2ef5673b090a14bab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009aee9277a692e71582c9353eedd1232c29e7b0f154fcea1ca33d3d734f4a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128571cb97a3fcda892a59684a878f9ed410c294962981fc74855120ad4f713c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cddb625d581a153ab8ec20f2b993cd543165153276e02b235e5e15a5fca1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a725f9fe2e8b779835c72aa097fbf78fe2cfa64e685f6090ce0eb888019a753cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067b64da7a8de7fc2a2191281bb49fbf3c5cfb6690444f9effd05114be09d9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151b22a1c5f6c847cfa67728c6cce51dc0099b260f6cf2a5b4e1ed57477d016ee2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d01073273197a770b2a68350b6a1f5f7026a25258c057419253e67df7e60d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8888f52f666fcfc252b0b680436072f3d0e3fe4c28120b6c27c9a7b90bbd3610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d58a25a61c56d952f3a978802bf4caae641856bed287d1848c93b26dfe0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000387c9004374c0b81c981610b2862bd8f28f549a126edc306bcf03d0b57bb9690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081ce5354eba7edb275a5fa0b3282950e2c5fc0bc6e20ce463e02dbb77cdc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d593e11da6727e5a57dbeaf6edf2ff39b9d1bd61a76df06af4516f41c4c0de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003307919d421352f44c633ed72568eaa9173b9b03ed4174d16290633f5cb900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d7a2d0801dd35142dde45db60a1927ebe8d3ccf60d00ab4b3b6ac38d0ef4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbee2fa3d0dad7f0855b68615fce447532faf6a60a0ae0b856961d1eba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c223ac817a0edd92794e7f2bd021928dbd39f4e851f41ba02fc0c49925200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a40e028751a25eeaff5fd4993d952aa1d23d2f5fd2e769713f982d5e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078052b3222bf084a009e641d51ba964653c85dbea830a5bf181f0bbaf38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f54a92ab0a42e7fba6feadb058b8221349c588e88e358109856ce06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009253dbcbedc5d58cb3469783b9abe15346bd0fc23af675fd47a648bb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a127f3a0276ff9ad8d5f63aaa69cff0fc39e1aa9765e6328d0168920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b511281ea3ddd4fe71b8c6c3cc70898d11ee5bd2141ae2878dc6b0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf2657027c38ca2d715d961b0bdb1b34b5efb1ac02617785aea5940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683de41d5a69ed9805b2814b1a2cf736875d8d68ee6f3ae579d76a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc7e3ef2cea9de22f4a0fee0880dc467192face90ad178864fc90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d81a5c24825a92d4724b8facac0115f94ec70d5bbe4f4ce78d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009bf8695d92208732d9d654f8e479bcb19b5264df07f0e22d33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca359584061db76294aebfd553e1ffe1def04a7fcdab89809a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c24535991ce9e79907f612b7db5dd75b4da90ceef168c9520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80a84ef606a2431a0380f3b52dbd4222ec3c2bedecb3f52c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a20b7e7bd440fbfd8a4f7bc27567e11d7d244f6e49b6738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003053656775cbfa392b6fee09be2c55b86a3587bf0cefcb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed87786ed52d5fc6dc7cc2cf71a78f76e65288cda738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad2a21ce2c2a7e353c91d2cbe23f963710d50d929338800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040081402c566c35dc549ab822c4e5a6bc81c9889bf100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dea6a687611e404f7743ff0ffb5366d9d43aeb0768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0e54371a98eb4b09e26f6f34d61966f043b96fcb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f05fae0b563c83e7255a849d575fdb99628e336c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb62a859a92bc1f89ce55244cd6576e92f629400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063b2f2ba903079fb934e60f955d75dbf527a580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381cd3d4d907d82047da4d6c366b2f15c6d6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743a0bfb42cdd3091e19a8d824f5a6a8b7b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004624c341f7277ae4886cabbc6504d86acb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006131165916ad131d5d133c3ebc392fa680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b1ac7f9879d4e20f4dd7433e5cadb6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037880bcca3cb908548d8f0d62c7c678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef65bd2e3999fc3ee720b555018c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001372f6f6ff12d7bbe1cbfe7a7ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089dfe6e2851547f20f759ffe500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320171965c0c58dcf94ffb7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df5d138ca436597c2ada460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a9dd085f0d2dd46c2d 0x1137b841c90db4617f120bc4a7730ede4b68c6505e45aec0c018042404eaacbbb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023874ecd06ff017c227dcfb6cb7d82bd45230be00102993b3df5ef38e3d46809d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc700c007897391d7e36a4f4a7252ec336278b427413e06ead4d30ea74a781bfdd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eb905f4adbfb6a1e8413f49179651674807fb2ce1396b7694e3e00a3959b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018079272be003a359a9b0c58d7f92245e449bbb1c00296c0714ab5a4e22b447c3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349b19bd205cc92e06467fa643298cff562292e5b9f9a96aa71464d5e98c54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001932a2f329378582cb3334b4981edb3c5bf60292aabf34e617cf5441d503d27574800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1d142b58af2f9f4fbe583c9316b45d607216f63800f58303fd1f41959b5fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbafd27c18c1f0c4d8d67aace18a63403d67ebd8d7513fcd79ec027522dc68694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2aefba86f1775e87b8dedad10a720994b96855b74b155955f0bfbc9fd7c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000663221c6ff9778e6748b70a1e4698629058ebcb0c286f70d6d84a188be306eaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b09e25150952a4290e2a602e06e9782f556d6f0f87d19c157376267c62f2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9da900c671b844e71ddaea7266e2d09788f0cd555702cf5e84f905550dd598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055972c9035e928c6a05f51bc083e30ac3ef0767f152d38c69c9dbb7c59e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c1a424f450f2ce8ff4aeab2903f67965ee3204a05c3c464f3bab0088ce461000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb010615f605ee6d2f97b25302cf74e482e98fa884ccdf8f4b9714780200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db5d4f5615be86ee13eeb5ce8b786e1b20cf89a5fc94e5e1ae5ad42c94ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645b577bc97a520c0f313bce990287324e83aa7d2b5df284d294a8150c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b2453607b7b33c1fd19a3b3597a1940a2c23a499c8676757cf791672e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077e238408b55a72fb734783ac2aa3d945c6af9f5badac9a3949fa0f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022304679d707efd769f2427785f0ca0098c806324cfdff7fde66436b98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201790c4918c66aaa2d09810b418e7d6e9e21efbb2d624c1742c6d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024cc4ee7eccbe8fee7f75522c515e45f308d7bd32fd942ecb3464be6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f3c255d5d6b84f0050c8cf997235435590902f915e0bfb1d6e1f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0a3bf0283e2e7433d2b09b0b83c3386a83649c75f882e17e85da24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003527e7255c1d74d1f4dd71238daeecbfe7d186ddafd124e56893e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149e7f8e5523beca516a6879fc4e02f4efe4eea4a8bdb79f76615f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e19a2ea225875594f7fcab15599f303936016ba5c291ee2b0b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acee7b679a00ea4d16ba32dd0a5d52151fee7d578c850e02f108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef1212a478fc5ff0f741baf695c6a36143c512750cf3146f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000477ce96c3f7946fc8fe1aac27ec1271e1ccd0f7ef02dcfdd4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001015f8dfdf0e681807253039d1b98a7652ed07bc3609d09cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173b8d63b717ad0b73c1a9751e243fddd641eec0fb51da9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006761e21bc550a3a8e670753febddcc3f7e46abfd81828200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6ef41eaa525234dacee97a4b9082ca793a9e708b0f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe6ac21c1fb30908fae02b10674d35201b96fb62c8d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012999095d777507e266d2dce2afa5bc0fa03357f1b710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077ddcbf3e8dc22910d622682c8b7583b55989adbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf585cfb31200edc82d34315ea3234e32d966ab8d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152322982ca4d5dcfa8b0466e1a237c0d77d3576c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000523e9792a8fe2433b98f9f9117e7e03d18f5d6d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf5aa4438b49a5fd6db564bd104103228ee3a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ffd7f5a8bc3069e3ef772e33e8f774c233da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ae592e20481ea91897d08a96c6196c18e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0acf220b33dbef7a32ccbec781442f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043e88d67c2e049784af5146ed901c31440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d67e0c6a8ced3a317907a4de6ef3b4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dba9926d484cb81f5b6552b3d24ed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235529a6de6cf4435fa91cde3565e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f17493c1184b00cff20bdb5ad40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e26f76dae6b307c4e8766052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003424c2116a613d1c4eec3f520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba7fc5a002e0396ee95e62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d987d0bdd584d215c0a 0x928aff5422e86819385a1f9a8f9a824d6e365c7346c9ea718c399b1964db6b0b1b820e0c560f83dbeaa2dea15d3727df93ce5d763 0x137c0c5080692405039741000536798e96501732f95a3f7615aa45ab78b3ac2e55c5d7b26b960476f76339d62e7e8d1370965f364c,
  BSMonomPM.mk 56 0x2973b14d6a34173604 0x240cea4c659b4238acb8 true 0x4bfec4a70c5a121db8afef5e4904ab08d12b531ded95bd6385f9feb7bc083cb9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000353010a59e47b0870468c6e55b273ecc72e24146ad687a1be77c667721a820f67400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd60e94ffbe01d450a2225dfdf83aa1725c58aee055d80b81a4ea746f6a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0ec54d8292583a6fecaf2c77265606c9e90974fc4f675c7e29d90c38522d59780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008574ca25435de78520236e6d01226f2761cf928affdf87ff1ae7d07378d1e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fea1a1e0bb78c2f0f74357b8ea45ee8d7738bb048cb556bf27c613fa5bd8e162c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0f8f53a2150cef076482a1cf2e9f9069cc8831d9ca710cfcad3e36961f07800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2a64776721d72f93500498ef478c645011b5e3bb5e3598008707d14bf4a6ed9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000615f4dbb8fa6a4dead416b7de9bfdf23565483d0d5acecb8b38af103e365540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d0026204522534e57765766e9e3f05babb0aea12bc6d876f67aa2631f876d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000693cb720eca7f66f03c25c855fc108872449776dc6da34fa09f935e75a019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e3533361663fde0ac4a09d0d935e61f6b40bb9c58d40686ec0de7a89a80de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000435314d1d9b309554980b6541b6201bd99f841d13986f9530b6042f8ac80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000949bbe51dc2fcc06dd331231eed28f5ab45a4cab48ad5845d79c0d2c212f48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd6963a21d414d96221b4b5cab625c77638bd2e8e6e72d07b470da9edba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a99cc767a29f6e09ab195ca08d350be7dcd0bd46feb9086b2998d9f705e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e210abedcaef7e41dcadb4dd61c2c85c4d777f547e0e78ed5a82e32f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000390f07b996b2df6150958290aef42d854ac91638199e4bd0faa14914ac400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197628b8d08f27381b28820911ec467a5ce88817ed873e44a03470d7480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d661637586bfed158ff3b5fdd20eff0dec5e94c302a643b50257f1da10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c54ca7a2c1abecd4d4a6d75d25fde62edc9f29e09326c7444eb21b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007646e1a727a0e085cc78eb205073b2c64a0a65f357ffda945b585a7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b1007df52338020e8535cde55bab1c0c6d9cf6b7482acd5b0543ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007500f61ac6a46299c88b42bf0c42e8aa1d0b306cbf79a172747c0ec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090647a953cbcbbaf3e4e6c4c493551188c271d95cf317d5c47cc1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afc4f99d1f9be43599e0fce6f78f929c02aa05016c6a482678544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095796ec494bc039e2593e72dd23a380d21f42e50e5680473d87700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037cd29442c3cc59e038259837218b361fb14ab35b6b44bbec9cdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007778307a3e32a6519a2129e2d8840009174ccd41c8671857bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00fed2d4dc478d84cd78a011a704b6f7fcf1763b109d1a4d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e4047e253176832c31b940f8f594268a8576c422bd93de60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49be60a3452eb586875f807e76d84daefccf0a096133009400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235203edd8e0b1e841f9ae5fe04249a8389e8256b3b5c50800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000311fb1f8e10b0e7defc81356ed7998a40fc4809fd8d1a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfc7e7c841b075828dbb8f077c2c555b49017375748c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b644d552602cf38d61c88f750fb28447c6e9460c6c2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4239c23ea7b5276c6df2de56c31f6f86fa3db08080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000207b1f3d41d523868fc5dad68e74edc2c31b0ab76b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4c15da763a74684e471ce0be0dad745f47256bea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004620f59f9b60365dd6fdd99092767ca39e972adf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb423b41deb7b61a819ddeb13d3b490c8a213c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007081b03b56ea45a1caf9398fe595efb14ecfb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374610c65b5bfb9b45617a99e86f312da475e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082d742eed50a8be1b19e2a9aad7fe11fd5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045406ad0f64fb67f1c2bdd0602cdd15393000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a8979deac28a2457ecff6204c0ddd1a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003940cf4fa23a7aad13c04e174ff43f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000396515c46b7fa874622076583d94db8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8f53795e874ce7bd8a15315b9f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125e1ce58bbf52c520ee7ae0a4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c85afd6c3d1e5e62fdb9f09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c83bbe0a95eb29cd97ebd2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b635ddc6a5cc7ff281c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363980db674dea0432c6 0x9259c110dd25c623accf3ca5d9e3410f7eac16f6eb77bcb1156529caab9989d0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138e4a48eb83c8a43e12f8baf5866e8f60e81c21b10fc1096ed8b5d95d3b61c408c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b79af74afcecc61873db02b7fd83d1748a17b22aff924ace9fca89c69ceab43a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204780af12c26a3969e87998b1c88015b0c4c571afacbd36c132340ba4921400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3409a0d3c3388135b2d01de5d35692820075f24f150752c582c9c04432e6a84880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c0fed20538aefcd196fc6e6327188f323301f9fdfc2dfd96c31d1a731cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f700436e159824ef4c71a6402c8f5ce7183a2d935e6783d481fad144695f6ef4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049c760b59847b41b7c6dc4b94fa379888c0d8ac3b4f7c32b707c937b4f8a720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fdbdebc6d0fb0a6c6a8af5042642a0c2eb7e22557d6c1f13b0569526da9f52fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cdf605d8b079d940c491e12fe440fb42d585496b78fbde01735ee1dd9bb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000434eedf060df1ee17f36b6f164641970451622af1b68cda88c31b97e8c6a06840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000594cc6da022da0f781852a3f50d4cbd228ecf6675f8d5e5651e2f4a5257340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c6a083384ac8da24c1419faa711c1f43d5501a29de047bb933c2e6b9d764000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d87dee67325a560c2171a2be9c26bc12e2441ce367b2c80fa10c60d4a04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414761debf2ee52a70dcb0ddd5275112f88ed5c59f2ed6d5ad92fcbe8be2f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7ce207a4672ebab4c61948bddb9b5d0a3e04da8645a8812d78366349800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15c0c531567f99c4fa8a015513c505fa61092098cf365275e4d021717e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003affeb83439754a6aa1a6d9fb01b396e0265265ed6bf1a144045f60a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dc09efb97a3570033f730373e4336f7deaaf430a40c193fca092ed9cd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2ba2de83d7aace0a9998532a1ab25e4d23901e6863284fd38bdd7f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1d2e7a10da81008ee832bb22112ff00cd5da18ead98067c5cdab90a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cf60814b861016b11a2cd75c9572cca0407bea705aeab112a04b94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e514c3caa40e410017fbc6f7b77868184de0ac342b3523fbe85ac4e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020252fbb0ccbe0115e8a9d7659cd8e407172a6607f923b54a07ec6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9334e07260e982e1b5c3378236d0c51edd7369f621f04e9f4639cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f20099463a2ab84e9ec41db37ff50f7ffc2c1fbeb0fd2c06fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125929049cddae3a6f0b6b2750847116b6417793636859f749f63a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227f8b24f7c75b2a24357aee2c24967974fb667b8cecaca48c9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ff3ccdc7ea1fd7cc6d5b790966dbad21421a4e72814591180c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001840ff271c49a848f34d9a3a2b8f6cf91758e5b83b7e3c6a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b6435d7320c42cb0209239e4ce16805ca4055839b4c59a4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3148b0461f923f34088d3d39c003a5511bbb6b5dea31da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017300bf78267741dc86bb8777dfeba9f575aed442a8984e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005890413bdb094b8a40fb687a345e978f26519ed8380fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061b72db6104218dda5211fd2741472411a700452aced4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c792fd6b8cbd7bbd6b49c4785770b4c90f00534064780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e56a63a693dcd3aa34ac76cd37d00574db9fce1c96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0aec18782aaa9c553ac1175d4e0b30f6b4db1d58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003177cc504932b6767563a4d2e9cd5fc35969cf4b6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001434e3be644e9d63edfca49ccc96e4494c180de2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4fed2214798c64beffab4cafefc16b94ca4a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aff4a81b2edbe4f5eaee6766a1d1ab802974800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8a6b03e1699d4b7b49b96a354e5a4beff160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040eaa8cc59dade0f65bd3f324fff25369fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bca725b2fbd3638e4dcb004ee46ac506000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429e373ad123384c03d7a74198666be7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c0f293da20427f4f4a25ed9d5141ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b6b3eae5834086b9613fe0d292014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230148d3655b5c1a01ef7a4619fcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe2a3025b6ba9bd45b57c6d8b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008081b52fdea1d269ce06caf89000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729a670520d3c0915ddc7160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af3f39496653efc8707fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fb4a669b9e3b5ecfd26 0x4f5c96996c28638da0013862376a12c0a20a9d4ec8d53ae54c8a32074415e5e8ee8a6ab475b3698a6e8bfdb317efb5065da16bae6 0xa6546943934c87750ae56c753829a3dfacd19193e3f25c48909adb0daa71ddc733f5e8f8345374182ae3add76dbe52c77916f976e,
  BSMonomPM.mk 56 0x3805bfb2f2710e1da3 0x18c93f51a9e3979002aa true 0x32550465ee1a1ed2e166dcf2a8da1aaac64ecc55c65d0395524d62e3c158b3cc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002115da44e327585e29142e8a0532d0cf99dea3a942a47a1f837716fc38d1d5e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063bb6c453b59aedabea12794f93e643f6c7fb154a0c1c9787869ee9d5ded6444200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a07469f730814f412f1410b04185c94ea93d049beaf53003c91de98aaf8a2fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb30a2641904597dda83aeb4c8ebad5e880408e93286c3535d8cf96dd8cb4dc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016dbc6ea9b60192ed4d5454f8a8c05db9085562eb123ff74816b6663c6513dd918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003debff2c1c83b1b6c6e087fed9143e565d9127e1a84e059929bc9fb4fca44ec970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed79c494df60d2142659d1dffac5745fc96482cff1cb98cce804d01c5f48b6740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e129c3819573253c897b41fec5b514c4c41486107097aee730a3133701118e5b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314f1550718801e5a4151c5f3c93ff598f8069d1d64289934987686129ac4820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fd2eafaf1d736291fa0e9ff31bccf93b98048356df9e20221e524ff4b79914c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee213d6c5f8632f29fec1af65b7b54ba1ad767d5d19c6c96908efed76bece6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e50f957b1d508d0d830b049578363b28447cf3b83daac4b87a1dc021285161900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9284f5ae9545dab79498f5bb54a1de0a5c094346c3d60147cf313e0d371f98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d10c9aedf5e40de114457f4095801346f4390959d3eed1909f36ae5784ed4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386d4192174238c3c50f486fe6d5c457e7739456dd0ca0806ac3997ec41b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bafd5dd5cb4e576ca868f8c64a6575d10c20da1d4b05a37fcd83620e13a160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5c4608ae3515dab4e7ce0610dd49e325fb77e759d88156c4bf7530a6266800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7c5446b72b7fc2353759e990b79dbcf2d4cebd738a50a8f53f36c22934800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0cc4319ddd38a1eeb26c87edee07a21398fdddde403ee221eb7c90018e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7921528af6a0b78174a1e8814cb88349c498e35bc72b8efa9498d53be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a51c12b74b96b9f6aafe6f95150688ec4f2de9c269d2dcb4c41d3267000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c4360b0a17f48bde7e14f4f7921467727e70a351947d4e3048d4479d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000431edad0d3129aa38dc1c9a1438938070aa3e5b18fec0f1a6f98d83c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea200d683a99616293fb7fd44463f4bc58b3f512a32a218f26083ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047dc3629c9ec670dc99699f13e072f22e6c25fb23e9b63c8b784bc14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cbec957ca7d7a1daa8e8e1060cce2c640bf3818c182f9a2e7b48400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c244cc1919c86e971c994b6f9359aa2b904810062be7af1ccd293000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229069f9af325fd752a21ce8be209b8877ee886222596ebc305b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278312c7a0c3d5945dcbed051ce2014fc33145d3f7f06c24d3e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dc5606e23010a137c948471ebca68d05a38b0dea9c7bec76a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146666d71812217df03519369a95d4a6bd3f7e0193f57ff16580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881af994a45e8240bd471aa5ec5e19c4dd83a8262115293b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842f8a8edec6638516fa63af26fe450cf4d0f234b67d97d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f738acb62e8af63de1eafe5bf73eac63dd5cc6a3b998e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029c85f60fa210d162f4df32170d84c7e59f02c27a231d7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc19e3a550ccf0232aa83e1d03c2586c38d488fbc59e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a392388a1ba456b57bbbdac0bd9568b5cbe1fc6ef26a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f4181e5bd2e80942474583b3d6aa1161022e54201300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e9bf164d073ad754f527c534137cba9b834e3f4d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8a006a51e0ed5896fac7e6c634ea2566df2f903500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044f321a2bc99e08f6b886388638b7da7337a2e25c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5c4ba7c5a320429e1d29de60566f3f2ce3c10800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000724ef351120860a424f5f60cec67cc75b8fc62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e0c2f48901bf60d04740a1a6d7d96de244a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000875f617b448fefd34d911ad605516b543fe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042aa0f4f12fc4760050ad54777bef31970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dbcc01162627c83a9d4c06f89219d80400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035cbe83af2ddc8fb24673fb40c775692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038eebdea0e65b4503dbb3920a68fc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199c769a74a04157d857bf3a97ebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bafca88dbd63948518ac8da9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006131f5b7fad75a93becd612bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218ca99850681a9478388b1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d74148b59e2c335a4ae560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d55340cac3b1e95999 0x192a8232f70d0f6970b36e79546d0d556327662ae32e81caa926b171e0ac59e6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ec513584f0af3c41d921f6159280839cc2f3af7df57e09bfd73049dd3a65634c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104fb333fef0c2e0c90c007e0c0dcb03320b5071217837ae0556b56183663a4490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7d06c361f9f3787b41d8abfd61958f887ec88478ad974ccbd99b067fa73cbf570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c96f7aee695875201d44fc9744ba482b0f0056a34831f8af7974a254324929b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002407355d8234ba04b052ac60fa7169d13107e1c96473497db67e6c114b7e5429980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a54ecd59b7699376f761e251b9ab5b655abd045f4d4f23389f9c2702dffbae600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a83194b915d8b2193f21381d09499ed1b2dbd0d39516126936f39cb8418610c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ce7e2818bcd4a66e8cf947b812ec27ada03b423f9efec54becfc25ba35ac870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295f5c0fc69b4c791653fbba9936f1619c743f0f38ceb75a455ffbaf3932b2398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182f9979d7f1746f7ad17d2a5d3abb29bd304fa9fa9d3a11e6652b6d5da710c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b55d97c386d2bdb55082df5ea53ac4537535979b3b18d6527c57ecd257b8a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b8d9cf8d1d1b01730ffacb19d53ef64e12ce599493dfb90af97f5e09bb0170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f4bffe4aa4b6ce413092215f3a92cfbd6a1a25e0a0905383ede1c1f1fd8658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc932463f7663052895bf0429c6d3843c2ff71a2e541f120bce0a6b5f08d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a560f710adfa4a758ab5d7fe842a3a5637290f44245fd228b423a5b92d5b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048f4bbc496529c6aa4e8abf4520935b6f4166ca15d5078f16723d0e3b8b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048b5cd46742fc86126ab2557275ba374f6f824e27d93b7995974ce53b5b78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f89f310f0887a1cedbf358813d3c00f28193c18427499f795a1f8e100c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000961d0bcd1421cefe1f9a81901decdf7c2fe514349f9d0653b4de1b760520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d80e847bc8c8f3735865983568a7e32deaf520a3a00aee5724b2c0c5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec122d7a504d59bafdfa54ff030ef45978ccd0bc4ce4ca50095a72759000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd179b2438196f44f047bcedaf9bf916cd64b59ac6541e14545827440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e98135275b35f60d3cfd7a738936f101a461010e3a80822069e07a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea39db1bd69c13aa1ace6c6b499fffd197d716556f9607b68f9a0f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f175e4a92b76e129e798d68f9103ae307318ed1ddc3a7d969e722000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adb2d9803570fea361a2baa517e52fb3e6d5902ef4f8a106b6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8f3e7e385595f954204b4d666a4fbcfc755868bda5f89fa38b42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a69607c0e8ad3c5dfb2286671cb13081aa7c82f23b8df33d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000750abbe5da00d1d28bb0a8071079534edaa6699f0ae817b1d1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033dcbca3c35fda57d38359ebc32c5154f5451223c938b75f7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358ab51d5b10c17ad948cdbc942e0bdd5fe2715950c15e2dc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001550356f412de8aa5609b3dbd6eca4e556d5311643e941d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132c1790f3cf2c9c06103429ccce7ecb8d1b6e9b8d81422f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743163f90733646d129f1b4a67ab0893e696a561526fe40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556a8a41e84ff027ea49b1d1a4c6f824e8c16c0fe0d606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002073f8fcfcb88543103374d8514707afa7f605147d62800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124f2dcd5fb8324dc0f42ffdbdeeaa778609ea9093bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007440c3934178d05766802124a92e83c1de311baa98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa977d17c3c4ab449eac1761641b54a87e5e862f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143aa94ac2bc832b55db9561a092c0b4bb71aff7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c65c3221827b03ecf9770c06cc7afc9d0a22668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2a879d40c36d21d106bc9fc9eb5a575aaf6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082088e5c0a7e393ec87eff028d2bbf379c7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eec5aa3f29ed9a4d5b0fd83968fb0b51fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803be52909d1d5b7525af0d318bd09c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f806144f7b60e75fa9dc8cfb85590b24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540ef5edb25739d58e35d900b56f46e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fb46b7f76c69472f5fbf3b093430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218505f516ce0a84009f3619f290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd05f40367c4440c392de7689580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cd21b6a4dad80d08122aefb04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021212de540fd4d72cb7c861300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4501aa9aea4165fb973c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ece0d6a7d140db3c5d 0x3b081b24565d52ab6f05b028f8f0c20cd4fea5e4d8f71d02eaf46c112984bb1b134830511960f93c89f52cba8d51a7b25c55564bf 0x1b4cf47fd4b763c3dfb3c76cf5679b5358e708aece2a44de7228db2becbbbed8c83a2000906b4dc6fc53a1e6effd01d0437fa3d09,
  BSMonomPM.mk 56 0x3b071921821cfaf0a2 0x111783e4fc5964ac71a5 true 0x10619f37ff5c608fa731a49ba734fbbe8a78e43d0971767d259eea036f184171bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b281b59ce9f67b588192cbc823c8758d1d3ce4325585987a1a5f60a2b22fa9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002075959024a8d24c0da97a50de47cce6971ef3a859d29a30dd81ff19c46db11581c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5e6eb14e3359dfcadb5873e4080d1d870311c52b11a57d2b623c52e26ddaa5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a512949260f60f39bb40fe0b076a863908bea16850217af274d68e51796d5ac36a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059ffd2a27a3f13290907fea6ecc0f6d581ffb1d6ab7cf2d0cb6a991d7bf8f5fcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142743094522156d5fd13198cddced28f7f805394ce11e7b09a44f999c55efd80a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c97e8b6289e1cda6317aefd8db3fd03ec972d0a15fe07358bca964daa88f4270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001433bff26b1199b3bc0e9e1758714bf25ef93a997ab547294d11b303dbb3f75dec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e69b5afc52d67029d190f7b3e654808f67ce549bcccf8f05d1ed8aea98f1d022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c099d4bcdd004ea51248c98651b82c756375e379c1ff1483692b908f5fcbbdbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c615e0735918aac67d7cc22591360e288fdd2c87aa757574d767f21f29d88500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a86ee840f34bfe5c4d072179e32aff601e10377e5731385e6f3431984a937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ae4e53367df7b53f4fb321113b6aca77ecfc8685aa811090bf77d3aae2124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013db08685a76073fc7cb76dba2a14d07e7f03e6a075d3c84a88f551780776f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b86ca674b7fef5f87e143571043df22197f6691becef07f759026bde92500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb56cb001833b0fca7bb050e2f3d29b68e6507648d1c49895dd82d57d00be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004797f89563647f8d554b9a9dbd78b89eee89a4abe5cf37fa31eccbd2fcec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089237240defb097a5d82a46095c5b88ea5faadd7dfd246f954842407eab2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b66be5460ceadf6fae6ca2d96967a1cacdb929d2e929f3bce78b769ce7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9ee93bacbe4a1cfc6f8e56042090bd9a6c5c947cf46e22c4d7e216a46400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e58afc6603ab1b977c6f16f6b173bfa1fc2f7135046eee8229d3ff8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001323cfacd37da6503f8bd77f18aa18a9c7fc1150140e832659902aa9ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020357ab5c75cc96a84eaab11ae3b879f842bb066da13370d1b04480480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013752407163c6143a41a4e419d24a91ac759fcfd7a1e9658a0bb0e73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b45aa973a831ade83803cba8b2af5f1d1f4c7beb92df7fc36768580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7db59f6a1404d528aae9deabb724b4377da449084aeec1d0bcd9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a746813c839013362dfda92406999d7fbbe335946fa6e404c0f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b6d280c2c569075b445db1dcc3e60f8e2a4c68600810e9f8fee600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c69dbc2c7673771171a125078bcdee962034f773dd09a87e7dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d0c64944d132d1ab6665bc79d296aea7399d7b4a7b46b142c0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c785f1675efb42c7b11270ac56254777ed5cea2397739d9a3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e42b052c73a016a182840340e456a51520b2d3aeb844bbb2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005596dd8c36efbf13b943703607608c17b2ecdc3ce17b743740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096e164b0c5fd672de03dc2db0df8fb4a0b8fe52a21b98b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9e31930b5c59fc381c841768234cc6d55de95ecf640480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000255cbb451574b9c16e8611a30d972acb2b97ada70bbe5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000764c77385580907838cb9f6ced84bbe6bda88c45d977000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075cd90c5f6940343a830d3e3f5a7c990c641188457100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001750588c2115f085c1cd99748299df2c24261b96978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001277193af576f414fb07ab0243581ac47521b5d5c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003714fc024609a63cb96f3dbdf399e0ad38b6271680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248aff7f9ae7f12dfdd11cdac09027c31c51c248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f2a674d91b157947c35c0967b016117973ebe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b246c85526982d58615bd47abc9d80e14dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000744ba9f9f824d94aaf2a955dc0b9390d0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3ccb4c3969442eccd3bf559fce3b5c06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fdc611f107412fdfaad0fd9a42aa10340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f106b8d5a6bc647ac2c710b537f95900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000318a2d982a7927d18e6c4df42f1b618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001551c82a2c0ecc12fe578dbd7e23e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2edaf8254c3c9be1c4a0f706880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004af550ed643db04930fa256d2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c663031f0a07e5d07c032a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ad4d20cd620befc45eb6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019825798dcf872108cf6 0x830cf9bffae3047d398d24dd39a7ddf453c721e84b8bb3e92cf7501b78c20b8ddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b46390ed6b6e198c6b74e6d2bfd7b3e611400ee8d0e5adbfafea383644a9414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054f0b4d6816d370ecb3a4c0aa55e94999e98c56269da8c500570e3542d1579443e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b2f3557e180e67609f29be95cf5f4eafa4cc6718261ec8e8f985751085b86fb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0df7ad1bcf8aff9dff93a9994f967fc3572066074591d2c65953f6cf5cb88cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000945dd6e2b640c5901a7e4d9a3b412a51b18a18ed2effed120fb882420a45ecd48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b0d35d440aee07adff3d7c0059788253a23b5970e22159ad9e07ba2b527e56500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7d2fe951b859ad91d0eff8d12271e9f2d72d3f1c43768680bc7c4ee1d2d34b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001088fbfdddf7843abb204decea35cd10b383e2c6ea702620120243da39ea99e56c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c96e25fd08e6a57c19772070df9adb9f722b05fe895fbdfeefce32e44a60486c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007decbaa80848c2f9fb4c0fbd4d24070458d7c24c2e9d55a310e192262731bfcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf5dbf2d44877604f5b8ec9c399f015925b826199ab47ea26a7d7eb2c8e7d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283074167cd4d33850a4cc386ea565054730cff848ce878fa0b8fac153d6e3b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276c321f2e2e5a359b5acd0282c941cb330818c9db3704372111f4b599cf5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009077aaf4717d5a05d2d395b37834553e4a76071f65269ffd59d97921150ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04dd7a823b8f44dfd3eb154b35fd4f6b6f989150ad528fb279541783acd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a79e5556cbf73e650f9cd234071547adb9ee72849ebc4207f370dd33b95800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da244a114141ee304e23aea4c35a8a99e1c23d0b20119b1e0b793c0763f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e536ab440c052163cf1cb1387d14743cfc25486a5f74ac2a82364864de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004166c94af2068cac27997ca35a6b7997544deaaaa0d54419004b1ad8110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000451b7ef5c3fb1dbe5b95088b6b9b4341deaeaa0f416cbec42479753cb7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dbd46b008a58f89ec063e300ee14413729035ad6ae788dfb53f03e4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f9fa60b6a3ba8b64dec209f0e23cdb5434a778751aed5c6d4c429bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008de9a64b4aa8f1a39bd18168a625117caaf15938343844cbad15254a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000479212baf4c1dc2d5be0aed14242892c236a1982d17de6c8446dd6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ec871e878e300409b13835f06f60b9e3844eeb0440e09370587bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328a82b69af81f49a6a8731587ab6b6750ad7e6776dbe2e402a788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000706fa7f86f8cab293b3ae1e7b60493c55d65fd766f8b2cce7a13a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2b4ddc2c33589a2f8ab2c6a95e0950ea9dbcefa4416564354d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000457c680c2aba8962e372d814a4c0b37f707243bbe9684891e62800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6d3df2db79ec5ce80c6943560b36d05b71fd2ddf57d7ccd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b096d1d1e7f5a3cd0b1b27ac34fe30131d993c16d6b042610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000458bf310537ba58b810c984b340f5ffa539a0e20810fa806c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc522c7e65c4ad5ef8d44f9a7a73b3258e5a81d1844e5220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001350cc79215e8f4cdf6abebdd5385ce7a484d7e95c4456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c2207fb897d9da8fc1fc58a8feec8d8fbda8f70f8f7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044429ff7c772aeba35cfb8464664ae99cdbab738113d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d98335d26fff7c7a606f6cbc7fc5bf7bb1c2172b83800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0047da70cccb1abf8a0e2a7bc088d774a4845ba14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002533b9b4b9a958d2b082fb07aacfc4341dcc193c760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac8cf81e0641e6fd3a8c206b1de6acf2956de21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b6d7101f086a59aebefb607dd2977cd55c99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb9626bfd8385e689ab8eb216d523045476f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e2288b30092637c82400011332550a3c482e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d76c7bdc2f9267c9b2005846221434f63a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f54907f1f8d25421e2fc8bcfb25f6d9bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039319593f23abd5fbc76c44587dbe200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049808c4826eebddf7da46c253defed760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221c837c73d5fd6a3f9c2bf08216160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd97d76ea6890db6b12eeb3dbb1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b294ccaafb3beb1a0b0236ac1e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b277e2779c465182d7d7c8560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017682497cb66ca15d68baeac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062008d042cc87948a8429c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165b03fd8b7655159cbf 0x127b0c0b11dca6a5a4fd7d13bceae4ec130693eb45882b32d4e6bea8a1281303643fb8d6f4d12a20396353da7211b8c57f7c0c5ce2 0x88a86c598fad727945f13daf0718202c4893da91c55ed09aeb78f35c048e58f2910521c843e85528bc1df2af48e2c0a086cc0381b
]

private theorem bx_LHA_3_hne :
    (bsSlice 12 4 raw_sep_bH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LHA_3_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 12 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_3_r0) = true := by decide +kernel

private theorem bx_LHA_3_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_3_r1) = true := by decide +kernel

private theorem bx_LHA_3_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 2) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_3_r2) = true := by decide +kernel

private theorem bx_LHA_3_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((12 + 2) + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_3_r3) = true := by decide +kernel

private theorem bx_LHA_3_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 12 4 raw_sep_bH_cH_2a_uvs) bx_LHA_3_pms = true := by decide +kernel

private theorem bx_LHA_3_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 6184269743718708 = true := by decide +kernel

private theorem bx_LHA_3_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 1090372956687755 = true := by decide +kernel

private theorem bx_LHA_3_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 842950112348 = true := by decide +kernel

private theorem bx_LHA_3_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 38371450890 = true := by decide +kernel

private theorem bx_LHA_3_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 6318178471 = true := by decide +kernel

private theorem bx_LHA_3_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 594170458 = true := by decide +kernel

private theorem bx_LHA_3_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 51382002 = true := by decide +kernel

private theorem bx_LHA_3_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 962395 = true := by decide +kernel

private theorem bx_LHA_3_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 806 = true := by decide +kernel

private theorem bx_LHA_3_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3.1 301 = true := by decide +kernel

private theorem bx_LHA_3_hj :
    bsCheckConv80JoinFast bx_LHA_3_pms ((bx_LHA_3_r0 ++ bx_LHA_3_r1) ++ (bx_LHA_3_r2 ++ bx_LHA_3_r3)) st_LHA_bxc3 (6184269743718708 + 1090372956687755) (842950112348 + 38371450890) (6318178471 + 594170458) (51382002 + 962395) (806 + 301) = true := by decide +kernel

theorem cert_LHA_bxc3 :
    bTube2DEq (fStageBCxChunk false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc3 = true :=
  cert_fStageBCxChunk_v10 false 12 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs lit_pURev_bpL_cH_2a
    bx_LHA_3_r0 bx_LHA_3_r1 bx_LHA_3_r2 bx_LHA_3_r3 bx_LHA_3_pms st_LHA_bxc3 6184269743718708 1090372956687755 842950112348 38371450890 6318178471 594170458 51382002 962395 806 301
    eq_pURev_bpL_cH_2a bx_LHA_3_hne bx_LHA_3_hp0 bx_LHA_3_hp1 bx_LHA_3_hp2 bx_LHA_3_hp3 bx_LHA_3_hpm bx_LHA_3_hs0 bx_LHA_3_hs1 bx_LHA_3_hs2 bx_LHA_3_hs3 bx_LHA_3_hs4 bx_LHA_3_hs5 bx_LHA_3_hs6 bx_LHA_3_hs7 bx_LHA_3_hs8 bx_LHA_3_hs9 bx_LHA_3_hj

end TruthMines.UnconditionalPrimeGaps
