import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l2a_c7_fst_p0 : List (List Int) := [
  [
    Int.ofNat 208430554825, Int.ofNat 12027878573, Int.negSucc 538066483784, Int.ofNat 224304030464, Int.ofNat 446927842609, Int.negSucc 489053816091, Int.negSucc 11221525213, Int.ofNat 297470179920,
    Int.negSucc 169766961666, Int.negSucc 20923902296, Int.ofNat 63945818311, Int.negSucc 27459877262, Int.ofNat 1376582849, Int.ofNat 3237076927, Int.negSucc 1565569310, Int.ofNat 392981303,
    Int.negSucc 60000299, Int.ofNat 5471100, Int.negSucc 285536, Int.negSucc 158135, Int.negSucc 209543, Int.negSucc 98284, Int.ofNat 60594, Int.ofNat 140001,
    Int.ofNat 192191, Int.negSucc 27090, Int.negSucc 252110, Int.negSucc 23934, Int.ofNat 137467, Int.negSucc 35186, Int.negSucc 13474, Int.ofNat 127749,
    Int.negSucc 4463, Int.negSucc 99317, Int.ofNat 37575, Int.negSucc 41724, Int.negSucc 391081, Int.negSucc 152287, Int.ofNat 1074855, Int.ofNat 1488986,
    Int.negSucc 838888, Int.negSucc 3618335, Int.negSucc 2590887, Int.ofNat 6874329, Int.negSucc 35788184, Int.ofNat 268671122, Int.negSucc 1095200213, Int.ofNat 3004812339,
    Int.negSucc 4859911762, Int.ofNat 1437157292, Int.ofNat 12872172767, Int.negSucc 34374148112, Int.ofNat 49999373719, Int.negSucc 51815647853, Int.ofNat 45227109246, Int.negSucc 39420774499
],
  [
    Int.ofNat 250029328452, Int.ofNat 91879429208, Int.negSucc 714761226232, Int.ofNat 129176965886, Int.ofNat 715656606993, Int.negSucc 539875810990, Int.negSucc 185470862642, Int.ofNat 418026224619,
    Int.negSucc 144322192767, Int.negSucc 84016937029, Int.ofNat 88378005338, Int.negSucc 22873492941, Int.negSucc 6793078461, Int.ofNat 7089953227, Int.negSucc 2633345138, Int.ofNat 586612760,
    Int.negSucc 82951014, Int.ofNat 7062912, Int.negSucc 299213, Int.negSucc 85880, Int.negSucc 132457, Int.negSucc 77407, Int.ofNat 20791, Int.ofNat 75571,
    Int.ofNat 133452, Int.ofNat 9237, Int.negSucc 156666, Int.negSucc 31296, Int.ofNat 75853, Int.negSucc 19443, Int.ofNat 9961, Int.ofNat 86795,
    Int.negSucc 24687, Int.negSucc 64411, Int.ofNat 41565, Int.negSucc 71823, Int.negSucc 313964, Int.ofNat 28074, Int.ofNat 974486, Int.ofNat 928503,
    Int.negSucc 1120974, Int.negSucc 2891954, Int.negSucc 1694602, Int.ofNat 8249026, Int.negSucc 51099913, Int.ofNat 371509563, Int.negSucc 1597930793, Int.ofNat 4717269359,
    Int.negSucc 8953627723, Int.ofNat 7936492176, Int.ofNat 7115803835, Int.negSucc 34478307593, Int.ofNat 58330394079, Int.negSucc 66068791731, Int.ofNat 61905827354, Int.negSucc 56756815954
],
  [
    Int.ofNat 245850720092, Int.ofNat 281966628899, Int.negSucc 874289072995, Int.negSucc 219095478554, Int.ofNat 1147875275738, Int.negSucc 415104534238, Int.negSucc 607943082201, Int.ofNat 562422806944,
    Int.ofNat 4871681137, Int.negSucc 228380304851, Int.ofNat 115773464701, Int.ofNat 2415334651, Int.negSucc 27571970225, Int.ofNat 14905498023, Int.negSucc 4458079106, Int.ofNat 861826745,
    Int.negSucc 108720083, Int.ofNat 8181646, Int.negSucc 187057, Int.ofNat 172406, Int.ofNat 163944, Int.ofNat 24070, Int.negSucc 107953, Int.negSucc 154228,
    Int.negSucc 109007, Int.ofNat 112342, Int.ofNat 206581, Int.negSucc 37169, Int.negSucc 145736, Int.ofNat 37205, Int.ofNat 74432, Int.negSucc 79061,
    Int.negSucc 72104, Int.ofNat 72067, Int.ofNat 32190, Int.negSucc 124487, Int.ofNat 75189, Int.ofNat 549040, Int.ofNat 179125, Int.negSucc 1208954,
    Int.negSucc 1385921, Int.ofNat 740211, Int.ofNat 1830577, Int.ofNat 8117874, Int.negSucc 70457173, Int.ofNat 487068743, Int.negSucc 2274243895, Int.ofNat 7391512803,
    Int.negSucc 16532557325, Int.ofNat 23174308292, Int.negSucc 13601141515, Int.negSucc 17186308114, Int.ofNat 53278445970, Int.negSucc 74642680266, Int.ofNat 79803769620, Int.negSucc 79234193301
],
  [
    Int.ofNat 272734965510, Int.ofNat 336475484636, Int.negSucc 991080023601, Int.negSucc 285816822311, Int.ofNat 1328276595513, Int.negSucc 446196097561, Int.negSucc 727002844086, Int.ofNat 642628383157,
    Int.ofNat 23539524776, Int.negSucc 271363913109, Int.ofNat 132000750134, Int.ofNat 5756697132, Int.negSucc 33168306722, Int.ofNat 17515704276, Int.negSucc 5176464558, Int.ofNat 991283499,
    Int.negSucc 123963918, Int.ofNat 9229130, Int.negSucc 194273, Int.ofNat 222994, Int.ofNat 218219, Int.ofNat 39080, Int.negSucc 135621, Int.negSucc 199330,
    Int.negSucc 150608, Int.ofNat 137384, Int.ofNat 273727, Int.negSucc 42023, Int.negSucc 188893, Int.ofNat 48232, Int.ofNat 90557, Int.negSucc 108019,
    Int.negSucc 85898, Int.ofNat 96677, Int.ofNat 34638, Int.negSucc 144755, Int.ofNat 130843, Int.ofNat 673503, Int.ofNat 102457, Int.negSucc 1603325,
    Int.negSucc 1572524, Int.ofNat 1263942, Int.ofNat 2462796, Int.ofNat 9006407, Int.negSucc 80658931, Int.ofNat 555375255, Int.negSucc 2609795759, Int.ofNat 8539935949,
    Int.negSucc 19295299676, Int.ofNat 27607505101, Int.negSucc 17633367903, Int.negSucc 17000404607, Int.ofNat 58600813719, Int.negSucc 84000738339, Int.ofNat 90869607141, Int.negSucc 90792910481
],
  [
    Int.ofNat 307959788823, Int.ofNat 197484259313, Int.negSucc 955818381202, Int.ofNat 6811448456, Int.ofNat 1076915825524, Int.negSucc 614031037856, Int.negSucc 415701445749, Int.ofNat 581491371184,
    Int.negSucc 113174654465, Int.negSucc 167623083761, Int.ofNat 121559036149, Int.negSucc 17213903880, Int.negSucc 17559974922, Int.ofNat 12223751331, Int.negSucc 4065752204, Int.ofNat 847939854,
    Int.negSucc 114119095, Int.ofNat 9243550, Int.negSucc 321390, Int.ofNat 7239, Int.negSucc 33700, Int.negSucc 51259, Int.negSucc 30887, Int.negSucc 7478,
    Int.ofNat 58668, Int.ofNat 56813, Int.negSucc 34282, Int.negSucc 41361, Int.negSucc 3516, Int.ofNat 834, Int.ofNat 40711, Int.ofNat 34564,
    Int.negSucc 51452, Int.negSucc 19755, Int.ofNat 47376, Int.negSucc 112165, Int.negSucc 217783, Int.ofNat 264018, Int.ofNat 857465, Int.ofNat 209947,
    Int.negSucc 1505522, Int.negSucc 1985064, Int.negSucc 548562, Int.ofNat 10163234, Int.negSucc 71832749, Int.ofNat 511166090, Int.negSucc 2277501430, Int.ofNat 7021631997,
    Int.negSucc 14428820018, Int.ofNat 16538564017, Int.negSucc 298939256, Int.negSucc 35111554385, Int.ofNat 70051248879, Int.negSucc 85635069210, Int.ofNat 84579677422, Int.negSucc 80214822758
],
  [
    Int.ofNat 303418150802, Int.ofNat 42567682364, Int.negSucc 805701768284, Int.ofNat 281264589617, Int.ofNat 708690252888, Int.negSucc 696792868127, Int.negSucc 71987213369, Int.ofNat 452831830506,
    Int.negSucc 227939922419, Int.negSucc 49521415779, Int.ofNat 96863337196, Int.negSucc 36717094349, Int.negSucc 728156774, Int.ofNat 5749830883, Int.negSucc 2523417001, Int.ofNat 609345365,
    Int.negSucc 90895193, Int.ofNat 8126164, Int.negSucc 401651, Int.negSucc 196614, Int.negSucc 266567, Int.negSucc 129974, Int.ofNat 71418, Int.ofNat 173918,
    Int.ofNat 248364, Int.negSucc 25933, Int.negSucc 319845, Int.negSucc 35678, Int.ofNat 171304, Int.negSucc 43856, Int.negSucc 11162, Int.ofNat 164469,
    Int.negSucc 12752, Int.negSucc 126872, Int.ofNat 53564, Int.negSucc 67783, Int.negSucc 519104, Int.negSucc 153501, Int.ofNat 1462818, Int.ofNat 1890074,
    Int.negSucc 1258290, Int.negSucc 4798655, Int.negSucc 3314345, Int.ofNat 10008030, Int.negSucc 54740867, Int.ofNat 407035534, Int.negSucc 1686246600, Int.ofNat 4734207182,
    Int.negSucc 8085367671, Int.ofNat 4102092963, Int.ofNat 16044791166, Int.negSucc 47853492028, Int.ofNat 72252317981, Int.negSucc 76695071552, Int.ofNat 68314154468, Int.negSucc 60449307966
],
  [
    Int.ofNat 253225501441, Int.ofNat 71621935296, Int.negSucc 704719762214, Int.ofNat 169539264092, Int.ofNat 675125864460, Int.negSucc 559723028319, Int.negSucc 140243768336, Int.ofNat 406438551282,
    Int.negSucc 162583882729, Int.negSucc 68787604834, Int.ofNat 86278522228, Int.negSucc 25951557881, Int.negSucc 4543207033, Int.ofNat 6293204847, Int.negSucc 2457998431, Int.ofNat 562233792,
    Int.negSucc 80974204, Int.ofNat 7014872, Int.negSucc 315023, Int.negSucc 115706, Int.negSucc 167054, Int.negSucc 89601, Int.ofNat 35417, Int.ofNat 102098,
    Int.ofNat 162026, Int.negSucc 2193, Int.negSucc 199003, Int.negSucc 30981, Int.ofNat 101464, Int.negSucc 25991, Int.ofNat 2859, Int.ofNat 106293,
    Int.negSucc 19653, Int.negSucc 80378, Int.ofNat 43068, Int.negSucc 66716, Int.negSucc 360915, Int.negSucc 29885, Int.ofNat 1074079, Int.ofNat 1177701,
    Int.negSucc 1103575, Int.negSucc 3329756, Int.negSucc 2107369, Int.ofNat 8353725, Int.negSucc 49492608, Int.ofNat 362639521, Int.negSucc 1539728489, Int.ofNat 4469653360,
    Int.negSucc 8203683646, Int.ofNat 6318840456, Int.ofNat 9510548269, Int.negSucc 36788623705, Int.ofNat 59532045496, Int.negSucc 65830920948, Int.ofNat 60579675091, Int.negSucc 54862281431
],
  [
    Int.ofNat 202562111165, Int.ofNat 259404835005, Int.negSucc 744584898496, Int.negSucc 229441210106, Int.ofNat 1008546044580, Int.negSucc 325653117898, Int.negSucc 561053251912, Int.ofNat 484791251855,
    Int.ofNat 24761600259, Int.negSucc 208772154675, Int.ofNat 99469584783, Int.ofNat 5510606819, Int.negSucc 25670342143, Int.ofNat 13402466274, Int.negSucc 3937262834, Int.ofNat 750366475,
    Int.negSucc 93415428, Int.ofNat 6915867, Int.negSucc 138974, Int.ofNat 178356, Int.ofNat 176661, Int.ofNat 33993, Int.negSucc 107094, Int.negSucc 159376,
    Int.negSucc 123770, Int.ofNat 107156, Int.ofNat 221182, Int.negSucc 31528, Int.negSucc 151217, Int.ofNat 38615, Int.ofNat 70462, Int.negSucc 88379,
    Int.negSucc 66169, Int.ofNat 78517, Int.ofNat 25295, Int.negSucc 110181, Int.ofNat 116215, Int.ofNat 526072, Int.ofNat 37463, Int.negSucc 1296023,
    Int.negSucc 1181991, Int.ofNat 1116454, Int.ofNat 2002537, Int.ofNat 6689452, Int.negSucc 60908174, Int.ofNat 418519219, Int.negSucc 1973174386, Int.ofNat 6479188471,
    Int.negSucc 14713995067, Int.ofNat 21266473186, Int.negSucc 14117838926, Int.negSucc 11797412089, Int.ofNat 43321046542, Int.negSucc 62867835543, Int.ofNat 68428303155, Int.negSucc 68594158324
]
]

private def cd_LL_l2a_c7_fst_p1 : List (List Int) := [
  [
    Int.ofNat 183957028134, Int.ofNat 378567735841, Int.negSucc 804149072618, Int.negSucc 466637331524, Int.ofNat 1247358817952, Int.negSucc 209370636201, Int.negSucc 827083023591, Int.ofNat 553225665614,
    Int.ofNat 132015953749, Int.negSucc 298368421585, Int.ofNat 111878070462, Int.ofNat 23589740297, Int.negSucc 38902480911, Int.ofNat 18091844824, Int.negSucc 4970086924, Int.ofNat 894126516,
    Int.negSucc 105098688, Int.ofNat 7203533, Int.negSucc 46250, Int.ofNat 353637, Int.ofNat 379958, Int.ofNat 105627, Int.negSucc 193067, Int.negSucc 315273,
    Int.negSucc 291661, Int.ofNat 174366, Int.ofNat 469968, Int.negSucc 33404, Int.negSucc 301732, Int.ofNat 77097, Int.ofNat 112222, Int.negSucc 202942,
    Int.negSucc 95782, Int.ofNat 172343, Int.ofNat 16494, Int.negSucc 140255, Int.ofNat 392012, Int.ofNat 866848, Int.negSucc 547323, Int.negSucc 2760378,
    Int.negSucc 1285110, Int.ofNat 3688166, Int.ofNat 4427963, Int.ofNat 6080040, Int.negSucc 70395483, Int.ofNat 470942060, Int.negSucc 2316533243, Int.ofNat 7938432227,
    Int.negSucc 19129590600, Int.ofNat 30782609600, Int.negSucc 28191381020, Int.ofNat 1759485280, Int.ofNat 36299726204, Int.negSucc 64315272724, Int.ofNat 76270713105, Int.negSucc 79774297446
],
  [
    Int.ofNat 171387233241, Int.ofNat 273967295408, Int.negSucc 678747530958, Int.negSucc 292542749485, Int.ofNat 979624888529, Int.negSucc 242622476879, Int.negSucc 595711772924, Int.ofNat 453224384037,
    Int.ofNat 62686366455, Int.negSucc 218088748882, Int.ofNat 92370473182, Int.ofNat 11744384918, Int.negSucc 27660110148, Int.ofNat 13595735544, Int.negSucc 3862661559, Int.ofNat 715924293,
    Int.negSucc 86759834, Int.ofNat 6203157, Int.negSucc 87117, Int.ofNat 223939, Int.ofNat 233121, Int.ofNat 57247, Int.negSucc 127120, Int.negSucc 199830,
    Int.negSucc 173028, Int.ofNat 120025, Int.ofNat 289682, Int.negSucc 28494, Int.negSucc 190590, Int.ofNat 48687, Int.ofNat 77996, Int.negSucc 121524,
    Int.negSucc 69585, Int.ofNat 104933, Int.ofNat 18934, Int.negSucc 108540, Int.ofNat 207489, Int.ofNat 593372, Int.negSucc 189822, Int.negSucc 1699910,
    Int.negSucc 1080741, Int.ofNat 1963648, Int.ofNat 2688630, Int.ofNat 5661834, Int.negSucc 57281062, Int.ofNat 388731192, Int.negSucc 1869392058, Int.ofNat 6264828170,
    Int.negSucc 14646993879, Int.ofNat 22363905018, Int.negSucc 17801861073, Int.negSucc 5228828014, Int.ofNat 35494541143, Int.negSucc 55944138104, Int.ofNat 63280233043, Int.negSucc 64698201259
],
  [
    Int.ofNat 114916192420, Int.ofNat 54285716521, Int.negSucc 339301142107, Int.ofNat 37593611878, Int.ofNat 356871361801, Int.negSucc 240849858868, Int.negSucc 112021474835, Int.ofNat 201654421699,
    Int.negSucc 57096504933, Int.negSucc 47786810950, Int.ofNat 42436151085, Int.negSucc 8945781014, Int.negSucc 4436727137, Int.ofNat 3757830253, Int.negSucc 1327895659, Int.ofNat 287546952,
    Int.negSucc 39833807, Int.ofNat 3324009, Int.negSucc 130779, Int.negSucc 23310, Int.negSucc 42368, Int.negSucc 29273, Int.ofNat 1477, Int.ofNat 20354,
    Int.ofNat 46220, Int.ofNat 10742, Int.negSucc 49314, Int.negSucc 14786, Int.ofNat 21000, Int.negSucc 5392, Int.ofNat 8645, Int.ofNat 29547,
    Int.negSucc 14355, Int.negSucc 21084, Int.ofNat 18557, Int.negSucc 36399, Int.negSucc 120145, Int.ofNat 45712, Int.ofNat 398865, Int.ofNat 293237,
    Int.negSucc 533061, Int.negSucc 1103678, Int.negSucc 558834, Int.ofNat 3791764, Int.negSucc 24757771, Int.ofNat 178411490, Int.negSucc 778660370, Int.ofNat 2341332474,
    Int.negSucc 4601467157, Int.ofNat 4614809454, Int.ofNat 1974469676, Int.negSucc 14794844555, Int.ofNat 26552750069, Int.negSucc 30974878809, Int.ofNat 29643828635, Int.negSucc 27560011482
],
  [
    Int.ofNat 6874883502, Int.negSucc 40591229268, Int.ofNat 18930392690, Int.ofNat 81431887382, Int.negSucc 80268075296, Int.negSucc 40889516293, Int.ofNat 90659375238, Int.negSucc 22568902883,
    Int.negSucc 36996137548, Int.ofNat 30489402635, Int.negSucc 4066608455, Int.negSucc 6233231178, Int.ofNat 4514278296, Int.negSucc 1590312276, Int.ofNat 348084044, Int.negSucc 48002963,
    Int.ofNat 3829463, Int.negSucc 84085, Int.negSucc 32338, Int.negSucc 60156, Int.negSucc 69838, Int.negSucc 24671, Int.ofNat 29462, Int.ofNat 53501,
    Int.ofNat 57724, Int.negSucc 22980, Int.negSucc 85453, Int.ofNat 578, Int.ofNat 51660, Int.negSucc 13208, Int.negSucc 14270, Int.ofNat 39380,
    Int.ofNat 10083, Int.negSucc 32238, Int.ofNat 3096, Int.ofNat 10145, Int.negSucc 95016, Int.negSucc 116557, Int.ofNat 202096, Int.ofNat 502994,
    Int.ofNat 33009, Int.negSucc 885926, Int.negSucc 833433, Int.ofNat 225308, Int.ofNat 3142735, Int.negSucc 17184226, Int.ofNat 114250983, Int.negSucc 489770998,
    Int.ofNat 1492835038, Int.negSucc 3240325325, Int.ofNat 4830477831, Int.negSucc 4709291619, Int.ofNat 2521271003, Int.ofNat 361040179, Int.negSucc 2557883188, Int.ofNat 3710530702
],
  [
    Int.negSucc 106031079069, Int.ofNat 62981187315, Int.ofNat 211886822932, Int.negSucc 238916020607, Int.negSucc 67184743345, Int.ofNat 290526845015, Int.negSucc 147754377483, Int.negSucc 96737340046,
    Int.ofNat 139292581646, Int.negSucc 41920097662, Int.negSucc 22118463400, Int.ofNat 22950564786, Int.negSucc 8234173062, Int.ofNat 1214305212, Int.ofNat 122547234, Int.negSucc 97135703,
    Int.ofNat 20730520, Int.negSucc 2337227, Int.ofNat 183896, Int.ofNat 173067, Int.ofNat 212682, Int.ofNat 86124, Int.negSucc 77125, Int.negSucc 153632,
    Int.negSucc 184397, Int.ofNat 51016, Int.ofNat 258296, Int.ofNat 9869, Int.negSucc 149380, Int.ofNat 38210, Int.ofNat 30162, Int.negSucc 124273,
    Int.negSucc 14976, Int.ofNat 99350, Int.negSucc 22245, Int.ofNat 1802, Int.ofNat 337385, Int.ofNat 265501, Int.negSucc 827729, Int.negSucc 1522645,
    Int.ofNat 324455, Int.ofNat 3133034, Int.ofNat 2578995, Int.negSucc 3494633, Int.ofNat 10917609, Int.negSucc 92766137, Int.ofNat 303630024, Int.negSucc 535811720,
    Int.negSucc 314657231, Int.ofNat 4811547505, Int.negSucc 13975953940, Int.ofNat 23514310781, Int.negSucc 26905489898, Int.ofNat 22869283567, Int.negSucc 16180414354, Int.ofNat 11606332100
],
  [
    Int.negSucc 183555024336, Int.ofNat 174719485854, Int.ofNat 308023928419, Int.negSucc 532248806860, Int.ofNat 35962161840, Int.ofNat 542623362591, Int.negSucc 401673941894, Int.negSucc 115570822269,
    Int.ofNat 291453622753, Int.negSucc 122540126277, Int.negSucc 28392491004, Int.ofNat 48268915814, Int.negSucc 21416646937, Int.ofNat 4821995835, Int.negSucc 428475378, Int.negSucc 70449192,
    Int.ofNat 26578396, Int.negSucc 3622100, Int.ofNat 355085, Int.ofNat 387656, Int.ofNat 469034, Int.ofNat 183438, Int.negSucc 177530, Int.negSucc 344304,
    Int.negSucc 401572, Int.ofNat 123715, Int.ofNat 570774, Int.ofNat 14893, Int.negSucc 334127, Int.ofNat 85455, Int.ofNat 74373, Int.negSucc 271495,
    Int.negSucc 42323, Int.ofNat 218407, Int.negSucc 41485, Int.negSucc 15345, Int.ofNat 715669, Int.ofNat 638374, Int.negSucc 1699992, Int.negSucc 3363338,
    Int.ofNat 464431, Int.ofNat 6652303, Int.ofNat 5663366, Int.negSucc 6047412, Int.ofNat 11971344, Int.negSucc 118848325, Int.ofNat 284626081, Int.ofNat 16213932,
    Int.negSucc 3194139498, Int.ofNat 13598610562, Int.negSucc 31255571801, Int.ofNat 46436969908, Int.negSucc 47974934535, Int.ofNat 36272286954, Int.negSucc 21520374223, Int.ofNat 12061608857
],
  [
    Int.negSucc 230104512351, Int.ofNat 77981928959, Int.ofNat 512353775817, Int.negSucc 412465599863, Int.negSucc 281861508323, Int.ofNat 595034206282, Int.negSucc 190290687705, Int.negSucc 256306806692,
    Int.ofNat 257325472234, Int.negSucc 46322231995, Int.negSucc 56844769430, Int.ofNat 42177108084, Int.negSucc 11469768060, Int.ofNat 204904277, Int.ofNat 838376033, Int.negSucc 298106021,
    Int.ofNat 53306736, Int.negSucc 5451006, Int.ofNat 366261, Int.ofNat 296906, Int.ofNat 371440, Int.ofNat 156217, Int.negSucc 128044, Int.negSucc 263401,
    Int.negSucc 326586, Int.ofNat 79085, Int.ofNat 450076, Int.ofNat 23377, Int.negSucc 256691, Int.ofNat 65669, Int.ofNat 45658, Int.negSucc 219333,
    Int.negSucc 17851, Int.ofNat 174130, Int.negSucc 45616, Int.ofNat 20410, Int.ofNat 614584, Int.ofNat 416457, Int.negSucc 1557661, Int.negSucc 2654398,
    Int.ofNat 791018, Int.ofNat 5701398, Int.ofNat 4525687, Int.negSucc 7585972, Int.ofNat 29884033, Int.negSucc 238617124, Int.ofNat 874272867, Int.negSucc 2006114360,
    Int.ofNat 1684538068, Int.ofNat 5733594246, Int.negSucc 24020536295, Int.ofNat 45909504464, Int.negSucc 57140357002, Int.ofNat 52594586375, Int.negSucc 40913472129, Int.ofNat 32363378667
],
  [
    Int.negSucc 292371506195, Int.negSucc 205867558084, Int.ofNat 923883747240, Int.ofNat 26730899788, Int.negSucc 1065008132271, Int.ofNat 571848010166, Int.ofNat 435478335621, Int.negSucc 566577410872,
    Int.ofNat 93367368822, Int.ofNat 173119677263, Int.negSucc 118175281417, Int.ofNat 13953653746, Int.ofNat 18675027158, Int.negSucc 12366005431, Int.ofNat 4039193300, Int.negSucc 832356450,
    Int.ofNat 110947240, Int.negSucc 8894286, Int.ofNat 294844, Int.negSucc 31509, Int.ofNat 3777, Int.ofNat 39055, Int.ofNat 41639, Int.ofNat 29020,
    Int.negSucc 32656, Int.negSucc 63841, Int.negSucc 2042, Int.ofNat 39881, Int.ofNat 24470, Int.negSucc 6194, Int.negSucc 44850, Int.negSucc 17045,
    Int.ofNat 53436, Int.ofNat 5768, Int.negSucc 44146, Int.ofNat 111654, Int.ofNat 169937, Int.negSucc 300668, Int.negSucc 739337, Int.ofNat 4206,
    Int.ofNat 1456525, Int.ofNat 1540840, Int.ofNat 185393, Int.negSucc 9649436, Int.ofNat 70135293, Int.negSucc 496971337, Int.ofNat 2229649240, Int.negSucc 6930274015,
    Int.ofNat 14439750569, Int.negSucc 17175677214, Int.ofNat 2259471864, Int.ofNat 31730982471, Int.negSucc 66114344357, Int.ofNat 82228674081, Int.negSucc 82114349725, Int.ofNat 78401418756
]
]

private def cd_LL_l2a_c7_fst_p2 : List (List Int) := [
  [
    Int.negSucc 335089761172, Int.negSucc 399816468542, Int.ofNat 1205510465562, Int.ofNat 326621930953, Int.negSucc 1600463833305, Int.ofNat 556415878876, Int.ofNat 863041493391, Int.negSucc 778817569164,
    Int.negSucc 18514007405, Int.ofNat 323069864726, Int.negSucc 160132640413, Int.negSucc 5306883483, Int.ofNat 39270164105, Int.negSucc 20957732673, Int.ofNat 6227448349, Int.negSucc 1197709795,
    Int.ofNat 150380113, Int.negSucc 11251475, Int.ofNat 246287, Int.negSucc 255765, Int.negSucc 247251, Int.negSucc 40911, Int.ofNat 157524, Int.ofNat 228698,
    Int.ofNat 168008, Int.negSucc 161473, Int.negSucc 310739, Int.ofNat 51178, Int.ofNat 216458, Int.negSucc 55266, Int.negSucc 106678, Int.ofNat 121059,
    Int.ofNat 102146, Int.negSucc 109180, Int.negSucc 43173, Int.ofNat 174031, Int.negSucc 133538, Int.negSucc 790513, Int.negSucc 181121, Int.ofNat 1819437,
    Int.ofNat 1911932, Int.negSucc 1298809, Int.negSucc 2777921, Int.negSucc 11065047, Int.ofNat 97666762, Int.negSucc 673715736, Int.ofNat 3156621361, Int.negSucc 10297200480,
    Int.ofNat 23158761440, Int.negSucc 32829533766, Int.ofNat 20204380150, Int.ofNat 22072372298, Int.negSucc 72287668631, Int.ofNat 102519436895, Int.negSucc 110302547726, Int.ofNat 109889720850
],
  [
    Int.negSucc 365123403978, Int.negSucc 356791734425, Int.ofNat 1242991233335, Int.ofNat 213458250722, Int.negSucc 1561115359393, Int.ofNat 653921460892, Int.ofNat 765256377682, Int.negSucc 786322377773,
    Int.ofNat 40232710468, Int.ofNat 292037537460, Int.negSucc 162603036322, Int.ofNat 4467423625, Int.ofNat 34191902569, Int.negSucc 19571000948, Int.ofNat 6016549945, Int.negSucc 1187763711,
    Int.ofNat 152683048, Int.negSucc 11750952, Int.ofNat 312460, Int.negSucc 172985, Int.negSucc 148342, Int.negSucc 3349, Int.ofNat 118803, Int.ofNat 155145,
    Int.ofNat 84203, Int.negSucc 133451, Int.negSucc 190178, Int.ofNat 53133, Int.ofNat 145189, Int.negSucc 37040, Int.negSucc 89639, Int.ofNat 64250,
    Int.ofNat 91617, Int.negSucc 63243, Int.negSucc 50614, Int.ofNat 167462, Int.ofNat 12484, Int.negSucc 646776, Int.negSucc 517972, Int.ofNat 1109255,
    Int.ofNat 1966551, Int.ofNat 59658, Int.negSucc 1587817, Int.negSucc 12054031, Int.ofNat 98102828, Int.negSucc 683987984, Int.ofNat 3150227323, Int.negSucc 10087131527,
    Int.ofNat 22053862768, Int.negSucc 29446497825, Int.ofNat 13538433754, Int.ofNat 30929843150, Int.negSucc 80444591359, Int.ofNat 107725240276, Int.negSucc 112397384591, Int.ofNat 110098365845
],
  [
    Int.negSucc 187552964783, Int.negSucc 88754726920, Int.ofNat 553907669026, Int.negSucc 61074483932, Int.negSucc 582805534339, Int.ofNat 392993248406, Int.ofNat 183174636361, Int.negSucc 329240217699,
    Int.ofNat 93066964531, Int.ofNat 78110670537, Int.negSucc 69282875406, Int.ofNat 14580017504, Int.ofNat 7258105429, Int.negSucc 6139549784, Int.ofNat 2168758005, Int.negSucc 469532785,
    Int.ofNat 65034234, Int.negSucc 5426070, Int.ofNat 213356, Int.ofNat 37835, Int.ofNat 68910, Int.ofNat 47695, Int.negSucc 2306, Int.negSucc 33033,
    Int.negSucc 75241, Int.negSucc 17617, Int.ofNat 80192, Int.ofNat 24138, Int.negSucc 34095, Int.ofNat 8755, Int.negSucc 14162, Int.negSucc 48090,
    Int.ofNat 23468, Int.ofNat 34301, Int.negSucc 30281, Int.ofNat 59451, Int.ofNat 195776, Int.negSucc 75030, Int.negSucc 650348, Int.negSucc 476862,
    Int.ofNat 870231, Int.ofNat 1798381, Int.ofNat 909221, Int.negSucc 6188486, Int.ofNat 40423217, Int.negSucc 291281700, Int.ofNat 1271411442, Int.negSucc 3823491959,
    Int.ofNat 7516269610, Int.negSucc 7544260127, Int.negSucc 3205750516, Int.ofNat 24132846030, Int.negSucc 43333022667, Int.ofNat 50561497907, Int.negSucc 48396637419, Int.ofNat 44999325470
],
  [
    Int.negSucc 128197223723, Int.negSucc 37686063011, Int.ofNat 358046326441, Int.negSucc 83253083838, Int.negSucc 345094945285, Int.ofNat 282501853699, Int.ofNat 74168492427, Int.negSucc 206889720842,
    Int.ofNat 81216223301, Int.ofNat 35909695546, Int.negSucc 43894122704, Int.ofNat 12952691921, Int.ofNat 2455609415, Int.negSucc 3245061924, Int.ofNat 1258295169, Int.negSucc 286757308,
    Int.ofNat 41195987, Int.negSucc 3560539, Int.ofNat 158685, Int.ofNat 56664, Int.ofNat 82381, Int.ofNat 44615, Int.negSucc 16974, Int.negSucc 49986,
    Int.negSucc 80238, Int.ofNat 341, Int.ofNat 98061, Int.ofNat 15732, Int.negSucc 49726, Int.ofNat 12739, Int.negSucc 1929, Int.negSucc 52587,
    Int.ofNat 10305, Int.ofNat 39684, Int.negSucc 21738, Int.ofNat 34177, Int.ofNat 179857, Int.ofNat 11247, Int.negSucc 537958, Int.negSucc 580418,
    Int.ofNat 560805, Int.ofNat 1659025, Int.ofNat 1040831, Int.negSucc 4229183, Int.ofNat 25206493, Int.negSucc 184495617, Int.ofNat 784733700, Int.negSucc 2283295223,
    Int.ofNat 4210725448, Int.negSucc 3313416462, Int.negSucc 4661397137, Int.ofNat 18500027842, Int.negSucc 30108163691, Int.ofNat 33399444245, Int.negSucc 30809878193, Int.ofNat 27948867301
],
  [
    Int.ofNat 311595284697, Int.ofNat 59828291870, Int.negSucc 841834526020, Int.ofNat 259740258977, Int.ofNat 765140165709, Int.negSucc 705838257438, Int.negSucc 109713286228, Int.ofNat 477765336608,
    Int.negSucc 221740137711, Int.negSucc 63113497361, Int.ofNat 101901673035, Int.negSucc 35612248743, Int.negSucc 2504608265, Int.ofNat 6571956052, Int.negSucc 2748564433, Int.ofNat 649734175,
    Int.negSucc 95628299, Int.ofNat 8449164, Int.negSucc 403465, Int.negSucc 180314, Int.negSucc 249013, Int.negSucc 125052, Int.ofNat 62546, Int.ofNat 159388,
    Int.ofNat 234856, Int.negSucc 17949, Int.negSucc 298140, Int.negSucc 37178, Int.ofNat 157394, Int.negSucc 40301, Int.negSucc 6027, Int.ofNat 155077,
    Int.negSucc 17118, Int.negSucc 118905, Int.ofNat 54277, Int.negSucc 74139, Int.negSucc 500811, Int.negSucc 113791, Int.ofNat 1436729, Int.ofNat 1762580,
    Int.negSucc 1316055, Int.negSucc 4626618, Int.negSucc 3109618, Int.ofNat 10278311, Int.negSucc 57915686, Int.ofNat 428244541, Int.negSucc 1790807311, Int.ofNat 5093298735,
    Int.negSucc 8953157975, Int.ofNat 5505134286, Int.ofNat 14745127157, Int.negSucc 47737528715, Int.ofNat 73856680999, Int.negSucc 79575828207, Int.ofNat 71747247143, Int.negSucc 64048287719
],
  [
    Int.ofNat 831972076, Int.negSucc 263557146829, Int.ofNat 233738876573, Int.ofNat 477025294614, Int.negSucc 609249449456, Int.negSucc 161181298536, Int.ofNat 585391734513, Int.negSucc 207061896228,
    Int.negSucc 202597652634, Int.ofNat 200441041926, Int.negSucc 39463074479, Int.negSucc 34372226247, Int.ofNat 28746082268, Int.negSucc 10901507651, Int.ofNat 2564481728, Int.negSucc 390515048,
    Int.ofNat 37116715, Int.negSucc 1679523, Int.negSucc 148548, Int.negSucc 353969, Int.negSucc 405535, Int.negSucc 138209, Int.ofNat 176870, Int.ofNat 314946,
    Int.ofNat 331238, Int.negSucc 142155, Int.negSucc 497105, Int.ofNat 8702, Int.ofNat 303633, Int.negSucc 77621, Int.negSucc 88970, Int.ofNat 226675,
    Int.ofNat 65779, Int.negSucc 186662, Int.ofNat 12091, Int.ofNat 73932, Int.negSucc 529680, Int.negSucc 717917, Int.ofNat 1076021, Int.ofNat 2924984,
    Int.ofNat 386896, Int.negSucc 4944532, Int.negSucc 4820782, Int.ofNat 18210, Int.ofNat 27660706, Int.negSucc 166437336, Int.ofNat 962733362, Int.negSucc 3775272020,
    Int.ofNat 10612377782, Int.negSucc 21138576735, Int.ofNat 28386980180, Int.negSucc 23132215992, Int.ofNat 5808230462, Int.ofNat 13106764650, Int.negSucc 25863957716, Int.ofNat 32068440417
],
  [
    Int.ofNat 815370267432, Int.ofNat 348607688909, Int.negSucc 2374736269686, Int.ofNat 332790282368, Int.ofNat 2447361287734, Int.negSucc 1731002215509, Int.negSucc 713617260171, Int.ofNat 1401918975096,
    Int.negSucc 433130629850, Int.negSucc 311246478515, Int.ofNat 295589343108, Int.negSucc 68226461548, Int.negSucc 27493115227, Int.ofNat 25149018753, Int.negSucc 9065258998, Int.ofNat 1985854085,
    Int.negSucc 277452494, Int.ofNat 23348979, Int.negSucc 948376, Int.negSucc 214413, Int.negSucc 356762, Int.negSucc 226824, Int.ofNat 34984, Int.ofNat 188032,
    Int.ofNat 373797, Int.ofNat 56519, Int.negSucc 418725, Int.negSucc 103695, Int.ofNat 191049, Int.negSucc 49010, Int.ofNat 49008, Int.ofNat 241025,
    Int.negSucc 92732, Int.negSucc 175442, Int.ofNat 133331, Int.negSucc 247990, Int.negSucc 925739, Int.ofNat 224836, Int.ofNat 2978760, Int.ofNat 2485562,
    Int.negSucc 3728118, Int.negSucc 8514901, Int.negSucc 4632447, Int.ofNat 26902604, Int.negSucc 171807962, Int.ofNat 1242653853, Int.negSucc 5390705086, Int.ofNat 16087182530,
    Int.negSucc 31174125956, Int.ofNat 29810455115, Int.ofNat 17940369737, Int.negSucc 108164511704, Int.ofNat 189179030648, Int.negSucc 217930602998, Int.ofNat 206720261998, Int.negSucc 191077361811
],
  [
    Int.negSucc 354634730215, Int.negSucc 57702069831, Int.ofNat 948816319251, Int.negSucc 314383967764, Int.negSucc 846741949031, Int.ofNat 809609015690, Int.ofNat 101792410598, Int.negSucc 535549001569,
    Int.ofNat 260326975056, Int.ofNat 63927387408, Int.negSucc 114411446254, Int.ofNat 41881700940, Int.ofNat 1717741726, Int.negSucc 7049519516, Int.ofNat 3026886874, Int.negSucc 724025343,
    Int.ofNat 107364658, Int.negSucc 9549154, Int.ofNat 465004, Int.ofNat 219147, Int.ofNat 299360, Int.ofNat 147757, Int.negSucc 78147, Int.negSucc 193795,
    Int.negSucc 280322, Int.ofNat 26028, Int.ofNat 358874, Int.ofNat 41966, Int.negSucc 191081, Int.ofNat 48922, Int.ofNat 10364, Int.negSucc 185411,
    Int.ofNat 16889, Int.ofNat 142671, Int.negSucc 62245, Int.ofNat 81459, Int.ofNat 590803, Int.ofNat 157781, Int.negSucc 1677422, Int.negSucc 2121093,
    Int.ofNat 1482455, Int.ofNat 5459995, Int.ofNat 3728743, Int.negSucc 11697650, Int.ofNat 64819469, Int.negSucc 480793851, Int.ofNat 2000045850, Int.negSucc 5647540136,
    Int.ofNat 9770768419, Int.negSucc 5432128029, Int.negSucc 17898669888, Int.ofNat 55237682714, Int.negSucc 84279283896, Int.ofNat 90042569069, Int.negSucc 80630864753, Int.ofNat 71624840069
]
]

private def cd_LL_l2a_c7_fst_p3 : List (List Int) := [
  [
    Int.ofNat 1323026489629, Int.ofNat 1141637089011, Int.negSucc 4368684319393, Int.negSucc 500366780910, Int.ofNat 5306230704944, Int.negSucc 2460818927617, Int.negSucc 2437113631851, Int.ofNat 2729794749521,
    Int.negSucc 261601403604, Int.negSucc 943181916063, Int.ofNat 566411148188, Int.negSucc 35840202015, Int.negSucc 107409405659, Int.ofNat 64655284659, Int.negSucc 20326470306, Int.ofNat 4078975076,
    Int.negSucc 531820887, Int.ofNat 41603762, Int.negSucc 1216752, Int.ofNat 424143, Int.ofNat 305392, Int.negSucc 66913, Int.negSucc 329173, Int.negSucc 381841,
    Int.negSucc 115560, Int.ofNat 402085, Int.ofNat 404560, Int.negSucc 187481, Int.negSucc 352248, Int.ofNat 89773, Int.ofNat 273807, Int.negSucc 103086,
    Int.negSucc 294237, Int.ofNat 122322, Int.ofNat 190252, Int.negSucc 564299, Int.negSucc 348158, Int.ofNat 1932161, Int.ofNat 2491603, Int.negSucc 2345078,
    Int.negSucc 6901971, Int.negSucc 3043989, Int.ofNat 2994277, Int.ofNat 43672551, Int.negSucc 339528432, Int.ofNat 2382353072, Int.negSucc 10860149143, Int.ofNat 34378458695,
    Int.negSucc 73814071543, Int.ofNat 94571504834, Int.negSucc 32803751959, Int.negSucc 125263998038, Int.ofNat 294708411543, Int.negSucc 382706493580, Int.ofNat 392333801826, Int.negSucc 380457800990
],
  [
    Int.negSucc 1504217297931, Int.negSucc 679461764272, Int.ofNat 4413497709458, Int.negSucc 548300967384, Int.negSucc 4599196327297, Int.ofNat 3171448627345, Int.ofNat 1397209275561, Int.negSucc 2615007739266,
    Int.ofNat 771214356490, Int.ofNat 601840448660, Int.negSucc 550786874698, Int.ofNat 121142567253, Int.ofNat 54682246493, Int.negSucc 47900266386, Int.ofNat 17078239736, Int.negSucc 3717610692,
    Int.ofNat 517001880, Int.negSucc 43309385, Int.ofNat 1729269, Int.ofNat 346843, Int.ofNat 602372, Int.ofNat 399452, Int.negSucc 40189, Int.negSucc 303545,
    Int.negSucc 644032, Int.negSucc 123850, Int.ofNat 704082, Int.ofNat 192513, Int.negSucc 310669, Int.ofNat 79734, Int.negSucc 102669, Int.negSucc 413471,
    Int.ofNat 180146, Int.ofNat 297982, Int.negSucc 244327, Int.ofNat 467715, Int.ofNat 1635022, Int.negSucc 513673, Int.negSucc 5347549, Int.negSucc 4183012,
    Int.ofNat 6931534, Int.ofNat 15028856, Int.ofNat 7882895, Int.negSucc 49631929, Int.ofNat 320789031, Int.negSucc 2315574723, Int.ofNat 10078245489, Int.negSucc 30200188112,
    Int.ofNat 58976581782, Int.negSucc 57910110483, Int.negSucc 29190517100, Int.ofNat 196374731666, Int.negSucc 348229420229, Int.ofNat 403879738984, Int.negSucc 384953686503, Int.ofNat 356947397075
],
  [
    Int.ofNat 1570096490746, Int.ofNat 875753572166, Int.negSucc 4755815255084, Int.ofNat 271517048140, Int.ofNat 5186647649488, Int.negSucc 3209752590827, Int.negSucc 1828254367265, Int.ofNat 2861097998553,
    Int.negSucc 677426735063, Int.negSucc 754881245925, Int.ofNat 600001564899, Int.negSucc 104802586690, Int.negSucc 75234138122, Int.ofNat 56893367158, Int.negSucc 19450276005, Int.ofNat 4128129210,
    Int.negSucc 563244638, Int.ofNat 46281021, Int.negSucc 1711878, Int.negSucc 138811, Int.negSucc 373083, Int.negSucc 329880, Int.negSucc 69636, Int.ofNat 118223,
    Int.ofNat 463462, Int.ofNat 219014, Int.negSucc 421506, Int.negSucc 206503, Int.ofNat 132800, Int.negSucc 34277, Int.ofNat 163340, Int.ofNat 288698,
    Int.negSucc 229604, Int.negSucc 193357, Int.ofNat 247484, Int.negSucc 535012, Int.negSucc 1372987, Int.ofNat 989335, Int.ofNat 4904680, Int.ofNat 2522094,
    Int.negSucc 7481649, Int.negSucc 12572456, Int.negSucc 5189117, Int.ofNat 51811456, Int.negSucc 352403450, Int.ofNat 2522813524, Int.negSucc 11130609032, Int.ofNat 33915469715,
    Int.negSucc 68276217571, Int.ofNat 73804386434, Int.ofNat 12567797607, Int.negSucc 190448012172, Int.ofNat 359937295331, Int.negSucc 429979116660, Int.ofNat 418266978778, Int.negSucc 392939187831
],
  [
    Int.negSucc 2999493730253, Int.negSucc 2053987196776, Int.ofNat 9426352677419, Int.ofNat 169392441642, Int.negSucc 10791565899765, Int.ofNat 5901757839879, Int.ofNat 4338738967088, Int.negSucc 5766766234278,
    Int.ofNat 1002336443233, Int.ofNat 1731911071049, Int.negSucc 1203636160473, Int.ofNat 150697834078, Int.ofNat 185261842540, Int.negSucc 124461772043, Int.ofNat 40872755848, Int.negSucc 8452962170,
    Int.ofNat 1130002482, Int.negSucc 90873497, Int.ofNat 3057320, Int.negSucc 245455, Int.ofNat 127868, Int.ofNat 431028, Int.ofNat 388294, Int.ofNat 228495,
    Int.negSucc 407801, Int.negSucc 623686, Int.ofNat 88286, Int.ofNat 407216, Int.ofNat 184312, Int.negSucc 46492, Int.negSucc 440545, Int.negSucc 224675,
    Int.ofNat 533722, Int.ofNat 100199, Int.negSucc 455533, Int.ofNat 1129167, Int.ofNat 1859709, Int.negSucc 2926658, Int.negSucc 7820994, Int.negSucc 599627,
    Int.ofNat 14856831, Int.ofNat 16893386, Int.ofNat 2961255, Int.negSucc 98993329, Int.ofNat 713408634, Int.negSucc 5061635490, Int.ofNat 22661428202, Int.negSucc 70265007649,
    Int.ofNat 145798950217, Int.negSucc 171552448088, Int.ofNat 16940782920, Int.ofNat 330597608435, Int.negSucc 679514408568, Int.ofNat 840667599299, Int.negSucc 836691354265, Int.ofNat 797238567145
],
  [
    Int.ofNat 2417918707252, Int.ofNat 1322963285468, Int.negSucc 7300884769135, Int.ofNat 464515901783, Int.ofNat 7927811470040, Int.negSucc 4958470075118, Int.negSucc 2758443406959, Int.ofNat 4385748705930,
    Int.negSucc 1062895423664, Int.negSucc 1142967546793, Int.ofNat 920121609812, Int.negSucc 164731869588, Int.negSucc 113059218302, Int.ofNat 86551413349, Int.negSucc 29702612919, Int.ofNat 6319043415,
    Int.negSucc 863746760, Int.ofNat 71106144, Int.negSucc 2650621, Int.negSucc 248188, Int.negSucc 613966, Int.negSucc 521436, Int.negSucc 90032, Int.ofNat 212689,
    Int.ofNat 745917, Int.ofNat 323439, Int.negSucc 697441, Int.negSucc 317154, Int.ofNat 234037, Int.negSucc 60334, Int.ofNat 242878, Int.ofNat 466623,
    Int.negSucc 347175, Int.negSucc 315913, Int.ofNat 382284, Int.negSucc 816689, Int.negSucc 2165824, Int.ofNat 1453676, Int.ofNat 7657523, Int.ofNat 4168351,
    Int.negSucc 11483580, Int.negSucc 19841635, Int.negSucc 8459777, Int.ofNat 79787757, Int.negSucc 539985969, Int.ofNat 3868765918, Int.negSucc 17046710182, Int.ofNat 51860220414,
    Int.negSucc 104108322413, Int.ofNat 111597460708, Int.ofNat 22114637193, Int.negSucc 295526498410, Int.ofNat 554842980741, Int.negSucc 660862637806, Int.ofNat 641585918411, Int.negSucc 601979416598
],
  [
    Int.negSucc 2877845260451, Int.negSucc 1747688362849, Int.ofNat 8844506204246, Int.negSucc 240259383435, Int.negSucc 9836996160552, Int.ofNat 5797104025819, Int.ofNat 3667525901213, Int.negSucc 5356718969111,
    Int.ofNat 1132499477125, Int.ofNat 1492037460371, Int.negSucc 1121221397819, Int.ofNat 173570525308, Int.ofNat 153435216621, Int.negSucc 110181003603, Int.ofNat 37040398300, Int.negSucc 7778458036,
    Int.ofNat 1052572255, Int.negSucc 85748734, Int.ofNat 3058027, Int.ofNat 63405, Int.ofNat 465037, Int.ofNat 530134, Int.ofNat 223127, Int.negSucc 46727,
    Int.negSucc 670824, Int.negSucc 478227, Int.ofNat 504380, Int.ofNat 383258, Int.negSucc 79556, Int.ofNat 20938, Int.negSucc 347458, Int.negSucc 406888,
    Int.ofNat 456415, Int.ofNat 253707, Int.negSucc 447160, Int.ofNat 1020688, Int.ofNat 2231049, Int.negSucc 2201156, Int.negSucc 8410434, Int.negSucc 3044669,
    Int.ofNat 13924164, Int.ofNat 20378858, Int.ofNat 6910548, Int.negSucc 94970715, Int.ofNat 660954989, Int.negSucc 4714649313, Int.ofNat 20924241815, Int.negSucc 64211480828,
    Int.ofNat 130891933491, Int.negSucc 146707889077, Int.negSucc 7716758554, Int.ofNat 336642396223, Int.negSucc 656700432060, Int.ofNat 795310577068, Int.negSucc 780725900735, Int.ofNat 737644101400
],
  [
    Int.ofNat 3450436321954, Int.ofNat 2298195341152, Int.negSucc 10785710539355, Int.negSucc 78199509768, Int.ofNat 12264252474084, Int.negSucc 6828039216327, Int.negSucc 4847581965823, Int.ofNat 6582715034856,
    Int.negSucc 1202500844834, Int.negSucc 1943154166403, Int.ofNat 1374858688515, Int.negSucc 181748560699, Int.negSucc 206072132607, Int.ofNat 140499094624, Int.negSucc 46387678871, Int.ofNat 9627710193,
    Int.negSucc 1290733708, Int.ofNat 104118519, Int.negSucc 3553074, Int.ofNat 195784, Int.negSucc 246249, Int.negSucc 529596, Int.negSucc 403393, Int.negSucc 185817,
    Int.ofNat 550080, Int.ofNat 682647, Int.negSucc 223111, Int.negSucc 466281, Int.negSucc 137761, Int.ofNat 34497, Int.ofNat 484990, Int.ofNat 313867,
    Int.negSucc 597840, Int.negSucc 160901, Int.ofNat 526944, Int.negSucc 1280770, Int.negSucc 2268694, Int.ofNat 3190899, Int.ofNat 9259390, Int.ofNat 1404986,
    Int.negSucc 16994784, Int.negSucc 20641079, Int.negSucc 4585083, Int.ofNat 113873682, Int.negSucc 813849871, Int.ofNat 5781557060, Int.negSucc 25831381623, Int.ofNat 79900678887,
    Int.negSucc 165113349165, Int.ofNat 192162880194, Int.negSucc 12544985995, Int.negSucc 385933648186, Int.ofNat 783046519240, Int.negSucc 963791163859, Int.ofNat 956097862836, Int.negSucc 909199243666
],
  [
    Int.negSucc 1940270740379, Int.negSucc 1311766455351, Int.ofNat 6082475408731, Int.ofNat 79070381657, Int.negSucc 6941551296416, Int.ofNat 3827848148368, Int.ofNat 2769076352207, Int.negSucc 3716983705114,
    Int.ofNat 661313692147, Int.ofNat 1107467670329, Int.negSucc 776046798192, Int.ofNat 99676392705, Int.ofNat 117998300652, Int.negSucc 79810852046, Int.ofNat 26274502221, Int.negSucc 5442815157,
    Int.ofNat 728567001, Int.negSucc 58673982, Int.ofNat 1987121, Int.negSucc 136139, Int.ofNat 108641, Int.ofNat 287647, Int.ofNat 239858, Int.ofNat 127664,
    Int.negSucc 284965, Int.negSucc 394341, Int.ofNat 88892, Int.ofNat 262850, Int.ofNat 99808, Int.negSucc 25110, Int.negSucc 279277, Int.negSucc 159824,
    Int.ofNat 341031, Int.ofNat 76748, Int.negSucc 295434, Int.ofNat 725672, Int.ofNat 1236817, Int.negSucc 1847201, Int.negSucc 5127798, Int.negSucc 574890,
    Int.ofNat 9585378, Int.ofNat 11243610, Int.ofNat 2223722, Int.negSucc 64034835, Int.ofNat 459698575, Int.negSucc 3263468573, Int.ofNat 14596950395, Int.negSucc 45209414020,
    Int.ofNat 93631257224, Int.negSucc 109616822956, Int.ofNat 9143063287, Int.ofNat 215325580853, Int.negSucc 439914144437, Int.ofNat 542946400088, Int.negSucc 539558681913, Int.ofNat 513641999447
]
]

private def cd_LL_l2a_c7_fst_p4 : List (List Int) := [
  [
    Int.ofNat 1659814421898, Int.ofNat 1187619304995, Int.negSucc 5261862970320, Int.negSucc 185880290620, Int.ofNat 6089925387594, Int.negSucc 3235010086325, Int.negSucc 2514204016139, Int.ofNat 3231427838725,
    Int.negSucc 515580593292, Int.negSucc 997185835682, Int.ofNat 673736559039, Int.negSucc 76760110681, Int.negSucc 108079500806, Int.ofNat 70985018077, Int.negSucc 23115055064, Int.ofNat 4753451368,
    Int.negSucc 632533135, Int.ofNat 50615461, Int.negSucc 1663286, Int.ofNat 204207, Int.ofNat 7562, Int.negSucc 211844, Int.negSucc 249051, Int.negSucc 187283,
    Int.ofNat 161707, Int.ofNat 372616, Int.ofNat 47154, Int.negSucc 227041, Int.negSucc 160647, Int.ofNat 40722, Int.ofNat 260990, Int.ofNat 80558,
    Int.negSucc 308076, Int.negSucc 19398, Int.ofNat 249765, Int.negSucc 639181, Int.negSucc 926891, Int.ofNat 1758329, Int.ofNat 4120453, Int.negSucc 233103,
    Int.negSucc 8296771, Int.negSucc 8394096, Int.negSucc 707700, Int.ofNat 54781215, Int.negSucc 400156033, Int.ofNat 2833349029, Int.negSucc 12727199861, Int.ofNat 39615127893,
    Int.negSucc 82737561547, Int.ofNat 99023112147, Int.negSucc 14858165071, Int.negSucc 178490921339, Int.ofNat 374933962952, Int.negSucc 467772459149, Int.ofNat 468035929031, Int.negSucc 447400398732
],
  [
    Int.negSucc 806198048535, Int.negSucc 792794378022, Int.ofNat 2749011397216, Int.ofNat 480337159935, Int.negSucc 3458539747094, Int.ofNat 1440852703800, Int.ofNat 1700786154215, Int.negSucc 1740156132463,
    Int.ofNat 85009996130, Int.ofNat 648621352110, Int.negSucc 359782266129, Int.ofNat 9215192403, Int.ofNat 76040600490, Int.negSucc 43419792265, Int.ofNat 13333324734, Int.negSucc 2630026619,
    Int.ofNat 337834041, Int.negSucc 25978507, Int.ofNat 687125, Int.negSucc 388646, Int.negSucc 335208, Int.negSucc 10005, Int.ofNat 265665, Int.ofNat 348517,
    Int.ofNat 192182, Int.negSucc 297352, Int.negSucc 429314, Int.ofNat 117485, Int.ofNat 326320, Int.negSucc 83253, Int.negSucc 199609, Int.ofNat 146149,
    Int.ofNat 203539, Int.negSucc 143169, Int.negSucc 111532, Int.ofNat 371163, Int.ofNat 17563, Int.negSucc 1441678, Int.negSucc 1123392, Int.ofNat 2504540,
    Int.ofNat 4349567, Int.ofNat 38348, Int.negSucc 3597037, Int.negSucc 26615661, Int.ofNat 217139153, Int.negSucc 1513428608, Int.ofNat 6974067349, Int.negSucc 22344272639,
    Int.ofNat 48896635518, Int.negSucc 65418798036, Int.ofNat 30429755504, Int.ofNat 67858031439, Int.negSucc 177516655435, Int.ofNat 238111139197, Int.negSucc 248668433182, Int.ofNat 243709241018
],
  [
    Int.negSucc 1417182688296, Int.negSucc 509939830718, Int.ofNat 4041614569110, Int.negSucc 751760881960, Int.negSucc 4031264497599, Int.ofNat 3066598754080, Int.ofNat 1027189289920, Int.negSucc 2360837433884,
    Int.ofNat 826330159880, Int.ofNat 467968432525, Int.negSucc 499299227059, Int.ofNat 131057261115, Int.ofNat 37321870783, Int.negSucc 39737545986, Int.ofNat 14820271172, Int.negSucc 3308838176,
    Int.ofNat 468635811, Int.negSucc 39963097, Int.ofNat 1702025, Int.ofNat 501306, Int.ofNat 767420, Int.ofNat 444415, Int.negSucc 125110, Int.negSucc 441273,
    Int.negSucc 770005, Int.negSucc 46520, Int.ofNat 908392, Int.ofNat 177029, Int.negSucc 442403, Int.ofNat 113393, Int.negSucc 52808, Int.negSucc 501262,
    Int.ofNat 137222, Int.ofNat 372747, Int.negSucc 236089, Int.ofNat 404052, Int.ofNat 1801284, Int.negSucc 129636, Int.negSucc 5567520, Int.negSucc 5382844,
    Int.ofNat 6337711, Int.ofNat 16594502, Int.ofNat 9802909, Int.negSucc 46755647, Int.ofNat 288494458, Int.negSucc 2098853050, Int.ofNat 9017411832, Int.negSucc 26582069755,
    Int.ofNat 50312597667, Int.negSucc 44115155805, Int.negSucc 41497937282, Int.ofNat 196370816834, Int.negSucc 330851126952, Int.ofNat 373934836144, Int.negSucc 349815415826, Int.ofNat 320376319660
],
  [
    Int.ofNat 2178478483969, Int.ofNat 1161270900476, Int.negSucc 6550440656641, Int.ofNat 473936032373, Int.ofNat 7071618599109, Int.negSucc 4485979379584, Int.negSucc 2417139049833, Int.ofNat 3927199857527,
    Int.negSucc 981142458914, Int.negSucc 1006442043845, Int.ofNat 824381271569, Int.negSucc 152406953624, Int.negSucc 98517948575, Int.ofNat 76710048155, Int.negSucc 26462015658, Int.ofNat 5647647693,
    Int.negSucc 773864018, Int.ofNat 63866654, Int.negSucc 2405295, Int.negSucc 264738, Int.negSucc 600272, Int.negSucc 485841, Int.negSucc 60557, Int.ofNat 228221,
    Int.ofNat 710517, Int.ofNat 274875, Int.negSucc 686120, Int.negSucc 284723, Int.ofNat 246138, Int.negSucc 63378, Int.ofNat 208477, Int.ofNat 446740,
    Int.negSucc 305137, Int.negSucc 306310, Int.ofNat 345817, Int.negSucc 727190, Int.negSucc 2012820, Int.ofNat 1226230, Int.ofNat 7023964, Int.ofNat 4095336,
    Int.negSucc 10300967, Int.negSucc 18450615, Int.negSucc 8181946, Int.ofNat 71885508, Int.negSucc 483276316, Int.ofNat 3466154479, Int.negSucc 15246050864, Int.ofNat 46283812076,
    Int.negSucc 92561241781, Int.ofNat 98085125980, Int.ofNat 23222851086, Int.negSucc 268937817255, Int.ofNat 500551146737, Int.negSucc 593869465843, Int.ofNat 575019836466, Int.negSucc 538615980506
],
  [
    Int.negSucc 2851994526852, Int.negSucc 1705948406076, Int.ofNat 8741756137297, Int.negSucc 285137181103, Int.negSucc 9688270850781, Int.ofNat 5760760501920, Int.ofNat 3576747572373, Int.negSucc 5288028783584,
    Int.ofNat 1142273899972, Int.ofNat 1458825542620, Int.negSucc 1107226139319, Int.ofNat 175396137038, Int.ofNat 149217731066, Int.negSucc 108113068487, Int.ofNat 36453719048, Int.negSucc 7669853520,
    Int.ofNat 1039426998, Int.negSucc 84810407, Int.ofNat 3045120, Int.ofNat 97741, Int.ofNat 500840, Int.ofNat 538986, Int.ofNat 203674, Int.negSucc 77365,
    Int.negSucc 697445, Int.negSucc 459898, Int.ofNat 548858, Int.ofNat 378946, Int.negSucc 108783, Int.ofNat 28404, Int.negSucc 335553, Int.negSucc 425576,
    Int.ofNat 445815, Int.ofNat 269829, Int.negSucc 444323, Int.ofNat 1004200, Int.ofNat 2263180, Int.negSucc 2110522, Int.negSucc 8440760, Int.negSucc 3305687,
    Int.ofNat 13760536, Int.ofNat 20682836, Int.ofNat 7323687, Int.negSucc 94116713, Int.ofNat 652271188, Int.negSucc 4655751206, Int.ofNat 20640747810, Int.negSucc 63260553532,
    Int.ofNat 128665881599, Int.negSucc 143301254285, Int.negSucc 10446661152, Int.ofNat 335890081617, Int.negSucc 651355577031, Int.ofNat 786851340489, Int.negSucc 771140012792, Int.ofNat 727834563624
],
  [
    Int.ofNat 3634086524074, Int.ofNat 2207689575568, Int.negSucc 11169333759360, Int.ofNat 302052801130, Int.ofNat 12423688000577, Int.negSucc 7320020401490, Int.negSucc 4632929870053, Int.ofNat 6764946578881,
    Int.negSucc 1429528979509, Int.negSucc 1884680831654, Int.ofNat 1415968331094, Int.negSucc 219084879844, Int.negSucc 193835989806, Int.ofNat 139165173037, Int.negSucc 46781134080, Int.ofNat 9823589312,
    Int.negSucc 1329272883, Int.ofNat 108286615, Int.negSucc 3861201, Int.negSucc 79071, Int.negSucc 586099, Int.negSucc 669054, Int.negSucc 282259, Int.ofNat 58120,
    Int.ofNat 846172, Int.ofNat 604296, Int.negSucc 635523, Int.negSucc 483995, Int.ofNat 99608, Int.negSucc 26222, Int.ofNat 439014, Int.ofNat 513173,
    Int.negSucc 576537, Int.negSucc 319851, Int.ofNat 564632, Int.negSucc 1289114, Int.negSucc 2815836, Int.ofNat 2781598, Int.ofNat 10617510, Int.ofNat 3836521,
    Int.negSucc 17584261, Int.negSucc 25720126, Int.negSucc 8712945, Int.ofNat 119927182, Int.negSucc 834719358, Int.ofNat 5954038787, Int.negSucc 26425447886, Int.ofNat 81095672892,
    Int.negSucc 165317732207, Int.ofNat 185319441512, Int.ofNat 9664703734, Int.negSucc 425040597751, Int.ofNat 829252610720, Int.negSucc 1004340116734, Int.ofNat 985958757318, Int.negSucc 931573329305
],
  [
    Int.negSucc 2581734058916, Int.negSucc 1873886112011, Int.ofNat 8208309565944, Int.ofNat 337208338690, Int.negSucc 9534192577699, Int.ofNat 5015768822769, Int.ofNat 3969804098618, Int.negSucc 5047307897638,
    Int.ofNat 781560730157, Int.ofNat 1571308755547, Int.negSucc 1051964759862, Int.ofNat 115935267319, Int.ofNat 171013141646, Int.negSucc 111514837550, Int.ofNat 36213587983, Int.negSucc 7433282254,
    Int.ofNat 987636951, Int.negSucc 78900896, Int.ofNat 2572247, Int.negSucc 353314, Int.negSucc 52633, Int.ofNat 315592, Int.ofNat 405220, Int.ofNat 323057,
    Int.negSucc 218152, Int.negSucc 593925, Int.negSucc 123445, Int.ofNat 354037, Int.ofNat 280484, Int.negSucc 71165, Int.negSucc 414932, Int.negSucc 102463,
    Int.ofNat 485838, Int.ofNat 11363, Int.negSucc 387287, Int.ofNat 1001688, Int.ofNat 1388386, Int.negSucc 2807408, Int.negSucc 6300867, Int.ofNat 657366,
    Int.ofNat 12944502, Int.ofNat 12558592, Int.ofNat 614983, Int.negSucc 85209572, Int.ofNat 625224682, Int.negSucc 4424007822, Int.ofNat 19894003117, Int.negSucc 62001240695,
    Int.ofNat 129766614783, Int.negSucc 156159379513, Int.ofNat 25972479791, Int.ofNat 275308865220, Int.negSucc 582619138900, Int.ofNat 728934345090, Int.negSucc 730629826955, Int.ofNat 699156832914
],
  [
    Int.ofNat 1029586517639, Int.ofNat 1174050058966, Int.negSucc 3655322409938, Int.negSucc 905285094736, Int.ofNat 4791405672619, Int.negSucc 1742494672350, Int.negSucc 2530908164405, Int.ofNat 2349983850273,
    Int.ofNat 15204953760, Int.negSucc 951261985851, Int.ofNat 483819924536, Int.ofNat 9233228883, Int.negSucc 114727628018, Int.ofNat 62141114308, Int.negSucc 18603612764, Int.ofNat 3599111891,
    Int.negSucc 454342198, Int.ofNat 34219740, Int.negSucc 787163, Int.ofNat 712920, Int.ofNat 676158, Int.ofNat 97255, Int.negSucc 447545, Int.negSucc 637796,
    Int.negSucc 448001, Int.ofNat 466816, Int.ofNat 852364, Int.negSucc 155431, Int.negSucc 602520, Int.ofNat 153815, Int.ofNat 309421, Int.negSucc 325277,
    Int.negSucc 300270, Int.ofNat 297015, Int.ofNat 135117, Int.negSucc 519428, Int.ofNat 301290, Int.ofNat 2280838, Int.ofNat 777735, Int.negSucc 4987795,
    Int.negSucc 5793991, Int.ofNat 2973006, Int.ofNat 7542377, Int.ofNat 33996220, Int.negSucc 294348645, Int.ofNat 2035460692, Int.negSucc 9499306741, Int.ofNat 30857089344,
    Int.negSucc 68962273219, Int.ofNat 96506378658, Int.negSucc 56230283474, Int.negSucc 72565556255, Int.ofNat 223266618555, Int.negSucc 312249865171, Int.ofNat 333536083283, Int.negSucc 330991690044
]
]

private def cd_LL_l2a_c7_fst_p5 : List (List Int) := [
  [
    Int.ofNat 190099360809, Int.negSucc 310910680168, Int.negSucc 202709827573, Int.ofNat 785965471597, Int.negSucc 338494303625, Int.negSucc 640472386275, Int.ofNat 704625201123, Int.ofNat 17020825559,
    Int.negSucc 401394932728, Int.ofNat 225771138028, Int.ofNat 9822961218, Int.negSucc 66881919678, Int.ofNat 36349824045, Int.negSucc 10374916740, Int.ofNat 1711166428, Int.negSucc 120343054,
    Int.negSucc 9108748, Int.ofNat 2912439, Int.negSucc 440420, Int.negSucc 575679, Int.negSucc 685281, Int.negSucc 257925, Int.ofNat 270941, Int.ofNat 511578,
    Int.ofNat 578817, Int.negSucc 198158, Int.negSucc 835709, Int.negSucc 11086, Int.ofNat 495465, Int.negSucc 126702, Int.negSucc 120863, Int.ofNat 392678,
    Int.ofNat 76272, Int.negSucc 318027, Int.ofNat 48851, Int.ofNat 52424, Int.negSucc 1001558, Int.negSucc 1014780, Int.ofNat 2288984, Int.ofNat 4922389,
    Int.negSucc 288591, Int.negSucc 9320098, Int.negSucc 8236914, Int.ofNat 6258472, Int.ofNat 1309470, Int.ofNat 40500463, Int.ofNat 182025441, Int.negSucc 1883979268,
    Int.ofNat 8549669633, Int.negSucc 24507955373, Int.ofNat 46339872728, Int.negSucc 59429533860, Int.ofNat 52450559970, Int.negSucc 31001682741, Int.ofNat 9447266424, Int.ofNat 3396225003
],
  [
    Int.negSucc 2062202695725, Int.negSucc 884692911214, Int.ofNat 6008782046038, Int.negSucc 836247207139, Int.negSucc 6196743118578, Int.ofNat 4376166400513, Int.ofNat 1811533228922, Int.negSucc 3548055103835,
    Int.ofNat 1093153045050, Int.ofNat 789480597089, Int.negSucc 748046259981, Int.ofNat 172164744628, Int.ofNat 69862467096, Int.negSucc 63730459745, Int.ofNat 22956833657, Int.negSucc 5027018712,
    Int.ofNat 702148296, Int.negSucc 59072743, Int.ofNat 2396915, Int.ofNat 538253, Int.ofNat 897690, Int.ofNat 572103, Int.negSucc 86464, Int.negSucc 471976,
    Int.negSucc 941623, Int.negSucc 144566, Int.ofNat 1053362, Int.ofNat 262363, Int.negSucc 479736, Int.ofNat 123071, Int.negSucc 124964, Int.negSucc 607012,
    Int.ofNat 235286, Int.ofNat 441596, Int.negSucc 337081, Int.ofNat 628054, Int.ofNat 2335317, Int.negSucc 576833, Int.negSucc 7521536, Int.negSucc 6253079,
    Int.ofNat 9433465, Int.ofNat 21479300, Int.ofNat 11661316, Int.negSucc 68041122, Int.ofNat 434847261, Int.negSucc 3144783099, Int.ofNat 13644996563, Int.negSucc 40730290512,
    Int.ofNat 78965700740, Int.negSucc 75636713584, Int.negSucc 45050753211, Int.ofNat 273303076148, Int.negSucc 478400230801, Int.ofNat 551333503894, Int.negSucc 523126015550, Int.ofNat 483633135554
],
  [
    Int.ofNat 3408674695714, Int.ofNat 1778398089783, Int.negSucc 10214919141739, Int.ofNat 811375809112, Int.ofNat 10975407747409, Int.negSucc 7042576121212, Int.negSucc 3696276280673, Int.ofNat 6114374878207,
    Int.negSucc 1564801607624, Int.negSucc 1545385039522, Int.ofNat 1284089781030, Int.negSucc 243495107024, Int.negSucc 149937763729, Int.ofNat 118428364738, Int.negSucc 41028331930, Int.ofNat 8779414832,
    Int.negSucc 1205391528, Int.ofNat 99682991, Int.negSucc 3785187, Int.negSucc 466041, Int.negSucc 998583, Int.negSucc 780403, Int.negSucc 68858, Int.ofNat 403191,
    Int.ofNat 1160200, Int.ofNat 409273, Int.negSucc 1146308, Int.negSucc 444217, Int.ofNat 429570, Int.negSucc 110528, Int.ofNat 313169, Int.ofNat 732174,
    Int.negSucc 467802, Int.negSucc 506593, Int.ofNat 542853, Int.negSucc 1126974, Int.negSucc 3226896, Int.ofNat 1813521, Int.ofNat 11147556, Int.ofNat 6835955,
    Int.negSucc 16060754, Int.negSucc 29592564, Int.negSucc 13507592, Int.ofNat 112478212, Int.negSucc 752108223, Int.ofNat 5398948057, Int.negSucc 23713773101, Int.ofNat 71865224571,
    Int.negSucc 143272235899, Int.ofNat 150374224283, Int.ofNat 40491215646, Int.negSucc 424179493509, Int.ofNat 784036833971, Int.negSucc 927278195360, Int.ofNat 895917605374, Int.negSucc 838050085104
],
  [
    Int.negSucc 2853933613958, Int.negSucc 1915215617727, Int.ofNat 8933924192945, Int.ofNat 90557402624, Int.negSucc 10177248104213, Int.ofNat 5638971232618, Int.ofNat 4041361697180, Int.negSucc 5456029884179,
    Int.ofNat 983641541337, Int.ofNat 1618124744187, Int.negSucc 1139335215254, Int.ofNat 148466216001, Int.ofNat 172008903715, Int.negSucc 116803146370, Int.ofNat 38508008928, Int.negSucc 7984605054,
    Int.ofNat 1069625172, Int.negSucc 86211238, Int.ofNat 2930816, Int.negSucc 181140, Int.ofNat 181684, Int.ofNat 430551, Int.ofNat 343255, Int.ofNat 170779,
    Int.negSucc 437023, Int.negSucc 572353, Int.ofNat 157578, Int.ofNat 386149, Int.ofNat 130417, Int.negSucc 32744, Int.negSucc 405978, Int.negSucc 247315,
    Int.ofNat 498063, Int.ofNat 122961, Int.negSucc 435198, Int.ofNat 1063381, Int.ofNat 1847786, Int.negSucc 2678249, Int.negSucc 7600404, Int.negSucc 1003450,
    Int.ofNat 14077978, Int.ofNat 16804760, Int.ofNat 3530986, Int.negSucc 94187989, Int.ofNat 674664637, Int.negSucc 4791159953, Int.ofNat 21418278129, Int.negSucc 66293482776,
    Int.ofNat 137146789167, Int.negSucc 160091403546, Int.ofNat 11916230556, Int.ofNat 317964676538, Int.negSucc 647370596261, Int.ofNat 797896954423, Int.negSucc 792225553551, Int.ofNat 753770592216
],
  [
    Int.ofNat 1491904452772, Int.ofNat 1533492458226, Int.negSucc 5146575650718, Int.negSucc 1008803712798, Int.ofNat 6554073791534, Int.negSucc 2626256660488, Int.negSucc 3294827658365, Int.ofNat 3272684437754,
    Int.negSucc 106458740017, Int.negSucc 1250806426512, Int.ofNat 675796216072, Int.negSucc 8423667476, Int.negSucc 147955086156, Int.ofNat 83099136734, Int.negSucc 25321364669, Int.ofNat 4965729234,
    Int.negSucc 634585150, Int.ofNat 48502862, Int.negSucc 1234428, Int.ofNat 808199, Int.ofNat 722246, Int.ofNat 53226, Int.negSucc 536110, Int.negSucc 724128,
    Int.negSucc 438874, Int.ofNat 586040, Int.ofNat 919413, Int.negSucc 219627, Int.negSucc 680204, Int.ofNat 173578, Int.ofNat 391780, Int.negSucc 327418,
    Int.negSucc 393231, Int.ofNat 311855, Int.ofNat 203388, Int.negSucc 705516, Int.ofNat 100512, Int.ofNat 2848551, Int.ofNat 1808957, Int.negSucc 5369955,
    Int.negSucc 8147350, Int.ofNat 1170735, Int.ofNat 7868041, Int.ofNat 49255759, Int.negSucc 408828076, Int.ofNat 2842854592, Int.negSucc 13149390922, Int.ofNat 42302913345,
    Int.negSucc 93163083407, Int.ofNat 126385768489, Int.negSucc 63448238415, Int.negSucc 119782665155, Int.ofNat 327089663999, Int.negSucc 443988175484, Int.ofNat 466731332265, Int.negSucc 459110967200
],
  [
    Int.negSucc 287998785904, Int.negSucc 796973039725, Int.ofNat 1441771039151, Int.ofNat 1099561317352, Int.negSucc 2426391827430, Int.ofNat 204381707197, Int.ofNat 1748580144322, Int.negSucc 1027512083406,
    Int.negSucc 363170850681, Int.ofNat 622526867234, Int.negSucc 205935717661, Int.negSucc 63485371360, Int.ofNat 83179015283, Int.negSucc 36782944107, Int.ofNat 9773389960, Int.negSucc 1703691693,
    Int.ofNat 193491422, Int.negSucc 12596252, Int.negSucc 41834, Int.negSucc 827487, Int.negSucc 908499, Int.negSucc 272178, Int.ofNat 439151, Int.ofNat 737237,
    Int.ofNat 712736, Int.negSucc 383071, Int.negSucc 1120253, Int.ofNat 59116, Int.ofNat 707279, Int.negSucc 180750, Int.negSucc 244604, Int.ofNat 493002,
    Int.ofNat 200949, Int.negSucc 414175, Int.negSucc 16569, Int.ofNat 277008, Int.negSucc 1023023, Int.negSucc 1913038, Int.ofNat 1687477, Int.ofNat 6583865,
    Int.ofNat 2314381, Int.negSucc 9594969, Int.negSucc 10660449, Int.negSucc 9525921, Int.ofNat 131757511, Int.negSucc 867117329, Int.ofNat 4376224693, Int.negSucc 15363386855,
    Int.ofNat 38188556516, Int.negSucc 64579556809, Int.ofNat 66096100634, Int.negSucc 20575942399, Int.negSucc 52483240156, Int.ofNat 111008625718, Int.negSucc 139592336438, Int.ofNat 149868032152
],
  [
    Int.negSucc 1152635578922, Int.negSucc 196160405744, Int.ofNat 3091558332465, Int.negSucc 1006248389518, Int.negSucc 2772058676314, Int.ofNat 2626190325234, Int.ofNat 349983227112, Int.negSucc 1747451401168,
    Int.ofNat 839515584125, Int.ofNat 214331956080, Int.negSucc 373158987571, Int.ofNat 135004121970, Int.ofNat 6522498573, Int.negSucc 23269159655, Int.ofNat 9922036158, Int.negSucc 2366047416,
    Int.ofNat 350178269, Int.negSucc 31092325, Int.ofNat 1506541, Int.ofNat 700724, Int.ofNat 959752, Int.ofNat 475737, Int.negSucc 248221, Int.negSucc 619599,
    Int.negSucc 900302, Int.ofNat 79953, Int.ofNat 1150200, Int.ofNat 136687, Int.negSucc 611145, Int.ofNat 156475, Int.ofNat 30781, Int.negSucc 595233,
    Int.ofNat 57045, Int.ofNat 457623, Int.negSucc 201920, Int.ofNat 267182, Int.ofNat 1902967, Int.ofNat 489375, Int.negSucc 5416933, Int.negSucc 6798568,
    Int.ofNat 4831041, Int.ofNat 17584948, Int.ofNat 11961934, Int.negSucc 38020065, Int.ofNat 211585421, Int.negSucc 1568154225, Int.ofNat 6532172235, Int.negSucc 18479463205,
    Int.ofNat 32104537024, Int.negSucc 18346704993, Int.negSucc 57248099284, Int.ofNat 178782121817, Int.negSucc 273741612977, Int.ofNat 293092010565, Int.negSucc 262918195430, Int.ofNat 233848826263
],
  [
    Int.ofNat 2507411075674, Int.ofNat 1083789486814, Int.negSucc 7313265055851, Int.ofNat 1002153138442, Int.ofNat 7553333078582, Int.negSucc 5316042737722, Int.negSucc 2220614836531, Int.ofNat 4320443159653,
    Int.negSucc 1322948651557, Int.negSucc 966083374839, Int.ofNat 910762289333, Int.negSucc 208280470378, Int.negSucc 85828240963, Int.ofNat 77824606687, Int.negSucc 27991975598, Int.ofNat 6124348964,
    Int.negSucc 854882840, Int.ofNat 71878223, Int.negSucc 2909854, Int.negSucc 643598, Int.negSucc 1079056, Int.negSucc 691380, Int.ofNat 99704, Int.ofNat 564209,
    Int.ofNat 1134754, Int.ofNat 180142, Int.negSucc 1265527, Int.negSucc 319275, Int.ofNat 573992, Int.negSucc 147260, Int.ofNat 154675, Int.ofNat 731109,
    Int.negSucc 288104, Int.negSucc 531208, Int.ofNat 409486, Int.negSucc 765922, Int.negSucc 2823259, Int.ofNat 723408, Int.ofNat 9112425, Int.ofNat 7513353,
    Int.negSucc 11482045, Int.negSucc 25964961, Int.negSucc 14031051, Int.ofNat 82730785, Int.negSucc 529580708, Int.ofNat 3828856965, Int.negSucc 16620529849, Int.ofNat 49639922784,
    Int.negSucc 96340293953, Int.ofNat 92615658002, Int.ofNat 53906008359, Int.negSucc 331599777190, Int.ofNat 581509575431, Int.negSucc 670769864787, Int.ofNat 636863883874, Int.negSucc 589034845387
]
]

private def cd_LL_l2a_c7_fst_p6 : List (List Int) := [
  [
    Int.negSucc 2546837076992, Int.negSucc 1514262449360, Int.ofNat 7798215925990, Int.negSucc 271160548599, Int.negSucc 8630429489195, Int.ofNat 5149900020524, Int.ofNat 3173715209428, Int.negSucc 4714989815465,
    Int.ofNat 1027064160553, Int.ofNat 1295771535023, Int.negSucc 987376136364, Int.ofNat 157818802858, Int.ofNat 132253799232, Int.negSucc 96166219390, Int.ofNat 32463985000, Int.negSucc 6835581086,
    Int.ofNat 926913379, Int.negSucc 75676795, Int.ofNat 2724417, Int.ofNat 99552, Int.ofNat 461303, Int.ofNat 486101, Int.ofNat 175748, Int.negSucc 80004,
    Int.negSucc 634294, Int.negSucc 405758, Int.ofNat 507357, Int.ofNat 338094, Int.negSucc 107667, Int.ofNat 28056, Int.negSucc 296562, Int.negSucc 387893,
    Int.ofNat 395829, Int.ofNat 247425, Int.negSucc 397196, Int.ofNat 894179, Int.ofNat 2039362, Int.negSucc 1859794, Int.negSucc 7574830, Int.negSucc 3053342,
    Int.ofNat 12274637, Int.ofNat 18641001, Int.ofNat 6707098, Int.negSucc 84046101, Int.ofNat 581514124, Int.negSucc 4151779196, Int.ofNat 18398650604, Int.negSucc 56360303045,
    Int.ofNat 114529738887, Int.negSucc 127234135154, Int.negSucc 10312774716, Int.ofNat 300748990815, Int.negSucc 581856639264, Int.ofNat 702197610679, Int.negSucc 687725312993, Int.ofNat 648838825567
],
  [
    Int.ofNat 1086596335823, Int.ofNat 1383224798132, Int.negSucc 3986729810883, Int.negSucc 1215807783309, Int.ofNat 5390887684320, Int.negSucc 1751896834787, Int.negSucc 2991223945197, Int.ofNat 2593997737168,
    Int.ofNat 126476996792, Int.negSucc 1113601801736, Int.ofNat 532331754486, Int.ofNat 28482724058, Int.negSucc 136798513367, Int.ofNat 71551069880, Int.negSucc 21039657507, Int.ofNat 4012831046,
    Int.negSucc 499929962, Int.ofNat 37045016, Int.negSucc 750132, Int.ofNat 945636, Int.ofNat 934928, Int.ofNat 178013, Int.negSucc 568925, Int.negSucc 845050,
    Int.negSucc 653543, Int.ofNat 570350, Int.ofNat 1170877, Int.negSucc 168850, Int.negSucc 801640, Int.ofNat 204707, Int.ofNat 375183, Int.negSucc 466979,
    Int.negSucc 352881, Int.ofNat 415330, Int.ofNat 136068, Int.negSucc 588714, Int.ofNat 606802, Int.ofNat 2799429, Int.ofNat 234670, Int.negSucc 6860402,
    Int.negSucc 6328238, Int.ofNat 5833893, Int.ofNat 10590842, Int.ofNat 35883691, Int.negSucc 325852966, Int.ofNat 2239778485, Int.negSucc 10554208264, Int.ofNat 34636951774,
    Int.negSucc 78595344485, Int.ofNat 113413919998, Int.negSucc 74840591199, Int.negSucc 64007647211, Int.ofNat 232561866854, Int.negSucc 336820837289, Int.ofNat 366248236941, Int.negSucc 366943515038
],
  [
    Int.ofNat 627100881685, Int.negSucc 765393605647, Int.negSucc 901576006145, Int.ofNat 2122695100360, Int.negSucc 513393130736, Int.negSucc 1955597344145, Int.ofNat 1746458023308, Int.ofNat 261739474152,
    Int.negSucc 1124781351728, Int.ofNat 546810188267, Int.ofNat 71615377030, Int.negSucc 186805196077, Int.ofNat 91537284397, Int.negSucc 23449724690, Int.ofNat 3106889113, Int.negSucc 9909458,
    Int.negSucc 66927371, Int.ofNat 11287216, Int.negSucc 1307335, Int.negSucc 1550225, Int.negSucc 1861076, Int.negSucc 714786, Int.ofNat 719409, Int.ofNat 1377223,
    Int.ofNat 1583153, Int.negSucc 513451, Int.negSucc 2267078, Int.negSucc 45258, Int.ofNat 1335229, Int.negSucc 341473, Int.negSucc 310922, Int.ofNat 1072092,
    Int.ofNat 186649, Int.negSucc 865221, Int.ofNat 149363, Int.ofNat 99786, Int.negSucc 2782566, Int.negSucc 2639410, Int.ofNat 6492863, Int.ofNat 13356227,
    Int.negSucc 1337272, Int.negSucc 25878035, Int.negSucc 22422942, Int.ofNat 20654596, Int.negSucc 23128971, Int.ofNat 298974747, Int.negSucc 354293740, Int.negSucc 2475958438,
    Int.ofNat 17707633108, Int.negSucc 59972570203, Int.ofNat 124892333778, Int.negSucc 173345005779, Int.ofNat 167487152566, Int.negSucc 115412182524, Int.ofNat 56876738472, Int.negSucc 20610958600
],
  [
    Int.negSucc 1415076004591, Int.negSucc 87588361141, Int.ofNat 3658344430934, Int.negSucc 1512135537399, Int.negSucc 3048023688404, Int.ofNat 3316701267853, Int.ofNat 89352161657, Int.negSucc 2024267243766,
    Int.ofNat 1148039899085, Int.ofNat 146566472475, Int.negSucc 435034031942, Int.ofNat 185659905407, Int.negSucc 8699488533, Int.negSucc 22222627351, Int.ofNat 10686775934, Int.negSucc 2676845642,
    Int.ofNat 408194004, Int.negSucc 37182639, Int.ofNat 1935251, Int.ofNat 1065668, Int.ofNat 1413529, Int.ofNat 664171, Int.negSucc 407413, Int.negSucc 943429,
    Int.negSucc 1297395, Int.ofNat 180730, Int.ofNat 1700471, Int.ofNat 162694, Int.negSucc 926480, Int.ofNat 237143, Int.ofNat 89478, Int.negSucc 862232,
    Int.ofNat 31785, Int.ofNat 670095, Int.negSucc 254836, Int.ofNat 284943, Int.ofNat 2643248, Int.ofNat 1017776, Int.negSucc 7273304, Int.negSucc 10043372,
    Int.ofNat 5704156, Int.ofNat 24454707, Int.ofNat 17481852, Int.negSucc 46671384, Int.ofNat 243598347, Int.negSucc 1827828512, Int.ofNat 7457280619, Int.negSucc 20485440778,
    Int.ofNat 33234014903, Int.negSucc 10232698945, Int.negSucc 86754416552, Int.ofNat 232855668427, Int.negSucc 339329431858, Int.ofNat 352086053134, Int.negSucc 307641499387, Int.ofNat 268360174952
],
  [
    Int.ofNat 1174242469198, Int.ofNat 771916842929, Int.negSucc 3661435738837, Int.negSucc 8192176598, Int.ofNat 4150095206926, Int.negSucc 2329858715822, Int.negSucc 1627065725982, Int.ofNat 2232153744016,
    Int.negSucc 417043450370, Int.negSucc 653530715160, Int.ofNat 466351299173, Int.negSucc 63177690030, Int.negSucc 69017957669, Int.ofNat 47391987892, Int.negSucc 15687064068, Int.ofNat 3261305492,
    Int.negSucc 437813515, Int.ofNat 35367489, Int.negSucc 1214874, Int.ofNat 52958, Int.negSucc 99460, Int.negSucc 185562, Int.negSucc 130448, Int.negSucc 51073,
    Int.ofNat 199987, Int.ofNat 226821, Int.negSucc 95121, Int.negSucc 158343, Int.negSucc 35156, Int.ofNat 8742, Int.ofNat 161610, Int.ofNat 115564,
    Int.negSucc 200909, Int.negSucc 61963, Int.ofNat 179790, Int.negSucc 433001, Int.negSucc 792507, Int.ofNat 1058166, Int.ofNat 3192592, Int.ofNat 591072,
    Int.negSucc 5768517, Int.negSucc 7215247, Int.negSucc 1746487, Int.ofNat 38752803, Int.negSucc 275891364, Int.ofNat 1961082113, Int.negSucc 8753445551, Int.ofNat 27045045760,
    Int.negSucc 55779574728, Int.ofNat 64578284938, Int.negSucc 3173029246, Int.negSucc 132229446272, Int.ofNat 266701104324, Int.negSucc 327479535578, Int.ofNat 324368842550, Int.negSucc 308169299105
],
  [
    Int.negSucc 516110304710, Int.negSucc 981949877683, Int.ofNat 2184390992512, Int.ofNat 1164410660577, Int.negSucc 3313781527082, Int.ofNat 635831414356, Int.ofNat 2142438548217, Int.negSucc 1488803993713,
    Int.negSucc 308981649875, Int.ofNat 776124902929, Int.negSucc 301807298900, Int.negSucc 55764382052, Int.ofNat 100405061577, Int.negSucc 47439514438, Int.ofNat 13162344891, Int.negSucc 2389333367,
    Int.ofNat 283505350, Int.negSucc 19692877, Int.ofNat 174586, Int.negSucc 884719, Int.negSucc 942945, Int.negSucc 254440, Int.ofNat 487959, Int.ofNat 788928,
    Int.ofNat 717792, Int.negSucc 446007, Int.negSucc 1167685, Int.ofNat 91045, Int.ofNat 754376, Int.negSucc 192743, Int.negSucc 287813, Int.ofNat 500600,
    Int.ofNat 248720, Int.negSucc 426884, Int.negSucc 49909, Int.ofNat 370968, Int.negSucc 939234, Int.negSucc 2213901, Int.ofNat 1209665, Int.ofNat 6856861,
    Int.ofNat 3486836, Int.negSucc 8848320, Int.negSucc 10960279, Int.negSucc 17055371, Int.ofNat 189046853, Int.negSucc 1270337541, Int.ofNat 6205180814, Int.negSucc 21120401066,
    Int.ofNat 50436969417, Int.negSucc 79933910732, Int.ofNat 70477126915, Int.ofNat 2056225465, Int.negSucc 103548161048, Int.ofNat 176394510027, Int.negSucc 206065336516, Int.ofNat 214015304105
],
  [
    Int.negSucc 6791659289, Int.ofNat 735860905124, Int.negSucc 641301820647, Int.negSucc 1337146425979, Int.ofNat 1692061678362, Int.ofNat 460665017802, Int.negSucc 1634766620817, Int.ofNat 571950107414,
    Int.ofNat 569497181784, Int.negSucc 559386059351, Int.ofNat 108850157356, Int.ofNat 96590734942, Int.negSucc 80317711852, Int.ofNat 30378670346, Int.negSucc 7129072957, Int.ofNat 1082289894,
    Int.negSucc 102381320, Int.ofNat 4573654, Int.ofNat 421017, Int.ofNat 992031, Int.ofNat 1137158, Int.ofNat 388128, Int.negSucc 495301, Int.negSucc 882650,
    Int.negSucc 929272, Int.ofNat 397623, Int.ofNat 1393825, Int.negSucc 23793, Int.negSucc 850999, Int.ofNat 217553, Int.ofNat 248785, Int.negSucc 635846,
    Int.negSucc 183627, Int.ofNat 523480, Int.negSucc 34576, Int.negSucc 205598, Int.ofNat 1487789, Int.ofNat 2008419, Int.negSucc 3028384, Int.negSucc 8201439,
    Int.negSucc 1062625, Int.ofNat 13887709, Int.ofNat 13520051, Int.negSucc 198222, Int.negSucc 76489573, Int.ofNat 459102494, Int.negSucc 2665450643, Int.ofNat 10479975059,
    Int.negSucc 29536339304, Int.ofNat 59009528478, Int.negSucc 79561156038, Int.ofNat 65345447069, Int.negSucc 17294261941, Int.negSucc 35496645668, Int.ofNat 71268894331, Int.negSucc 88722565360
],
  [
    Int.ofNat 224358260304, Int.negSucc 302760227244, Int.negSucc 296673997439, Int.ofNat 811682746038, Int.negSucc 250724510877, Int.negSucc 717127158255, Int.ofNat 689070183030, Int.ofNat 70791889524,
    Int.negSucc 424570003095, Int.ofNat 217635791763, Int.ofNat 21263660308, Int.negSucc 70592979810, Int.ofNat 35902999747, Int.negSucc 9587241776, Int.ofNat 1393635029, Int.negSucc 46567913,
    Int.negSucc 19845619, Int.ofNat 3851546, Int.negSucc 483900, Int.negSucc 593396, Int.negSucc 710245, Int.negSucc 270852, Int.ofNat 276764, Int.ofNat 527227,
    Int.ofNat 602667, Int.negSucc 199284, Int.negSucc 865529, Int.negSucc 15226, Int.ofNat 510962, Int.negSucc 130670, Int.negSucc 120995, Int.ofNat 408379,
    Int.ofNat 73997, Int.negSucc 329989, Int.ofNat 54748, Int.ofNat 43831, Int.negSucc 1053470, Int.negSucc 1023012, Int.ofNat 2440554, Int.ofNat 5098766,
    Int.negSucc 435616, Int.negSucc 9799369, Int.negSucc 8550110, Int.ofNat 7388594, Int.negSucc 5224034, Int.ofNat 88583845, Int.negSucc 20637284, Int.negSucc 1301394687,
    Int.ofNat 7501875323, Int.negSucc 23776548118, Int.ofNat 47792017303, Int.negSucc 64540945943, Int.ofNat 60537406367, Int.negSucc 39830210776, Int.ofNat 17491012721, Int.negSucc 3837919765
]
]

def cd_LL_l2a_c7_fst_M : List (List Int) := cd_LL_l2a_c7_fst_p0 ++ cd_LL_l2a_c7_fst_p1 ++ cd_LL_l2a_c7_fst_p2 ++ cd_LL_l2a_c7_fst_p3 ++ cd_LL_l2a_c7_fst_p4 ++ cd_LL_l2a_c7_fst_p5 ++ cd_LL_l2a_c7_fst_p6
def cd_LL_l2a_c7_fst : List (List Int) × Nat := (cd_LL_l2a_c7_fst_M, 2114275453630789)

private def cd_LL_l2a_c7_snd_p0 : List (List Int) := [
  [
    Int.negSucc 30406, Int.ofNat 38458, Int.negSucc 53677, Int.ofNat 39773, Int.negSucc 24404, Int.ofNat 33827, Int.ofNat 31976, Int.ofNat 2104,
    Int.ofNat 56615, Int.negSucc 47430, Int.negSucc 48748, Int.ofNat 25269, Int.ofNat 20557, Int.negSucc 7060, Int.negSucc 5901, Int.ofNat 1672,
    Int.ofNat 1087, Int.negSucc 320, Int.negSucc 125, Int.ofNat 41, Int.ofNat 10, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12779, Int.ofNat 14565, Int.negSucc 22619, Int.ofNat 15194, Int.negSucc 10677, Int.ofNat 13934, Int.ofNat 12130, Int.ofNat 3530,
    Int.ofNat 22471, Int.negSucc 17873, Int.negSucc 19742, Int.ofNat 7548, Int.ofNat 9116, Int.negSucc 1656, Int.negSucc 2917, Int.ofNat 442,
    Int.ofNat 589, Int.negSucc 111, Int.negSucc 73, Int.ofNat 16, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59837, Int.ofNat 79557, Int.negSucc 105488, Int.ofNat 81960, Int.negSucc 47006, Int.ofNat 67255, Int.ofNat 66099, Int.negSucc 2274,
    Int.ofNat 114622, Int.negSucc 98339, Int.negSucc 97742, Int.ofNat 57175, Int.ofNat 39298, Int.negSucc 17075, Int.negSucc 10556, Int.ofNat 3924,
    Int.ofNat 1819, Int.negSucc 687, Int.negSucc 198, Int.ofNat 83, Int.ofNat 14, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56114, Int.negSucc 107653, Int.ofNat 97689, Int.negSucc 108323, Int.ofNat 35387, Int.negSucc 68921, Int.negSucc 89043, Int.ofNat 56841,
    Int.negSucc 134854, Int.ofNat 134847, Int.ofNat 107084, Int.negSucc 117127, Int.negSucc 26992, Int.ofNat 43130, Int.ofNat 874, Int.negSucc 9074,
    Int.ofNat 1033, Int.ofNat 1125, Int.negSucc 233, Int.negSucc 92, Int.ofNat 28, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33258, Int.ofNat 52170, Int.negSucc 58334, Int.ofNat 53124, Int.negSucc 24034, Int.ofNat 38789, Int.ofNat 43249, Int.negSucc 14428,
    Int.ofNat 70292, Int.negSucc 64914, Int.negSucc 58037, Int.ofNat 47060, Int.ofNat 19469, Int.negSucc 16015, Int.negSucc 3695, Int.ofNat 3479,
    Int.ofNat 352, Int.negSucc 497, Int.negSucc 9, Int.ofNat 49, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 149429, Int.negSucc 272858, Int.ofNat 260659, Int.negSucc 275303, Int.ofNat 97870, Int.negSucc 181089, Int.negSucc 225804, Int.ofNat 128489,
    Int.negSucc 347668, Int.ofNat 341268, Int.ofNat 278712, Int.negSucc 285347, Int.negSucc 76003, Int.ofNat 103514, Int.ofNat 6101, Int.negSucc 21909,
    Int.ofNat 1605, Int.ofNat 2795, Int.negSucc 445, Int.negSucc 240, Int.ofNat 57, Int.ofNat 14, Int.negSucc 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66949, Int.negSucc 84915, Int.ofNat 118179, Int.negSucc 87800, Int.ofNat 53671, Int.negSucc 74523, Int.negSucc 70600, Int.negSucc 4240,
    Int.negSucc 124853, Int.ofNat 104741, Int.ofNat 107446, Int.negSucc 56095, Int.negSucc 45192, Int.ofNat 15741, Int.ofNat 12930, Int.negSucc 3721,
    Int.negSucc 2375, Int.ofNat 709, Int.ofNat 274, Int.negSucc 92, Int.negSucc 21, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 104404, Int.negSucc 186005, Int.ofNat 182291, Int.negSucc 187935, Int.ofNat 69600, Int.negSucc 125702, Int.negSucc 153969, Int.ofNat 82097,
    Int.negSucc 239070, Int.ofNat 232457, Int.ofNat 192567, Int.negSucc 190456, Int.negSucc 54485, Int.ofNat 68519, Int.ofNat 5529, Int.negSucc 14550,
    Int.ofNat 737, Int.ofNat 1885, Int.negSucc 252, Int.negSucc 166, Int.ofNat 34, Int.ofNat 10, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p1 : List (List Int) := [
  [
    Int.ofNat 135988, Int.negSucc 197024, Int.ofNat 239128, Int.negSucc 201707, Int.ofNat 102560, Int.negSucc 155718, Int.negSucc 163498, Int.ofNat 32019,
    Int.negSucc 273924, Int.ofNat 244409, Int.ofNat 229701, Int.negSucc 161108, Int.negSucc 84471, Int.ofNat 52115, Int.ofNat 19560, Int.negSucc 11565,
    Int.negSucc 2790, Int.ofNat 1797, Int.ofNat 245, Int.negSucc 197, Int.negSucc 13, Int.ofNat 16, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 135851, Int.ofNat 260466, Int.negSucc 236511, Int.ofNat 262094, Int.negSucc 85715, Int.ofNat 166830, Int.ofNat 215440, Int.negSucc 137343,
    Int.ofNat 326346, Int.negSucc 326255, Int.negSucc 259175, Int.ofNat 283251, Int.ofNat 65397, Int.negSucc 104284, Int.negSucc 2160, Int.ofNat 21943,
    Int.negSucc 2487, Int.negSucc 2721, Int.ofNat 562, Int.ofNat 223, Int.negSucc 67, Int.negSucc 12, Int.ofNat 5, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 175890, Int.ofNat 257226, Int.negSucc 309203, Int.ofNat 263169, Int.negSucc 132024, Int.ofNat 201832, Int.ofNat 213430, Int.negSucc 45375,
    Int.ofNat 356279, Int.negSucc 319209, Int.negSucc 298216, Int.ofNat 212978, Int.ofNat 108542, Int.negSucc 69369, Int.negSucc 24646, Int.ofNat 15349,
    Int.ofNat 3411, Int.negSucc 2359, Int.negSucc 287, Int.ofNat 256, Int.ofNat 14, Int.negSucc 20, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 59281, Int.negSucc 118466, Int.ofNat 103026, Int.negSucc 118946, Int.ofNat 36138, Int.negSucc 73650, Int.negSucc 97947, Int.ofNat 67891,
    Int.negSucc 146388, Int.ofNat 148569, Int.ofNat 115340, Int.negSucc 132841, Int.negSucc 27103, Int.ofNat 49451, Int.negSucc 370, Int.negSucc 10360,
    Int.ofNat 1483, Int.ofNat 1257, Int.negSucc 306, Int.negSucc 99, Int.ofNat 35, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81178, Int.negSucc 120098, Int.ofNat 142654, Int.negSucc 122774, Int.ofNat 60569, Int.negSucc 93395, Int.negSucc 99634, Int.ofNat 23228,
    Int.negSucc 165576, Int.ofNat 149105, Int.ofNat 138279, Int.negSucc 100949, Int.negSucc 49683, Int.ofNat 33149, Int.ofNat 10997, Int.negSucc 7309,
    Int.negSucc 1459, Int.ofNat 1109, Int.ofNat 115, Int.negSucc 118, Int.negSucc 4, Int.ofNat 9, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 15583, Int.ofNat 31964, Int.negSucc 27052, Int.ofNat 32050, Int.negSucc 9283, Int.ofNat 19506, Int.ofNat 26421, Int.negSucc 19208,
    Int.ofNat 39162, Int.negSucc 40115, Int.negSucc 30703, Int.ofNat 36501, Int.ofNat 6879, Int.negSucc 13674, Int.ofNat 321, Int.ofNat 2857,
    Int.negSucc 458, Int.negSucc 342, Int.ofNat 90, Int.ofNat 26, Int.negSucc 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 21027, Int.ofNat 31360, Int.negSucc 36942, Int.ofNat 32041, Int.negSucc 15623, Int.ofNat 24236, Int.ofNat 26014, Int.negSucc 6432,
    Int.ofNat 43097, Int.negSucc 38946, Int.negSucc 35935, Int.ofNat 26631, Int.ofNat 12794, Int.negSucc 8792, Int.negSucc 2780, Int.ofNat 1934,
    Int.ofNat 357, Int.negSucc 290, Int.negSucc 26, Int.ofNat 30, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2867, Int.negSucc 5957, Int.ofNat 4975, Int.negSucc 5969, Int.ofNat 1688, Int.negSucc 3602, Int.negSucc 4923, Int.ofNat 3658,
    Int.negSucc 7268, Int.ofNat 7478, Int.ofNat 5685, Int.negSucc 6861, Int.negSucc 1243, Int.ofNat 2577, Int.negSucc 79, Int.negSucc 538,
    Int.ofNat 90, Int.ofNat 64, Int.negSucc 17, Int.negSucc 4, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p2 : List (List Int) := [
  [
    Int.ofNat 3573, Int.negSucc 5359, Int.ofNat 6277, Int.negSucc 5473, Int.ofNat 2647, Int.negSucc 4124, Int.negSucc 4445, Int.ofNat 1141,
    Int.negSucc 7348, Int.ofNat 6657, Int.ofNat 6121, Int.negSucc 4582, Int.negSucc 2165, Int.ofNat 1518, Int.ofNat 464, Int.negSucc 333,
    Int.negSucc 58, Int.ofNat 49, Int.ofNat 4, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 393, Int.ofNat 820, Int.negSucc 683, Int.ofNat 821, Int.negSucc 231, Int.ofNat 495, Int.ofNat 677, Int.negSucc 506,
    Int.ofNat 1000, Int.negSucc 1029, Int.negSucc 781, Int.ofNat 946, Int.ofNat 170, Int.negSucc 355, Int.ofNat 11, Int.ofNat 74,
    Int.negSucc 12, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 432, Int.ofNat 651, Int.negSucc 759, Int.ofNat 664, Int.negSucc 319, Int.ofNat 499, Int.ofNat 539, Int.negSucc 142,
    Int.ofNat 891, Int.negSucc 808, Int.negSucc 741, Int.ofNat 559, Int.ofNat 261, Int.negSucc 185, Int.negSucc 55, Int.ofNat 40,
    Int.ofNat 6, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41, Int.negSucc 86, Int.ofNat 72, Int.negSucc 86, Int.ofNat 24, Int.negSucc 52, Int.negSucc 71, Int.ofNat 53,
    Int.negSucc 105, Int.ofNat 108, Int.ofNat 82, Int.negSucc 99, Int.negSucc 18, Int.ofNat 37, Int.negSucc 1, Int.negSucc 7,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39, Int.negSucc 59, Int.ofNat 68, Int.negSucc 60, Int.ofNat 28, Int.negSucc 45, Int.negSucc 49, Int.ofNat 13,
    Int.negSucc 80, Int.ofNat 73, Int.ofNat 67, Int.negSucc 50, Int.negSucc 23, Int.ofNat 16, Int.ofNat 5, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 7, Int.negSucc 2, Int.ofNat 4, Int.ofNat 5, Int.negSucc 4,
    Int.ofNat 8, Int.negSucc 9, Int.negSucc 6, Int.ofNat 8, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 4, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 5, Int.negSucc 5, Int.negSucc 4, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p3 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l2a_c7_snd_M : List (List Int) := cd_LL_l2a_c7_snd_p0 ++ cd_LL_l2a_c7_snd_p1 ++ cd_LL_l2a_c7_snd_p2 ++ cd_LL_l2a_c7_snd_p3 ++ cd_LL_l2a_c7_snd_p4 ++ cd_LL_l2a_c7_snd_p5 ++ cd_LL_l2a_c7_snd_p6
def cd_LL_l2a_c7_snd : List (List Int) × Nat := (cd_LL_l2a_c7_snd_M, 2712483760)

def cd_LL_l2a_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l2a_c7_fst, cd_LL_l2a_c7_snd)
theorem cert_cd_LL_l2a_c7 :
    bTube2DPairEq (fBuildCdChunk true true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l2a_c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
