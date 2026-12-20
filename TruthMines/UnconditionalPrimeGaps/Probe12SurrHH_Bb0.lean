import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 1577134587503, Int.negSucc 2468430275598, Int.ofNat 721744151027, Int.ofNat 1310266034432, Int.negSucc 2770989229968, Int.ofNat 3123755942507, Int.negSucc 2363111114718, Int.ofNat 947681080921,
    Int.ofNat 476891098868, Int.negSucc 1395320569688, Int.ofNat 1616673427149, Int.negSucc 1275233314253, Int.ofNat 682441616780, Int.negSucc 140064826469, Int.negSucc 183991829191, Int.ofNat 276614810741,
    Int.negSucc 221919450676, Int.ofNat 121955580336, Int.negSucc 43259241007, Int.ofNat 5009575359, Int.ofNat 3894752646, Int.negSucc 1545945265, Int.negSucc 856712746, Int.ofNat 791387482,
    Int.ofNat 120238636, Int.negSucc 413481123, Int.ofNat 85809944, Int.ofNat 214660959, Int.negSucc 168998658, Int.negSucc 44286767, Int.ofNat 144743291, Int.negSucc 70826360,
    Int.negSucc 44564215, Int.ofNat 77487924, Int.negSucc 27018999, Int.negSucc 29286868, Int.ofNat 37562085, Int.negSucc 8773005, Int.negSucc 17119288, Int.ofNat 17479188,
    Int.negSucc 2291755, Int.negSucc 8639504, Int.ofNat 7717295, Int.negSucc 388908, Int.negSucc 3823719, Int.ofNat 2745432, Int.ofNat 7608, Int.negSucc 1418600,
    Int.ofNat 641128, Int.ofNat 316268, Int.negSucc 370930, Int.negSucc 106892, Int.ofNat 692977, Int.ofNat 88853, Int.negSucc 691979, Int.ofNat 72365,
    Int.ofNat 43969, Int.negSucc 212890, Int.ofNat 355898, Int.ofNat 8567, Int.negSucc 211942, Int.ofNat 290857, Int.negSucc 33380, Int.negSucc 238822,
    Int.ofNat 135370, Int.negSucc 9133, Int.negSucc 86142, Int.ofNat 89476, Int.negSucc 16432, Int.negSucc 12895, Int.ofNat 23580, Int.negSucc 15870,
    Int.ofNat 5561, Int.negSucc 1867, Int.negSucc 197, Int.ofNat 85, Int.negSucc 58, Int.negSucc 22, Int.ofNat 25, Int.negSucc 14
],
  [
    Int.ofNat 6593351195003, Int.negSucc 11625069210979, Int.ofNat 7538786674311, Int.negSucc 2448746549638, Int.negSucc 1884193010852, Int.ofNat 4202248776977, Int.negSucc 4197292582710, Int.ofNat 2482781706843,
    Int.negSucc 168480861379, Int.negSucc 1699541149792, Int.ofNat 2548552497317, Int.negSucc 2381525778083, Int.ofNat 1599674521239, Int.negSucc 703086387013, Int.ofNat 45312335366, Int.ofNat 259889205626,
    Int.negSucc 288009284021, Int.ofNat 187135009676, Int.negSucc 78290887818, Int.ofNat 14944272740, Int.ofNat 4488261419, Int.negSucc 3009361054, Int.negSucc 946785835, Int.ofNat 1374488925,
    Int.ofNat 7586558, Int.negSucc 657125514, Int.ofNat 209847002, Int.ofNat 337567405, Int.negSucc 322082577, Int.negSucc 46805247, Int.ofNat 262787507, Int.negSucc 153462190,
    Int.negSucc 67352863, Int.ofNat 149682436, Int.negSucc 62330020, Int.negSucc 52880226, Int.ofNat 77797966, Int.negSucc 21414736, Int.negSucc 35656295, Int.ofNat 39747578,
    Int.negSucc 6954902, Int.negSucc 19542613, Int.ofNat 19217202, Int.negSucc 2352763, Int.negSucc 8682594, Int.ofNat 7283034, Int.negSucc 938946, Int.negSucc 2879999,
    Int.ofNat 1546462, Int.ofNat 383089, Int.negSucc 177188, Int.negSucc 823938, Int.ofNat 1391514, Int.ofNat 857777, Int.negSucc 2222947, Int.ofNat 411463,
    Int.ofNat 754046, Int.negSucc 1427796, Int.ofNat 950029, Int.ofNat 796490, Int.negSucc 1265058, Int.ofNat 572559, Int.ofNat 604760, Int.negSucc 982568,
    Int.ofNat 181004, Int.ofNat 402037, Int.negSucc 463269, Int.ofNat 163650, Int.ofNat 163897, Int.negSucc 211472, Int.ofNat 128045, Int.negSucc 20685,
    Int.negSucc 39718, Int.ofNat 46636, Int.negSucc 34678, Int.ofNat 18786, Int.negSucc 8633, Int.ofNat 3331, Int.negSucc 1127, Int.ofNat 337
],
  [
    Int.ofNat 9758915710780, Int.negSucc 17570094953889, Int.ofNat 12427190701821, Int.negSucc 5879491344089, Int.ofNat 33004248630, Int.ofNat 3545110558398, Int.negSucc 4360794699211, Int.ofNat 2998773320421,
    Int.negSucc 671794618331, Int.negSucc 1404784862134, Int.ofNat 2495502156229, Int.negSucc 2497953407175, Int.ofNat 1779992478773, Int.negSucc 863393345644, Int.ofNat 146627415246, Int.ofNat 216799628690,
    Int.negSucc 282008434451, Int.ofNat 195552373783, Int.negSucc 87007854351, Int.ofNat 19333700490, Int.ofNat 3520624013, Int.negSucc 3275087994, Int.negSucc 734765598, Int.ofNat 1424641145,
    Int.negSucc 88763339, Int.negSucc 647956879, Int.ofNat 252781499, Int.ofNat 315715793, Int.negSucc 336727640, Int.negSucc 26293719, Int.ofNat 260635427, Int.negSucc 165372184,
    Int.negSucc 58168587, Int.ofNat 150725684, Int.negSucc 68375273, Int.negSucc 49553658, Int.ofNat 78970807, Int.negSucc 23718145, Int.negSucc 35153343, Int.ofNat 40825665,
    Int.negSucc 7761264, Int.negSucc 19953142, Int.ofNat 20138059, Int.negSucc 2711824, Int.negSucc 9076434, Int.ofNat 7898253, Int.negSucc 1228788, Int.negSucc 3045869,
    Int.ofNat 1851961, Int.ofNat 197722, Int.negSucc 97789, Int.negSucc 776146, Int.ofNat 1227299, Int.ofNat 1021795, Int.negSucc 2322976, Int.ofNat 358975,
    Int.ofNat 994320, Int.negSucc 1657505, Int.ofNat 903132, Int.ofNat 1109738, Int.negSucc 1493466, Int.ofNat 463987, Int.ofNat 888827, Int.negSucc 1126061,
    Int.ofNat 77926, Int.ofNat 596806, Int.negSucc 558486, Int.ofNat 116497, Int.ofNat 275579, Int.negSucc 299061, Int.ofNat 156836, Int.negSucc 5173,
    Int.negSucc 71356, Int.ofNat 74973, Int.negSucc 53169, Int.ofNat 28610, Int.negSucc 13064, Int.ofNat 5073, Int.negSucc 1731, Int.ofNat 524
],
  [
    Int.ofNat 1457979245495, Int.negSucc 2008474984086, Int.negSucc 288178173071, Int.ofNat 2912301757470, Int.negSucc 4694151082882, Int.ofNat 4909515594703, Int.negSucc 3573449291936, Int.ofNat 1348990218433,
    Int.ofNat 838531314078, Int.negSucc 2248631569692, Int.ofNat 2604619342432, Int.negSucc 2101413118197, Int.ofNat 1198310624081, Int.negSucc 349419186847, Int.negSucc 182159214723, Int.ofNat 362822945216,
    Int.negSucc 309767795834, Int.ofNat 174916148881, Int.negSucc 62386102566, Int.ofNat 6307716951, Int.ofNat 6604967017, Int.negSucc 2541588898, Int.negSucc 1451616124, Int.ofNat 1370742386,
    Int.ofNat 180378135, Int.negSucc 723309742, Int.ofNat 173052570, Int.ofNat 378403351, Int.negSucc 327999962, Int.negSucc 55672198, Int.ofNat 266174263, Int.negSucc 152980381,
    Int.negSucc 64972612, Int.ofNat 147031608, Int.negSucc 64949021, Int.negSucc 46435186, Int.ofNat 74426913, Int.negSucc 24869230, Int.negSucc 29267131, Int.ofNat 36613186,
    Int.negSucc 8889011, Int.negSucc 15479444, Int.ofNat 17022985, Int.negSucc 2994813, Int.negSucc 7105742, Int.ofNat 6342841, Int.negSucc 841429, Int.negSucc 2724710,
    Int.ofNat 1587581, Int.ofNat 515342, Int.negSucc 828408, Int.negSucc 197533, Int.ofNat 1572598, Int.negSucc 906, Int.negSucc 1517733, Int.ofNat 414637,
    Int.negSucc 20578, Int.negSucc 530373, Int.ofNat 942360, Int.negSucc 100951, Int.negSucc 528041, Int.ofNat 762969, Int.negSucc 145427, Int.negSucc 557345,
    Int.ofNat 391858, Int.negSucc 60854, Int.negSucc 210120, Int.ofNat 242602, Int.negSucc 71448, Int.negSucc 22905, Int.ofNat 62219, Int.negSucc 48507,
    Int.ofNat 21779, Int.negSucc 8371, Int.ofNat 915, Int.ofNat 157, Int.negSucc 337, Int.ofNat 121, Int.negSucc 29, Int.ofNat 2
],
  [
    Int.ofNat 4780944087647, Int.negSucc 8082485165202, Int.ofNat 4241428170189, Int.ofNat 449518033738, Int.negSucc 4256527325358, Int.ofNat 5973464908378, Int.negSucc 5363991253334, Int.ofNat 3117064865197,
    Int.negSucc 400221404754, Int.negSucc 1716541727176, Int.ofNat 2673663441629, Int.negSucc 2514180085431, Int.ofNat 1688521236792, Int.negSucc 738363803505, Int.ofNat 41766972119, Int.ofNat 280576791072,
    Int.negSucc 308995345846, Int.ofNat 200573478911, Int.negSucc 83770640913, Int.ofNat 15592426535, Int.ofNat 5400457781, Int.negSucc 3676463941, Int.negSucc 875296621, Int.ofNat 1557653623,
    Int.negSucc 94276375, Int.negSucc 702834525, Int.ofNat 292450869, Int.ofNat 317616444, Int.negSucc 365249973, Int.negSucc 1089366, Int.ofNat 257943894, Int.negSucc 181521678,
    Int.negSucc 41635047, Int.ofNat 148431247, Int.negSucc 79001129, Int.negSucc 38473018, Int.ofNat 77097251, Int.negSucc 30294005, Int.negSucc 28076451, Int.ofNat 39219003,
    Int.negSucc 10919349, Int.negSucc 16260087, Int.ofNat 19056328, Int.negSucc 3910374, Int.negSucc 7790046, Int.ofNat 7539559, Int.negSucc 1444129, Int.negSucc 2943903,
    Int.ofNat 2053642, Int.ofNat 192137, Int.negSucc 586503, Int.negSucc 221398, Int.ofNat 1308767, Int.ofNat 351955, Int.negSucc 1805364, Int.ofNat 361053,
    Int.ofNat 482132, Int.negSucc 1016244, Int.ofNat 851668, Int.ofNat 510512, Int.negSucc 955778, Int.ofNat 546999, Int.ofNat 377707, Int.negSucc 806085,
    Int.ofNat 196611, Int.ofNat 285825, Int.negSucc 370613, Int.ofNat 154566, Int.ofNat 121992, Int.negSucc 169785, Int.ofNat 107245, Int.negSucc 19896,
    Int.negSucc 31984, Int.ofNat 38555, Int.negSucc 29126, Int.ofNat 15855, Int.negSucc 7302, Int.ofNat 2814, Int.negSucc 947, Int.ofNat 281
],
  [
    Int.ofNat 9116330384981, Int.negSucc 16625116500662, Int.ofNat 12320474064708, Int.negSucc 6665389024042, Int.ofNat 1307773532405, Int.ofNat 2414191569138, Int.negSucc 3904418896003, Int.ofNat 3399474923810,
    Int.negSucc 1722252049507, Int.negSucc 146958101138, Int.ofNat 1469004755843, Int.negSucc 1951560016372, Int.ofNat 1718968441560, Int.negSucc 1120622942633, Int.ofNat 508250164923, Int.negSucc 91171548705,
    Int.negSucc 91274335388, Int.ofNat 110350961413, Int.negSucc 63989705846, Int.ofNat 19425110750, Int.ofNat 812579417, Int.negSucc 2988743857, Int.ofNat 5882379, Int.ofNat 1160544308,
    Int.negSucc 316900912, Int.negSucc 469987543, Int.ofNat 314770384, Int.ofNat 199611726, Int.negSucc 337097273, Int.ofNat 57634603, Int.ofNat 213039420, Int.negSucc 196187569,
    Int.negSucc 3828539, Int.ofNat 134481589, Int.negSucc 93152436, Int.negSucc 22276752, Int.ofNat 76267551, Int.negSucc 38988489, Int.negSucc 23488620, Int.ofNat 42686795,
    Int.negSucc 16074294, Int.negSucc 15633928, Int.ofNat 22421753, Int.negSucc 6780314, Int.negSucc 7850362, Int.ofNat 9344545, Int.negSucc 2806458, Int.negSucc 2885935,
    Int.ofNat 2562605, Int.negSucc 117339, Int.negSucc 342928, Int.negSucc 497999, Int.ofNat 1407985, Int.ofNat 595240, Int.negSucc 2371357, Int.ofNat 727312,
    Int.ofNat 790588, Int.negSucc 1707759, Int.ofNat 1185835, Int.ofNat 904355, Int.negSucc 1578085, Int.ofNat 687652, Int.ofNat 753044, Int.negSucc 1204431,
    Int.ofNat 235863, Int.ofNat 534341, Int.negSucc 599105, Int.ofNat 195500, Int.ofNat 227179, Int.negSucc 297763, Int.ofNat 177155, Int.negSucc 26250,
    Int.negSucc 59361, Int.ofNat 70991, Int.negSucc 52966, Int.ofNat 29504, Int.negSucc 13792, Int.ofNat 5475, Int.negSucc 1902, Int.ofNat 585
],
  [
    Int.ofNat 1725091976151, Int.negSucc 2854747957849, Int.ofNat 1306130724359, Int.ofNat 588961436762, Int.negSucc 2121675776057, Int.ofNat 2779266528941, Int.negSucc 2436003064256, Int.ofNat 1358402142860,
    Int.negSucc 41826905033, Int.negSucc 1026013086739, Int.ofNat 1556751870163, Int.negSucc 1529656918231, Int.ofNat 1130584618549, Int.negSucc 618735911320, Int.ofNat 200238779320, Int.ofNat 35377480656,
    Int.negSucc 105851458301, Int.ofNat 82947249506, Int.negSucc 36773514376, Int.ofNat 5698867147, Int.ofNat 4014346667, Int.negSucc 2244786744, Int.negSucc 766241402, Int.ofNat 1172928238,
    Int.negSucc 78689287, Int.negSucc 563197152, Int.ofNat 270048066, Int.ofNat 247893863, Int.negSucc 341875265, Int.ofNat 49041779, Int.ofNat 211624636, Int.negSucc 192842185,
    Int.ofNat 1604677, Int.ofNat 126869576, Int.negSucc 94769026, Int.negSucc 12391572, Int.ofNat 69328990, Int.negSucc 42281245, Int.negSucc 14501276, Int.ofNat 37301538,
    Int.negSucc 17913998, Int.negSucc 10206970, Int.ofNat 19101592, Int.negSucc 7340276, Int.negSucc 5800150, Int.ofNat 8091194, Int.negSucc 2707294, Int.negSucc 2688430,
    Int.ofNat 2694790, Int.negSucc 82642, Int.negSucc 1074854, Int.ofNat 375890, Int.ofNat 1430761, Int.negSucc 378072, Int.negSucc 1442015, Int.ofNat 604487,
    Int.negSucc 15444, Int.negSucc 650625, Int.ofNat 1034382, Int.ofNat 6313, Int.negSucc 717103, Int.ofNat 761170, Int.ofNat 6704, Int.negSucc 697799,
    Int.ofNat 372957, Int.ofNat 85899, Int.negSucc 309962, Int.ofNat 228861, Int.ofNat 18658, Int.negSucc 113819, Int.ofNat 102584, Int.negSucc 42202,
    Int.negSucc 7397, Int.ofNat 21961, Int.negSucc 20505, Int.ofNat 12314, Int.negSucc 6082, Int.ofNat 2480, Int.negSucc 875, Int.ofNat 272
],
  [
    Int.negSucc 467983244198, Int.ofNat 1419104068196, Int.negSucc 2651370183888, Int.ofNat 4079071342149, Int.negSucc 5058329470815, Int.ofNat 5133182091812, Int.negSucc 4217288039130, Int.ofNat 2602916963768,
    Int.negSucc 807314566850, Int.negSucc 657933449251, Int.ofNat 1481947907299, Int.negSucc 1632708387049, Int.ofNat 1304382476784, Int.negSucc 784043022476, Int.ofNat 315884099193, Int.negSucc 24273831035,
    Int.negSucc 87050813644, Int.ofNat 84116172224, Int.negSucc 42292764323, Int.ofNat 8686439497, Int.ofNat 3968257066, Int.negSucc 3196379376, Int.negSucc 238177252, Int.ofNat 1247523414,
    Int.negSucc 312543946, Int.negSucc 497691308, Int.ofNat 358979392, Int.ofNat 167830740, Int.negSucc 353401733, Int.ofNat 108407347, Int.ofNat 179854572, Int.negSucc 209862364,
    Int.ofNat 34344334, Int.ofNat 114412119, Int.negSucc 106691496, Int.ofNat 4013596, Int.ofNat 64916218, Int.negSucc 49299335, Int.negSucc 6725019, Int.ofNat 35962703,
    Int.negSucc 21478244, Int.negSucc 6863396, Int.ofNat 18770407, Int.negSucc 8945436, Int.negSucc 4629577, Int.ofNat 8102261, Int.negSucc 3234597, Int.negSucc 2426968,
    Int.ofNat 2830496, Int.negSucc 184657, Int.negSucc 1220928, Int.ofNat 610298, Int.ofNat 1477726, Int.negSucc 726338, Int.negSucc 1272927, Int.ofNat 714307,
    Int.negSucc 238871, Int.negSucc 428919, Int.ofNat 1069700, Int.negSucc 271352, Int.negSucc 515056, Int.ofNat 837411, Int.negSucc 241747, Int.negSucc 572655,
    Int.ofNat 462615, Int.negSucc 69579, Int.negSucc 234758, Int.ofNat 269434, Int.negSucc 70388, Int.negSucc 49090, Int.ofNat 83593, Int.negSucc 56265,
    Int.ofNat 17093, Int.ofNat 1187, Int.negSucc 7348, Int.ofNat 5544, Int.negSucc 3086, Int.ofNat 1326, Int.negSucc 479, Int.ofNat 150
]
]

private def st_HH_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 5479673469555, Int.negSucc 10006945623264, Int.ofNat 7397670283899, Int.negSucc 3806127113787, Int.ofNat 141103245159, Int.ofNat 2722369339429, Int.negSucc 4205956742484, Int.ofNat 4191999133208,
    Int.negSucc 3020888532574, Int.ofNat 1320800649224, Int.ofNat 254459885559, Int.negSucc 1261221948013, Int.ofNat 1576513537765, Int.negSucc 1355287804513, Int.ofNat 884679379146, Int.negSucc 426254029675,
    Int.ofNat 121948734616, Int.ofNat 12798389800, Int.negSucc 36522326055, Int.ofNat 18607866471, Int.negSucc 1644934178, Int.negSucc 3086604845, Int.ofNat 1036075576, Int.ofNat 889984091,
    Int.negSucc 681925229, Int.negSucc 229704134, Int.ofNat 439005089, Int.ofNat 148720, Int.negSucc 328277492, Int.ofNat 198005145, Int.ofNat 115622513, Int.negSucc 229165401,
    Int.ofNat 87278482, Int.ofNat 91463888, Int.negSucc 122858375, Int.ofNat 27250476, Int.ofNat 59400083, Int.negSucc 58031375, Int.ofNat 555848, Int.ofNat 37227626,
    Int.negSucc 26164709, Int.negSucc 5665651, Int.ofNat 21489785, Int.negSucc 11552407, Int.negSucc 4721181, Int.ofNat 10028411, Int.negSucc 4742650, Int.negSucc 2444319,
    Int.ofNat 3606225, Int.negSucc 802050, Int.negSucc 782965, Int.ofNat 526683, Int.ofNat 1117356, Int.negSucc 236499, Int.negSucc 1791164, Int.ofNat 814593,
    Int.ofNat 494262, Int.negSucc 1324137, Int.ofNat 1084034, Int.ofNat 679880, Int.negSucc 1313958, Int.ofNat 593500, Int.ofNat 600232, Int.negSucc 1046080,
    Int.ofNat 207814, Int.ofNat 492457, Int.negSucc 533787, Int.ofNat 160251, Int.ofNat 234948, Int.negSucc 298586, Int.ofNat 171533, Int.negSucc 18899,
    Int.negSucc 67854, Int.ofNat 78883, Int.negSucc 58502, Int.ofNat 32880, Int.negSucc 15459, Int.ofNat 6201, Int.negSucc 2173, Int.ofNat 674
],
  [
    Int.ofNat 1226072353837, Int.negSucc 2616936930316, Int.ofNat 2930414914929, Int.negSucc 2977941448942, Int.ofNat 2407436088792, Int.negSucc 1192195062719, Int.negSucc 314878701525, Int.ofNat 1566764228295,
    Int.negSucc 2121615789580, Int.ofNat 1866708693288, Int.negSucc 1042330765824, Int.ofNat 76838114079, Int.ofNat 645810761753, Int.negSucc 946999205865, Int.ofNat 873359238586, Int.negSucc 602062736899,
    Int.ofNat 314737368392, Int.negSucc 115782990592, Int.ofNat 21239794882, Int.ofNat 4233443406, Int.negSucc 2833425429, Int.negSucc 858823876, Int.ofNat 883820108, Int.ofNat 316455032,
    Int.negSucc 511063990, Int.negSucc 54889255, Int.ofNat 329405558, Int.negSucc 60753186, Int.negSucc 250747814, Int.ofNat 212819388, Int.ofNat 52184118, Int.negSucc 203896038,
    Int.ofNat 116554533, Int.ofNat 55884549, Int.negSucc 120313626, Int.ofNat 49878501, Int.ofNat 42649924, Int.negSucc 62339920, Int.ofNat 15115983, Int.ofNat 29611609,
    Int.negSucc 30036987, Int.ofNat 2154589, Int.ofNat 18118251, Int.negSucc 13648372, Int.negSucc 1570144, Int.ofNat 8865728, Int.negSucc 5353028, Int.negSucc 1716081,
    Int.ofNat 3623444, Int.negSucc 837311, Int.negSucc 1325565, Int.ofNat 1121055, Int.ofNat 1335636, Int.negSucc 1224829, Int.negSucc 1109905, Int.ofNat 1051743,
    Int.negSucc 417650, Int.negSucc 515730, Int.ofNat 1296099, Int.negSucc 332082, Int.negSucc 686948, Int.ofNat 959611, Int.negSucc 212458, Int.negSucc 707571,
    Int.ofNat 540420, Int.negSucc 4500, Int.negSucc 331640, Int.ofNat 309218, Int.negSucc 37823, Int.negSucc 113676, Int.ofNat 127967, Int.negSucc 67476,
    Int.ofNat 5105, Int.ofNat 20373, Int.negSucc 23198, Int.ofNat 15484, Int.negSucc 8138, Int.ofNat 3526, Int.negSucc 1310, Int.ofNat 427
],
  [
    Int.negSucc 6400942352882, Int.ofNat 11758005361635, Int.negSucc 9023854096198, Int.ofNat 5593975993805, Int.negSucc 2579836023526, Int.ofNat 716439797750, Int.negSucc 113510637866, Int.ofNat 347788271267,
    Int.negSucc 793015562893, Int.ofNat 970843911146, Int.negSucc 735562780826, Int.ofNat 237069225612, Int.ofNat 257900821210, Int.negSucc 548732872775, Int.ofNat 587384339207, Int.negSucc 452809966502,
    Int.ofNat 266497483401, Int.negSucc 117609254831, Int.ofNat 35587454128, Int.negSucc 5853718118, Int.ofNat 762849997, Int.negSucc 1086783521, Int.ofNat 469096379, Int.ofNat 457039138,
    Int.negSucc 466314304, Int.negSucc 98221071, Int.ofNat 349293179, Int.negSucc 83912653, Int.negSucc 239023202, Int.ofNat 233957396, Int.ofNat 15971036, Int.negSucc 189717477,
    Int.ofNat 134858198, Int.ofNat 30198069, Int.negSucc 114953418, Int.ofNat 65664863, Int.ofNat 26087399, Int.negSucc 61358862, Int.ofNat 26929967, Int.ofNat 19169031,
    Int.negSucc 29511902, Int.ofNat 8788059, Int.ofNat 12349399, Int.negSucc 13103437, Int.ofNat 1065406, Int.ofNat 6661739, Int.negSucc 4944075, Int.negSucc 1207604,
    Int.ofNat 3430179, Int.negSucc 901130, Int.negSucc 1712194, Int.ofNat 1985081, Int.ofNat 981450, Int.negSucc 1982447, Int.negSucc 108940, Int.ofNat 689051,
    Int.negSucc 899358, Int.ofNat 492421, Int.ofNat 786914, Int.negSucc 866735, Int.ofNat 218247, Int.ofNat 664649, Int.negSucc 717967, Int.negSucc 106633,
    Int.ofNat 435165, Int.negSucc 312483, Int.negSucc 3420, Int.ofNat 218659, Int.negSucc 151091, Int.ofNat 41444, Int.ofNat 34895, Int.negSucc 51131,
    Int.ofNat 31073, Int.negSucc 13501, Int.ofNat 2301, Int.ofNat 914, Int.negSucc 1230, Int.ofNat 722, Int.negSucc 313, Int.ofNat 113
],
  [
    Int.negSucc 2488098002485, Int.ofNat 4475641845723, Int.negSucc 3267651844128, Int.ofNat 2048348832032, Int.negSucc 1483063632244, Int.ofNat 1805451255311, Int.negSucc 2698458768188, Int.ofNat 3513466290570,
    Int.negSucc 3667376273401, Int.ofNat 2962428171167, Int.negSucc 1650304446001, Int.ofNat 240523586248, Int.ofNat 795267710659, Int.negSucc 1238727135650, Int.ofNat 1160627420464, Int.negSucc 803542825581,
    Int.ofNat 417235679455, Int.negSucc 148142149162, Int.ofNat 21614466580, Int.ofNat 9639182287, Int.negSucc 4392236102, Int.negSucc 2391806604, Int.ofNat 2370387900, Int.ofNat 166970584,
    Int.negSucc 1072143696, Int.ofNat 274665587, Int.ofNat 470866248, Int.negSucc 333736285, Int.negSucc 174746218, Int.ofNat 340536754, Int.negSucc 86743993, Int.negSucc 186649081,
    Int.ofNat 193006560, Int.negSucc 11478564, Int.negSucc 118764051, Int.ofNat 90629625, Int.ofNat 11409315, Int.negSucc 64013485, Int.ofNat 35356672, Int.ofNat 15788534,
    Int.negSucc 31513606, Int.ofNat 10989406, Int.ofNat 12620871, Int.negSucc 14648503, Int.ofNat 1798468, Int.ofNat 7295616, Int.negSucc 6047873, Int.negSucc 657327,
    Int.ofNat 3545567, Int.negSucc 1373195, Int.negSucc 981067, Int.ofNat 1611914, Int.ofNat 632731, Int.negSucc 1441393, Int.negSucc 637780, Int.ofNat 863133,
    Int.negSucc 264148, Int.negSucc 349019, Int.ofNat 879953, Int.negSucc 98486, Int.negSucc 501971, Int.ofNat 539794, Int.negSucc 65535, Int.negSucc 522955,
    Int.ofNat 301472, Int.ofNat 99212, Int.negSucc 259551, Int.ofNat 184021, Int.ofNat 40695, Int.negSucc 133046, Int.ofNat 107932, Int.negSucc 38991,
    Int.negSucc 17101, Int.ofNat 33852, Int.negSucc 29797, Int.ofNat 18388, Int.negSucc 9236, Int.ofNat 3906, Int.negSucc 1427, Int.ofNat 459
],
  [
    Int.negSucc 1673771671946, Int.ofNat 2171694386761, Int.ofNat 707042075301, Int.negSucc 3712166870402, Int.ofNat 5224377731480, Int.negSucc 4452527129581, Int.ofNat 1794984588009, Int.ofNat 1470516629634,
    Int.negSucc 3926348251966, Int.ofNat 4724381089750, Int.negSucc 3887995194698, Int.ofNat 2119820304334, Int.negSucc 318472589221, Int.negSucc 876804311564, Int.ofNat 1286916076084, Int.negSucc 1110826345623,
    Int.ofNat 692968736450, Int.negSucc 310971665827, Int.ofNat 84013759131, Int.ofNat 865495090, Int.negSucc 10472008423, Int.ofNat 1322138491, Int.ofNat 2709698365, Int.negSucc 1052696301,
    Int.negSucc 788476411, Int.ofNat 650461467, Int.ofNat 222627874, Int.negSucc 430300982, Int.ofNat 876968, Int.ofNat 316841600, Int.negSucc 185353195, Int.negSucc 112984452,
    Int.ofNat 209651576, Int.negSucc 68192557, Int.negSucc 92870424, Int.ofNat 109092483, Int.negSucc 16653235, Int.negSucc 57196155, Int.ofNat 48557629, Int.ofNat 2537346,
    Int.negSucc 30416651, Int.ofNat 18292377, Int.ofNat 6792266, Int.negSucc 14757335, Int.ofNat 4909292, Int.ofNat 5292950, Int.negSucc 6198799, Int.ofNat 208291,
    Int.ofNat 3307834, Int.negSucc 1526103, Int.negSucc 1090887, Int.ofNat 2102628, Int.ofNat 357284, Int.negSucc 1978134, Int.ofNat 26043, Int.ofNat 793544,
    Int.negSucc 653175, Int.ofNat 173563, Int.ofNat 715490, Int.negSucc 431814, Int.negSucc 85117, Int.ofNat 434835, Int.negSucc 320197, Int.negSucc 249510,
    Int.ofNat 268278, Int.negSucc 36152, Int.negSucc 120600, Int.ofNat 142109, Int.ofNat 2499, Int.negSucc 81265, Int.ofNat 76931, Int.negSucc 32154,
    Int.negSucc 11894, Int.ofNat 27093, Int.negSucc 25235, Int.ofNat 16241, Int.negSucc 8447, Int.ofNat 3691, Int.negSucc 1390, Int.ofNat 460
],
  [
    Int.negSucc 10024617506612, Int.ofNat 17588781210811, Int.negSucc 11206660068102, Int.ofNat 3412961778136, Int.ofNat 2965757057176, Int.negSucc 6044204640133, Int.ofNat 5561921411221, Int.negSucc 2717579760000,
    Int.negSucc 642370478806, Int.ofNat 2970828996484, Int.negSucc 3612094023688, Int.ofNat 2830343294491, Int.negSucc 1404032954929, Int.ofNat 106631754581, Int.ofNat 636231699922, Int.negSucc 802233059548,
    Int.ofNat 615219386555, Int.negSucc 335370315861, Int.ofNat 124331274918, Int.negSucc 21899791778, Int.negSucc 5077541535, Int.ofNat 2953650040, Int.ofNat 1109476265, Int.negSucc 984832185,
    Int.negSucc 354770355, Int.ofNat 515654787, Int.ofNat 111790967, Int.negSucc 376801635, Int.ofNat 66789734, Int.ofNat 262165730, Int.negSucc 218839912, Int.negSucc 46076613,
    Int.ofNat 190246208, Int.negSucc 103068973, Int.negSucc 56689789, Int.ofNat 109607377, Int.negSucc 41963149, Int.negSucc 41199758, Int.ofNat 56104331, Int.negSucc 14419185,
    Int.negSucc 23139181, Int.ofNat 24750719, Int.negSucc 3174640, Int.negSucc 11364660, Int.ofNat 8296073, Int.ofNat 765183, Int.negSucc 4648260, Int.ofNat 1357262,
    Int.ofNat 2072479, Int.negSucc 1211187, Int.negSucc 1252972, Int.ofNat 2631822, Int.ofNat 74671, Int.negSucc 2776553, Int.ofNat 1200316, Int.ofNat 463192,
    Int.negSucc 1475781, Int.ofNat 1493838, Int.ofNat 331313, Int.negSucc 1448907, Int.ofNat 1080280, Int.ofNat 383491, Int.negSucc 1252832, Int.ofNat 496686,
    Int.ofNat 393819, Int.negSucc 649142, Int.ofNat 305115, Int.ofNat 181506, Int.negSucc 316163, Int.ofNat 210570, Int.negSucc 44211, Int.negSucc 59252,
    Int.ofNat 77528, Int.negSucc 58715, Int.ofNat 32467, Int.negSucc 14757, Int.ofNat 5609, Int.negSucc 1824, Int.ofNat 513, Int.negSucc 123
],
  [
    Int.negSucc 9553311465681, Int.ofNat 17209035197685, Int.negSucc 12267315485617, Int.ofNat 6166851179510, Int.negSucc 1028425847495, Int.negSucc 1733585974401, Int.ofNat 1915150864504, Int.negSucc 386734323390,
    Int.negSucc 1520363941723, Int.ofNat 2715903812495, Int.negSucc 2773797180327, Int.ofNat 1929902308993, Int.negSucc 764339446313, Int.negSucc 183971903764, Int.ofNat 655495949931, Int.negSucc 688153488234,
    Int.ofNat 482931427334, Int.negSucc 242994676635, Int.ofNat 80252940781, Int.negSucc 9844435347, Int.negSucc 4015174193, Int.ofNat 110300841, Int.ofNat 2185399795, Int.negSucc 721389076,
    Int.negSucc 831845432, Int.ofNat 688367969, Int.ofNat 200895860, Int.negSucc 522540254, Int.ofNat 138771347, Int.ofNat 281757774, Int.negSucc 280949708, Int.negSucc 582901,
    Int.ofNat 189531044, Int.negSucc 133941562, Int.negSucc 28627619, Int.ofNat 106435860, Int.negSucc 58594181, Int.negSucc 24915309, Int.ofNat 54075749, Int.negSucc 23425837,
    Int.negSucc 14717767, Int.ofNat 23793399, Int.negSucc 7702077, Int.negSucc 7628959, Int.ofNat 8355110, Int.negSucc 1220479, Int.negSucc 3540163, Int.ofNat 1855686,
    Int.ofNat 1194491, Int.negSucc 1231335, Int.negSucc 356884, Int.ofNat 2252681, Int.negSucc 705969, Int.negSucc 2054626, Int.ofNat 1152895, Int.ofNat 12663,
    Int.negSucc 670114, Int.ofNat 1154684, Int.negSucc 297375, Int.negSucc 543350, Int.ofNat 921125, Int.negSucc 330512, Int.negSucc 588263, Int.ofNat 533655,
    Int.negSucc 104864, Int.negSucc 249463, Int.ofNat 299580, Int.negSucc 74255, Int.negSucc 64789, Int.ofNat 96952, Int.negSucc 58854, Int.ofNat 11295,
    Int.ofNat 8042, Int.negSucc 11801, Int.ofNat 7479, Int.negSucc 3563, Int.ofNat 1303, Int.negSucc 373, Int.ofNat 82, Int.negSucc 9
],
  [
    Int.negSucc 4132950230614, Int.ofNat 6798690183242, Int.negSucc 3098375024003, Int.negSucc 1102884726214, Int.ofNat 3942395124684, Int.negSucc 4344716354462, Int.ofNat 2462857608548, Int.ofNat 546845407055,
    Int.negSucc 3218674393045, Int.ofNat 4511831689473, Int.negSucc 4200142126739, Int.ofNat 2785510534484, Int.negSucc 1084250391788, Int.negSucc 224657727074, Int.ofNat 852569605236, Int.negSucc 888551342090,
    Int.ofNat 614148108097, Int.negSucc 299289763135, Int.ofNat 89091079009, Int.negSucc 1554315943, Int.negSucc 11534008544, Int.ofNat 2199987495, Int.ofNat 3252686115, Int.negSucc 1908254298,
    Int.negSucc 656264639, Int.ofNat 1087761399, Int.negSucc 72921936, Int.negSucc 585169044, Int.ofNat 328287386, Int.ofNat 200474222, Int.negSucc 342626886, Int.ofNat 93034933,
    Int.ofNat 159939755, Int.negSucc 170175346, Int.ofNat 16542324, Int.ofNat 94706022, Int.negSucc 76872967, Int.negSucc 4230898, Int.ofNat 49588206, Int.negSucc 31961841,
    Int.negSucc 6234907, Int.ofNat 22556734, Int.negSucc 11459552, Int.negSucc 4671300, Int.ofNat 8663678, Int.negSucc 2972569, Int.negSucc 2865542, Int.ofNat 2641377,
    Int.ofNat 262343, Int.negSucc 1143217, Int.ofNat 488097, Int.ofNat 1504124, Int.negSucc 1027863, Int.negSucc 1444145, Int.ofNat 869004, Int.ofNat 88830,
    Int.negSucc 332358, Int.ofNat 640503, Int.negSucc 156054, Int.negSucc 158728, Int.ofNat 431697, Int.negSucc 301286, Int.negSucc 241179, Int.ofNat 246938,
    Int.negSucc 97531, Int.negSucc 52548, Int.ofNat 127461, Int.negSucc 37017, Int.negSucc 7544, Int.ofNat 19866, Int.negSucc 11892, Int.negSucc 812,
    Int.ofNat 734, Int.ofNat 560, Int.negSucc 2339, Int.ofNat 2315, Int.negSucc 1585, Int.ofNat 847, Int.negSucc 370, Int.ofNat 139
]
]

private def st_HH_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 7125913188752, Int.ofNat 12062930604536, Int.negSucc 6380666719733, Int.negSucc 556659208764, Int.ofNat 6183913082434, Int.negSucc 8719811483488, Int.ofNat 7819886355520, Int.negSucc 4507513920375,
    Int.ofNat 510077167903, Int.ofNat 2593906138446, Int.negSucc 3983364972722, Int.ofNat 3727513456213, Int.negSucc 2494671432367, Int.ofNat 1084588165409, Int.negSucc 53374857072, Int.negSucc 422974812250,
    Int.ofNat 464228134891, Int.negSucc 302576239844, Int.ofNat 127827620935, Int.negSucc 24702211225, Int.negSucc 8135408968, Int.ofNat 6326397528, Int.ofNat 614755945, Int.negSucc 2200413956,
    Int.ofNat 407801979, Int.ofNat 794157817, Int.negSucc 419031636, Int.negSucc 320797607, Int.ofNat 416065074, Int.negSucc 1304667, Int.negSucc 292708932, Int.ofNat 197212580,
    Int.ofNat 60650996, Int.negSucc 171179641, Int.ofNat 77940375, Int.ofNat 56538954, Int.negSucc 89705363, Int.ofNat 25768535, Int.ofNat 40257882, Int.negSucc 45457019,
    Int.ofNat 8111067, Int.ofNat 22546611, Int.negSucc 21260154, Int.ofNat 2131436, Int.ofNat 9962787, Int.negSucc 8141795, Int.ofNat 226730, Int.ofNat 3298881,
    Int.negSucc 1527108, Int.negSucc 259016, Int.ofNat 306214, Int.ofNat 1650008, Int.negSucc 1242011, Int.negSucc 1987614, Int.ofNat 2050313, Int.negSucc 431411,
    Int.negSucc 1073489, Int.ofNat 2059578, Int.negSucc 733759, Int.negSucc 1117299, Int.ofNat 1728891, Int.negSucc 530874, Int.negSucc 1129245, Int.ofNat 1124242,
    Int.negSucc 118787, Int.negSucc 637133, Int.ofNat 636431, Int.negSucc 109401, Int.negSucc 261977, Int.ofNat 308688, Int.negSucc 164028, Int.ofNat 8137,
    Int.ofNat 64257, Int.negSucc 71086, Int.ofNat 49089, Int.negSucc 26394, Int.ofNat 11769, Int.negSucc 4490, Int.ofNat 1496, Int.negSucc 438
],
  [
    Int.negSucc 6984389853724, Int.ofNat 12675866542259, Int.negSucc 9183009670395, Int.ofNat 4510020047034, Int.ofNat 49036358003, Int.negSucc 3367178564954, Int.ofNat 4837352278263, Int.negSucc 4507029125634,
    Int.ofNat 2959864759133, Int.negSucc 1017447304700, Int.negSucc 596005269941, Int.ofNat 1483809220421, Int.negSucc 1626687991992, Int.ofNat 1271076146835, Int.negSucc 744183041461, Int.ofNat 296992954673,
    Int.negSucc 36086336351, Int.negSucc 55543942715, Int.ofNat 51949079653, Int.negSucc 22381915396, Int.ofNat 2453634223, Int.ofNat 2673346428, Int.negSucc 974656934, Int.negSucc 578000911,
    Int.ofNat 368886681, Int.ofNat 256554204, Int.negSucc 254778170, Int.negSucc 144711172, Int.ofNat 308089179, Int.negSucc 86535819, Int.negSucc 183902938, Int.ofNat 206409166,
    Int.negSucc 25311350, Int.negSucc 124016122, Int.ofNat 107568402, Int.ofNat 4667217, Int.negSucc 75009013, Int.ofNat 50644420, Int.ofNat 13823769, Int.negSucc 43417948,
    Int.ofNat 23297939, Int.ofNat 10891797, Int.negSucc 22638597, Int.ofNat 9614131, Int.ofNat 6231908, Int.negSucc 9856670, Int.ofNat 2952963, Int.ofNat 3052966,
    Int.negSucc 2934847, Int.ofNat 274080, Int.ofNat 1448566, Int.ofNat 483488, Int.negSucc 1864785, Int.negSucc 619123, Int.ofNat 1571473, Int.negSucc 931459,
    Int.negSucc 36509, Int.ofNat 1460279, Int.negSucc 1214882, Int.negSucc 159716, Int.ofNat 1334015, Int.negSucc 1035882, Int.negSucc 455443, Int.ofNat 994455,
    Int.negSucc 449658, Int.negSucc 288436, Int.ofNat 553039, Int.negSucc 236803, Int.negSucc 115119, Int.ofNat 240416, Int.negSucc 169007, Int.ofNat 40092,
    Int.ofNat 37974, Int.negSucc 58187, Int.ofNat 45619, Int.negSucc 26723, Int.ofNat 12796, Int.negSucc 5209, Int.ofNat 1846, Int.negSucc 576
],
  [
    Int.ofNat 1073853426856, Int.negSucc 1740822379021, Int.ofNat 724591863076, Int.ofNat 403425621199, Int.negSucc 1128197136483, Int.ofNat 1185835677725, Int.negSucc 671560917016, Int.negSucc 58527174221,
    Int.ofNat 610947619219, Int.negSucc 760181087683, Int.ofNat 525453706701, Int.negSucc 102661482816, Int.negSucc 278575121840, Int.ofNat 476221623568, Int.negSucc 475944230219, Int.ofNat 353147624900,
    Int.negSucc 203264826489, Int.ofNat 89202114851, Int.negSucc 27530140754, Int.ofNat 4511307368, Int.ofNat 453733598, Int.negSucc 706008578, Int.ofNat 669961870, Int.negSucc 470446101,
    Int.negSucc 52502083, Int.ofNat 414055943, Int.negSucc 262511694, Int.negSucc 143615814, Int.ofNat 328126989, Int.negSucc 150832145, Int.negSucc 128407290, Int.ofNat 215496607,
    Int.negSucc 82169773, Int.negSucc 84132617, Int.ofNat 119825382, Int.negSucc 35408572, Int.negSucc 51735600, Int.ofNat 61200515, Int.negSucc 11094920, Int.negSucc 30514047,
    Int.ofNat 29012776, Int.negSucc 1729339, Int.negSucc 16387633, Int.ofNat 11986144, Int.ofNat 1568562, Int.negSucc 7991823, Int.ofNat 3705028, Int.ofNat 2310484,
    Int.negSucc 3280121, Int.ofNat 730304, Int.ofNat 2241255, Int.negSucc 1069989, Int.negSucc 1769935, Int.ofNat 737795, Int.ofNat 396090, Int.negSucc 677359,
    Int.ofNat 891764, Int.ofNat 124424, Int.negSucc 897704, Int.ofNat 844363, Int.ofNat 185358, Int.negSucc 1031203, Int.ofNat 450357, Int.ofNat 340338,
    Int.negSucc 581437, Int.ofNat 266554, Int.ofNat 195575, Int.negSucc 298970, Int.ofNat 166136, Int.negSucc 612, Int.negSucc 81249, Int.ofNat 74257,
    Int.negSucc 41235, Int.ofNat 13409, Int.negSucc 642, Int.negSucc 2574, Int.ofNat 2128, Int.negSucc 1119, Int.ofNat 464, Int.negSucc 160
],
  [
    Int.ofNat 4183062294779, Int.negSucc 7716214332496, Int.ofNat 6051608225664, Int.negSucc 4066759191982, Int.ofNat 2483928371535, Int.negSucc 1686315599405, Int.ofNat 1578631131242, Int.negSucc 1731558355177,
    Int.ofNat 1688494481217, Int.negSucc 1231186413625, Int.ofNat 456955754370, Int.ofNat 340941705221, Int.negSucc 878758856834, Int.ofNat 1034971093009, Int.negSucc 875467938264, Int.ofNat 570917607203,
    Int.negSucc 284098638177, Int.ofNat 99371564971, Int.negSucc 18522714275, Int.ofNat 13529238, Int.negSucc 1961453642, Int.ofNat 3152836785, Int.negSucc 814612335, Int.negSucc 1231789224,
    Int.ofNat 1063299831, Int.ofNat 131623276, Int.negSucc 663727071, Int.ofNat 248833516, Int.ofNat 309498216, Int.negSucc 368233062, Int.ofNat 29986112, Int.ofNat 235088368,
    Int.negSucc 190493749, Int.negSucc 18194479, Int.ofNat 136001846, Int.negSucc 84809762, Int.negSucc 25786331, Int.ofNat 70523301, Int.negSucc 31741940, Int.negSucc 21610251,
    Int.ofNat 33914853, Int.negSucc 9402099, Int.negSucc 14162333, Int.ofNat 14510756, Int.negSucc 1006645, Int.negSucc 7942074, Int.ofNat 5105954, Int.ofNat 1624158,
    Int.negSucc 3574288, Int.ofNat 1391731, Int.ofNat 1850967, Int.negSucc 1527145, Int.negSucc 1395981, Int.ofNat 804729, Int.ofNat 478509, Int.negSucc 603287,
    Int.ofNat 505977, Int.ofNat 379321, Int.negSucc 622634, Int.ofNat 279753, Int.ofNat 297890, Int.negSucc 617294, Int.ofNat 41839, Int.ofNat 354369,
    Int.negSucc 258937, Int.negSucc 11676, Int.ofNat 210552, Int.negSucc 121261, Int.negSucc 34805, Int.ofNat 105427, Int.negSucc 83343, Int.ofNat 20262,
    Int.ofNat 21850, Int.negSucc 34227, Int.ofNat 27697, Int.negSucc 16666, Int.ofNat 8171, Int.negSucc 3391, Int.ofNat 1220, Int.negSucc 385
],
  [
    Int.ofNat 3916143389562, Int.negSucc 6649179979140, Int.ofNat 3727995016703, Int.negSucc 590473127493, Int.negSucc 1211944721106, Int.ofNat 938380105000, Int.ofNat 1010835322944, Int.negSucc 3421017721785,
    Int.ofNat 4993650969863, Int.negSucc 5020502173852, Int.ofNat 3637617931710, Int.negSucc 1594471923920, Int.negSucc 240108580034, Int.ofNat 1312437250097, Int.negSucc 1544779303999, Int.ofNat 1215030116203,
    Int.negSucc 704448086443, Int.ofNat 288517797506, Int.negSucc 63239982440, Int.negSucc 8963718148, Int.ofNat 9462932050, Int.ofNat 1942896156, Int.negSucc 4358173147, Int.ofNat 857122474,
    Int.ofNat 1516377770, Int.negSucc 972086002, Int.negSucc 355392421, Int.ofNat 645796858, Int.negSucc 54016162, Int.negSucc 396857642, Int.ofNat 260758450, Int.ofNat 110389515,
    Int.negSucc 249881945, Int.ofNat 95154406, Int.ofNat 97242012, Int.negSucc 126513260, Int.ofNat 24816321, Int.ofNat 61659394, Int.negSucc 55671263, Int.negSucc 472681,
    Int.ofNat 33511924, Int.negSucc 21121694, Int.negSucc 6293825, Int.ofNat 15740758, Int.negSucc 5856331, Int.negSucc 5686443, Int.ofNat 6281066, Int.ofNat 97253,
    Int.negSucc 3413916, Int.ofNat 2036962, Int.ofNat 1514325, Int.negSucc 2179836, Int.negSucc 998812, Int.ofNat 1302497, Int.ofNat 109940, Int.negSucc 647525,
    Int.ofNat 720048, Int.ofNat 241039, Int.negSucc 657774, Int.ofNat 322362, Int.ofNat 259409, Int.negSucc 614669, Int.ofNat 58530, Int.ofNat 387550,
    Int.negSucc 280561, Int.negSucc 33084, Int.ofNat 261930, Int.negSucc 171397, Int.negSucc 22686, Int.ofNat 126572, Int.negSucc 115381, Int.ofNat 44928,
    Int.ofNat 10775, Int.negSucc 32735, Int.ofNat 30211, Int.negSucc 19505, Int.ofNat 10071, Int.negSucc 4369, Int.ofNat 1637, Int.negSucc 537
],
  [
    Int.ofNat 9657192121275, Int.negSucc 16482839827953, Int.ofNat 9207294886494, Int.negSucc 536035348362, Int.negSucc 6141790139051, Int.ofNat 8653091983361, Int.negSucc 6865334500177, Int.ofNat 2438280417957,
    Int.ofNat 2230162550821, Int.negSucc 5210474952872, Int.ofNat 5775303525772, Int.negSucc 4400233652805, Int.ofNat 2206831275847, Int.negSucc 268904582095, Int.negSucc 838339615181, Int.ofNat 1102073818963,
    Int.negSucc 849947639762, Int.ofNat 457824779035, Int.negSucc 160802563749, Int.ofNat 19053401604, Int.ofNat 13995010159, Int.negSucc 5985953410, Int.negSucc 2618721523, Int.ofNat 2808045258,
    Int.ofNat 26469132, Int.negSucc 1073283020, Int.ofNat 278108557, Int.ofNat 458179741, Int.negSucc 301846465, Int.negSucc 189663105, Int.ofNat 317902165, Int.negSucc 58342398,
    Int.negSucc 184644101, Int.ofNat 162479985, Int.ofNat 14219848, Int.negSucc 117386176, Int.ofNat 72149734, Int.ofNat 26539531, Int.negSucc 64976899, Int.ofNat 29668847,
    Int.ofNat 18593404, Int.negSucc 30857791, Int.ofNat 10673680, Int.ofNat 9398144, Int.negSucc 11289404, Int.ofNat 1942847, Int.ofNat 3776407, Int.negSucc 1816912,
    Int.negSucc 1274768, Int.ofNat 1518160, Int.ofNat 1579228, Int.negSucc 3154522, Int.negSucc 596827, Int.ofNat 2663621, Int.negSucc 1589294, Int.negSucc 85662,
    Int.ofNat 1932705, Int.negSucc 1799775, Int.ofNat 19154, Int.ofNat 1738124, Int.negSucc 1606156, Int.negSucc 365543, Int.ofNat 1407228, Int.negSucc 819775,
    Int.negSucc 302992, Int.ofNat 828178, Int.negSucc 452888, Int.negSucc 101959, Int.ofNat 351252, Int.negSucc 278308, Int.ofNat 88264, Int.ofNat 40563,
    Int.negSucc 79737, Int.ofNat 65186, Int.negSucc 38205, Int.ofNat 17899, Int.negSucc 6983, Int.ofNat 2317, Int.negSucc 657, Int.ofNat 159
],
  [
    Int.ofNat 9047993267963, Int.negSucc 15998562806748, Int.ofNat 10488322763908, Int.negSucc 3558120456606, Int.negSucc 2466708984894, Int.ofNat 5890246549117, Int.negSucc 6234852791198, Int.ofNat 4225751568313,
    Int.negSucc 1263660062055, Int.negSucc 1286187238184, Int.ofNat 2627769936619, Int.negSucc 2687373601851, Int.ofNat 1912374882433, Int.negSucc 907033700270, Int.ofNat 123121806312, Int.ofNat 268934395502,
    Int.negSucc 332385711405, Int.ofNat 230271834095, Int.negSucc 105232757424, Int.ofNat 26131439577, Int.ofNat 2591469654, Int.negSucc 4386754210, Int.ofNat 438959694, Int.ofNat 891473696,
    Int.negSucc 160123772, Int.negSucc 326671269, Int.ofNat 21974223, Int.ofNat 327404466, Int.negSucc 213159866, Int.negSucc 134316752, Int.ofNat 272792075, Int.negSucc 110071571,
    Int.negSucc 110200500, Int.ofNat 158198454, Int.negSucc 42625740, Int.negSucc 74053764, Int.ofNat 83573579, Int.negSucc 12708303, Int.negSucc 45477252, Int.ofNat 42785686,
    Int.negSucc 3939606, Int.negSucc 23371030, Int.ofNat 19754696, Int.negSucc 1301306, Int.negSucc 9660522, Int.ofNat 6812707, Int.ofNat 263779, Int.negSucc 2475962,
    Int.ofNat 968551, Int.ofNat 1157094, Int.negSucc 211399, Int.negSucc 2563151, Int.ofNat 819027, Int.ofNat 1479769, Int.negSucc 1566859, Int.ofNat 978261,
    Int.ofNat 603098, Int.negSucc 1593450, Int.ofNat 1238600, Int.ofNat 399286, Int.negSucc 1676846, Int.ofNat 832954, Int.ofNat 576756, Int.negSucc 1036769,
    Int.ofNat 446213, Int.ofNat 366163, Int.negSucc 532525, Int.ofNat 223017, Int.ofNat 106547, Int.negSucc 217592, Int.ofNat 142768, Int.negSucc 33599,
    Int.negSucc 31648, Int.ofNat 45957, Int.negSucc 34948, Int.ofNat 19851, Int.negSucc 9216, Int.ofNat 3643, Int.negSucc 1252, Int.ofNat 379
],
  [
    Int.ofNat 4178015517020, Int.negSucc 7453268151927, Int.ofNat 5083621462886, Int.negSucc 2109119025854, Int.negSucc 467409353461, Int.ofNat 1920825133043, Int.negSucc 2058411913557, Int.ofNat 1209484558578,
    Int.ofNat 9408477035, Int.negSucc 1008567584351, Int.ofNat 1458425662033, Int.negSucc 1351723795772, Int.ofNat 907219988242, Int.negSucc 402251901181, Int.ofNat 33599343606, Int.ofNat 136388468238,
    Int.negSucc 151763284965, Int.ofNat 96746747679, Int.negSucc 39023024072, Int.ofNat 7170258058, Int.ofNat 1288065504, Int.ofNat 72030269, Int.negSucc 1439329432, Int.ofNat 584026989,
    Int.ofNat 675879444, Int.negSucc 809162274, Int.ofNat 66233899, Int.ofNat 510212650, Int.negSucc 415031060, Int.negSucc 38922408, Int.ofNat 309153467, Int.negSucc 212356891,
    Int.negSucc 37728016, Int.ofNat 164062657, Int.negSucc 98963485, Int.negSucc 28913903, Int.ofNat 83365033, Int.negSucc 43030922, Int.negSucc 20144394, Int.ofNat 41325115,
    Int.negSucc 18016706, Int.negSucc 11662212, Int.ofNat 18689842, Int.negSucc 6536730, Int.negSucc 6145538, Int.ofNat 7372994, Int.negSucc 1000310, Int.negSucc 2766571,
    Int.ofNat 2328086, Int.ofNat 527015, Int.negSucc 1773400, Int.negSucc 822009, Int.ofNat 984812, Int.ofNat 290093, Int.negSucc 411936, Int.ofNat 586719,
    Int.negSucc 149770, Int.negSucc 339131, Int.ofNat 713567, Int.negSucc 399330, Int.negSucc 586324, Int.ofNat 660775, Int.negSucc 79046, Int.negSucc 412112,
    Int.ofNat 419923, Int.negSucc 6393, Int.negSucc 242380, Int.ofNat 208470, Int.negSucc 50914, Int.negSucc 65957, Int.ofNat 81763, Int.negSucc 48661,
    Int.ofNat 13429, Int.ofNat 4281, Int.negSucc 7910, Int.ofNat 5794, Int.negSucc 3050, Int.ofNat 1298, Int.negSucc 467, Int.ofNat 145
]
]

private def st_HH_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 927486359517, Int.ofNat 1875376525906, Int.negSucc 1959846047294, Int.ofNat 2142037307363, Int.negSucc 2391694494585, Int.ofNat 2575378009488, Int.negSucc 2502014715693, Int.ofNat 2035141975895,
    Int.negSucc 1196227077892, Int.ofNat 182780009531, Int.ofNat 717887576242, Int.negSucc 1267274565147, Int.ofNat 1381976184767, Int.negSucc 1149345177672, Int.ofNat 755965175292, Int.negSucc 383451981586,
    Int.ofNat 134390454197, Int.negSucc 19208457383, Int.negSucc 8234915872, Int.ofNat 2439885809, Int.ofNat 3789094814, Int.negSucc 2717648498, Int.negSucc 792593193, Int.ofNat 1964635337,
    Int.negSucc 676971091, Int.negSucc 719157004, Int.ofNat 794467536, Int.negSucc 10920154, Int.negSucc 513734296, Int.ofNat 345121920, Int.ofNat 108911448, Int.negSucc 309718125,
    Int.ofNat 152090593, Int.ofNat 89849242, Int.negSucc 159163816, Int.ofNat 54843676, Int.ofNat 61668868, Int.negSucc 75686661, Int.ofNat 12492770, Int.ofNat 39295046,
    Int.negSucc 34949261, Int.negSucc 607768, Int.ofNat 21636237, Int.negSucc 14492796, Int.negSucc 3107395, Int.ofNat 10294100, Int.negSucc 4280285, Int.negSucc 2506794,
    Int.ofNat 3814953, Int.negSucc 617714, Int.negSucc 2015465, Int.negSucc 365158, Int.ofNat 1313254, Int.ofNat 233906, Int.negSucc 941611, Int.ofNat 1051819,
    Int.ofNat 35009, Int.negSucc 1071506, Int.ofNat 1079409, Int.negSucc 44989, Int.negSucc 1180922, Int.ofNat 842644, Int.ofNat 274414, Int.negSucc 786495,
    Int.ofNat 456995, Int.ofNat 201932, Int.negSucc 429697, Int.ofNat 218738, Int.ofNat 63962, Int.negSucc 184502, Int.ofNat 134672, Int.negSucc 37018,
    Int.negSucc 27831, Int.ofNat 45462, Int.negSucc 36414, Int.ofNat 21507, Int.negSucc 10321, Int.ofNat 4198, Int.negSucc 1479, Int.ofNat 458
],
  [
    Int.negSucc 2640654189388, Int.ofNat 4500672261130, Int.negSucc 2624370352760, Int.ofNat 761539331502, Int.ofNat 12467004656, Int.ofNat 708073944006, Int.negSucc 2452960485124, Int.ofNat 4196412219754,
    Int.negSucc 4968837814260, Int.ofNat 4371055830039, Int.negSucc 2707795919299, Int.ofNat 723320912711, Int.ofNat 842984579853, Int.negSucc 1601410930931, Int.ofNat 1595012528729, Int.negSucc 1145832501489,
    Int.ofNat 614733671165, Int.negSucc 228380498240, Int.ofNat 39527326369, Int.ofNat 10777601550, Int.negSucc 5256437488, Int.negSucc 4146497357, Int.ofNat 3824805389, Int.ofNat 359803846,
    Int.negSucc 2007648978, Int.ofNat 754480687, Int.ofNat 669509805, Int.negSucc 705474729, Int.negSucc 63514807, Int.ofNat 481204697, Int.negSucc 236302875, Int.negSucc 175450748,
    Int.ofNat 272901195, Int.negSucc 68274818, Int.negSucc 129037058, Int.ofNat 130095829, Int.negSucc 5781942, Int.negSucc 77021906, Int.ofNat 54656496, Int.ofNat 11380450,
    Int.negSucc 41043697, Int.ofNat 20026205, Int.ofNat 10764100, Int.negSucc 18318336, Int.ofNat 4874319, Int.ofNat 7457589, Int.negSucc 5991798, Int.negSucc 888084,
    Int.ofNat 4165656, Int.negSucc 1670732, Int.negSucc 2653232, Int.ofNat 1302094, Int.ofNat 1184801, Int.negSucc 917892, Int.ofNat 85172, Int.ofNat 877147,
    Int.negSucc 630832, Int.negSucc 273379, Int.ofNat 774489, Int.negSucc 454423, Int.negSucc 565961, Int.ofNat 654369, Int.ofNat 52988, Int.negSucc 482951,
    Int.ofNat 323805, Int.ofNat 160315, Int.negSucc 348889, Int.ofNat 163984, Int.ofNat 93222, Int.negSucc 203719, Int.ofNat 147842, Int.negSucc 39875,
    Int.negSucc 34442, Int.ofNat 56330, Int.negSucc 46408, Int.ofNat 28330, Int.negSucc 14086, Int.ofNat 5944, Int.negSucc 2176, Int.ofNat 701
],
  [
    Int.negSucc 12642191915379, Int.ofNat 21811745768836, Int.negSucc 12881966601665, Int.ofNat 2213834978512, Int.ofNat 6063639890025, Int.negSucc 9310575385597, Int.ofNat 7373706461612, Int.negSucc 2270824264149,
    Int.negSucc 3102920126746, Int.ofNat 6441923260614, Int.negSucc 6908073203448, Int.ofNat 5111277004749, Int.negSucc 2418091624865, Int.ofNat 108515756009, Int.ofNat 1158519585686, Int.negSucc 1404467536058,
    Int.ofNat 1048630713448, Int.negSucc 550629730793, Int.ofNat 187162036323, Int.negSucc 19698072165, Int.negSucc 16212685523, Int.ofNat 5252061473, Int.ofNat 4390986058, Int.negSucc 3501774102,
    Int.negSucc 448334473, Int.ofNat 1644582983, Int.negSucc 424990638, Int.negSucc 622253339, Int.ofNat 446339385, Int.ofNat 194304666, Int.negSucc 387289521, Int.ofNat 85850751,
    Int.ofNat 209475129, Int.negSucc 189900587, Int.negSucc 14842252, Int.ofNat 133980444, Int.negSucc 79484217, Int.negSucc 33369019, Int.ofNat 74462114, Int.negSucc 30754817,
    Int.negSucc 24613710, Int.ofNat 35895826, Int.negSucc 11431123, Int.negSucc 11843218, Int.ofNat 13067738, Int.negSucc 1857707, Int.negSucc 3531841, Int.ofNat 1721281,
    Int.ofNat 1689401, Int.negSucc 1566803, Int.negSucc 2832227, Int.ofNat 2679361, Int.ofNat 1082681, Int.negSucc 2536679, Int.ofNat 1862774, Int.ofNat 419213,
    Int.negSucc 2175305, Int.ofNat 1951555, Int.ofNat 227370, Int.negSucc 2318309, Int.ofNat 1524927, Int.ofNat 717396, Int.negSucc 1710699, Int.ofNat 822029,
    Int.ofNat 628110, Int.negSucc 1041754, Int.ofNat 452448, Int.ofNat 255678, Int.negSucc 513727, Int.ofNat 350131, Int.negSucc 82472, Int.negSucc 84590,
    Int.ofNat 124043, Int.negSucc 95434, Int.ofNat 54442, Int.negSucc 25140, Int.ofNat 9752, Int.negSucc 3234, Int.ofNat 923, Int.negSucc 227
],
  [
    Int.negSucc 7253064461683, Int.ofNat 12739737200921, Int.negSucc 8086177980781, Int.ofNat 2200439711675, Int.ofNat 2959688492213, Int.negSucc 5923014327390, Int.ofNat 6214222839182, Int.negSucc 4383389626924,
    Int.ofNat 1604969829181, Int.ofNat 908060360441, Int.negSucc 2381344350258, Int.ofNat 2659109739785, Int.negSucc 2077530139243, Int.ofNat 1168780504138, Int.negSucc 377697193130, Int.negSucc 84563987523,
    Int.ofNat 229721360275, Int.negSucc 187334124850, Int.ofNat 92416319039, Int.negSucc 22940893713, Int.negSucc 4362636257, Int.ofNat 5668876315, Int.negSucc 594705119, Int.negSucc 1574988584,
    Int.ofNat 802105330, Int.ofNat 208895726, Int.negSucc 259999317, Int.negSucc 119513186, Int.ofNat 202706830, Int.ofNat 41374957, Int.negSucc 220976564, Int.ofNat 133377584,
    Int.ofNat 69486100, Int.negSucc 151168930, Int.ofNat 64110493, Int.ofNat 57481179, Int.negSucc 86777410, Int.ofNat 24892850, Int.ofNat 41445196, Int.negSucc 48576967,
    Int.ofNat 9860008, Int.ofNat 23756544, Int.negSucc 25507839, Int.ofNat 5299526, Int.ofNat 10271198, Int.negSucc 9396935, Int.ofNat 2399915, Int.ofNat 2132808,
    Int.negSucc 1556307, Int.negSucc 1227492, Int.negSucc 545348, Int.ofNat 2428578, Int.negSucc 940055, Int.negSucc 838370, Int.ofNat 2023590, Int.negSucc 1529769,
    Int.negSucc 75345, Int.ofNat 1822872, Int.negSucc 2092025, Int.negSucc 75919, Int.ofNat 1897790, Int.negSucc 1524481, Int.negSucc 215166, Int.ofNat 1355350,
    Int.negSucc 904299, Int.negSucc 129809, Int.ofNat 652377, Int.negSucc 492316, Int.ofNat 85714, Int.ofNat 160313, Int.negSucc 184284, Int.ofNat 102798,
    Int.negSucc 25399, Int.negSucc 11590, Int.ofNat 18213, Int.negSucc 12972, Int.ofNat 6786, Int.negSucc 2893, Int.ofNat 1049, Int.negSucc 331
],
  [
    Int.negSucc 3166052410617, Int.ofNat 5656544093557, Int.negSucc 3856629765134, Int.ofNat 1521309077841, Int.ofNat 631074916152, Int.negSucc 2023220193050, Int.ofNat 2410938858896, Int.negSucc 1923185025268,
    Int.ofNat 950374452806, Int.ofNat 51174929704, Int.negSucc 742360388499, Int.ofNat 996495461502, Int.negSucc 884773154339, Int.ofNat 585035534008, Int.negSucc 274666395454, Int.ofNat 60091767504,
    Int.ofNat 37143682272, Int.negSucc 51384573306, Int.ofNat 31164120149, Int.negSucc 10274357205, Int.ofNat 401298260, Int.ofNat 1099879877, Int.negSucc 189610328, Int.negSucc 50119301,
    Int.negSucc 309249344, Int.ofNat 358229571, Int.ofNat 52560298, Int.negSucc 405060028, Int.ofNat 325854421, Int.ofNat 32120619, Int.negSucc 273987189, Int.ofNat 214127322,
    Int.ofNat 7773492, Int.negSucc 149086104, Int.ofNat 114880597, Int.ofNat 4190035, Int.negSucc 74513024, Int.ofNat 53087488, Int.ofNat 7010483, Int.negSucc 37519873,
    Int.ofNat 22144158, Int.ofNat 7079866, Int.negSucc 19022325, Int.ofNat 9185732, Int.ofNat 5103621, Int.negSucc 8230007, Int.ofNat 3046625, Int.ofNat 2399643,
    Int.negSucc 3147125, Int.negSucc 510309, Int.ofNat 1376075, Int.negSucc 4719, Int.negSucc 169173, Int.ofNat 426792, Int.negSucc 140401, Int.negSucc 156693,
    Int.ofNat 323509, Int.negSucc 174639, Int.negSucc 364304, Int.ofNat 187793, Int.ofNat 141969, Int.negSucc 177839, Int.ofNat 19078, Int.ofNat 165109,
    Int.negSucc 48509, Int.negSucc 127633, Int.ofNat 127041, Int.ofNat 8089, Int.negSucc 128117, Int.ofNat 133079, Int.negSucc 61542, Int.negSucc 11845,
    Int.ofNat 47284, Int.negSucc 47946, Int.ofNat 33384, Int.negSucc 18415, Int.ofNat 8499, Int.negSucc 3374, Int.ofNat 1172, Int.negSucc 360
],
  [
    Int.ofNat 3988690520757, Int.negSucc 7068326225605, Int.ofNat 4778976949782, Int.negSucc 2174101622301, Int.ofNat 354108288877, Int.ofNat 118078718948, Int.ofNat 558399124916, Int.negSucc 1640906464451,
    Int.ofNat 2325921020837, Int.negSucc 2183604668215, Int.ofNat 1308038572305, Int.negSucc 154068263511, Int.negSucc 780771777677, Int.ofNat 1216476653976, Int.negSucc 1165262800995, Int.ofNat 833285816024,
    Int.negSucc 456772272731, Int.ofNat 183227504122, Int.negSucc 44811418416, Int.ofNat 1061860980, Int.ofNat 2487367715, Int.ofNat 440587393, Int.negSucc 336968002, Int.negSucc 735157971,
    Int.ofNat 485295536, Int.ofNat 463542100, Int.negSucc 706599040, Int.ofNat 94490745, Int.ofNat 494763233, Int.negSucc 444933453, Int.negSucc 20942366, Int.ofNat 329170021,
    Int.negSucc 236247499, Int.negSucc 38483128, Int.ofNat 177892628, Int.negSucc 102734137, Int.negSucc 37504588, Int.ofNat 87416308, Int.negSucc 34835359, Int.negSucc 30752468,
    Int.ofNat 41390135, Int.negSucc 8272144, Int.negSucc 20440229, Int.ofNat 18858812, Int.negSucc 234636, Int.negSucc 10184189, Int.ofNat 6833131, Int.ofNat 882877,
    Int.negSucc 3868342, Int.ofNat 319490, Int.ofNat 1434655, Int.ofNat 660211, Int.negSucc 1215235, Int.ofNat 394153, Int.ofNat 982999, Int.negSucc 1423796,
    Int.ofNat 524347, Int.ofNat 884519, Int.negSucc 1703026, Int.ofNat 503467, Int.ofNat 1144040, Int.negSucc 1330327, Int.ofNat 220224, Int.ofNat 884122,
    Int.negSucc 875513, Int.ofNat 129712, Int.ofNat 446822, Int.negSucc 488272, Int.ofNat 201385, Int.ofNat 58981, Int.negSucc 150333, Int.ofNat 119164,
    Int.negSucc 56867, Int.ofNat 13819, Int.ofNat 3623, Int.negSucc 6333, Int.ofNat 4287, Int.negSucc 2101, Int.ofNat 836, Int.negSucc 283
],
  [
    Int.ofNat 7997897162911, Int.negSucc 13860292946485, Int.ofNat 8441467002892, Int.negSucc 2174746211522, Int.negSucc 2329250429376, Int.ofNat 3568576782407, Int.negSucc 1745580497318, Int.negSucc 1577727304081,
    Int.ofNat 4461458113160, Int.negSucc 5589271048316, Int.ofNat 4758724715821, Int.negSucc 2707505466163, Int.ofNat 517196616886, Int.ofNat 989494046239, Int.negSucc 1544461237749, Int.ofNat 1363089992389,
    Int.negSucc 863353327979, Int.ofNat 394528418842, Int.negSucc 112320021895, Int.ofNat 5220970542, Int.ofNat 8617503658, Int.ofNat 569147322, Int.negSucc 3538357729, Int.ofNat 338729788,
    Int.ofNat 1908545803, Int.negSucc 1013258997, Int.negSucc 682614595, Int.ofNat 1008672756, Int.negSucc 142887481, Int.negSucc 572213732, Int.ofNat 464158218, Int.ofNat 62651203,
    Int.negSucc 340760480, Int.ofNat 192930829, Int.ofNat 82044210, Int.negSucc 176138216, Int.ofNat 69811048, Int.ofNat 59617874, Int.negSucc 82649871, Int.ofNat 20204337,
    Int.ofNat 34239990, Int.negSucc 33737660, Int.ofNat 2718621, Int.ofNat 16285526, Int.negSucc 10151390, Int.negSucc 2837482, Int.ofNat 5937901, Int.negSucc 653450,
    Int.negSucc 3866600, Int.ofNat 1370824, Int.ofNat 2759541, Int.negSucc 2158967, Int.negSucc 77802, Int.ofNat 1823556, Int.negSucc 1536778, Int.ofNat 87624,
    Int.ofNat 965678, Int.negSucc 1161289, Int.ofNat 207117, Int.ofNat 533251, Int.negSucc 606263, Int.ofNat 309405, Int.ofNat 149593, Int.negSucc 342137,
    Int.ofNat 300607, Int.negSucc 128319, Int.negSucc 90104, Int.ofNat 234947, Int.negSucc 253772, Int.ofNat 159221, Int.negSucc 28635, Int.negSucc 65684,
    Int.ofNat 98922, Int.negSucc 87167, Int.ofNat 58530, Int.negSucc 32324, Int.ofNat 15204, Int.negSucc 6212, Int.ofNat 2233, Int.negSucc 712
],
  [
    Int.ofNat 12716216276554, Int.negSucc 22039471230995, Int.ofNat 13242105941165, Int.negSucc 2523009053589, Int.negSucc 6164367348558, Int.ofNat 10137257890903, Int.negSucc 8970284804640, Int.ofNat 4326173187474,
    Int.ofNat 1132917717047, Int.negSucc 5081942109254, Int.ofNat 6431499036312, Int.negSucc 5454019880684, Int.ofNat 3263697930148, Int.negSucc 1070471689484, Int.negSucc 369482127938, Int.ofNat 905603463074,
    Int.negSucc 810427393494, Int.ofNat 474968663699, Int.negSucc 180207787887, Int.ofNat 26638635993, Int.ofNat 13289887952, Int.negSucc 5808962082, Int.negSucc 3798371320, Int.ofNat 3628121766,
    Int.ofNat 416803242, Int.negSucc 2020105585, Int.ofNat 738839255, Int.ofNat 754065526, Int.negSucc 836710545, Int.ofNat 21173237, Int.ofNat 508297751, Int.negSucc 337746262,
    Int.negSucc 95626546, Int.ofNat 271443954, Int.negSucc 119705317, Int.negSucc 88286933, Int.ofNat 131988043, Int.negSucc 32021077, Int.negSucc 62770539, Int.ofNat 63715861,
    Int.negSucc 5291745, Int.negSucc 36408346, Int.ofNat 30384034, Int.negSucc 479076, Int.negSucc 16318623, Int.ofNat 11676005, Int.negSucc 680025, Int.negSucc 4693138,
    Int.ofNat 2244764, Int.ofNat 132020, Int.ofNat 1284078, Int.negSucc 1097451, Int.negSucc 507730, Int.ofNat 2079080, Int.negSucc 1965924, Int.ofNat 139594,
    Int.ofNat 1960853, Int.negSucc 2569061, Int.ofNat 177343, Int.ofNat 2402746, Int.negSucc 2051438, Int.negSucc 441662, Int.ofNat 2065657, Int.negSucc 1180134,
    Int.negSucc 661547, Int.ofNat 1369506, Int.negSucc 666261, Int.negSucc 369783, Int.ofNat 808144, Int.negSucc 594335, Int.ofNat 159129, Int.ofNat 145340,
    Int.negSucc 237093, Int.ofNat 196809, Int.negSucc 121133, Int.ofNat 60732, Int.negSucc 25832, Int.ofNat 9529, Int.negSucc 3090, Int.ofNat 888
]
]

private def st_HH_bxc4_p4 : List (List Int) := [
  [
    Int.ofNat 1788541999043, Int.negSucc 3262323498965, Int.ofNat 2282466159397, Int.negSucc 618029719972, Int.negSucc 1553385886016, Int.ofNat 3758655082128, Int.negSucc 5340066646691, Int.ofNat 5744830425313,
    Int.negSucc 4818750277511, Int.ofNat 2910642795881, Int.negSucc 713489886673, Int.negSucc 1063105284890, Int.ofNat 1996538458722, Int.negSucc 2071324062305, Int.ofNat 1583833572757, Int.negSucc 926521876178,
    Int.ofNat 392145490948, Int.negSucc 91156748708, Int.negSucc 13944787066, Int.ofNat 18776130569, Int.negSucc 1382162782, Int.negSucc 5446331756, Int.ofNat 2103588442, Int.ofNat 1791970726,
    Int.negSucc 1881939436, Int.ofNat 652010, Int.ofNat 969630865, Int.negSucc 452767246, Int.negSucc 348724765, Int.ofNat 460619858, Int.negSucc 25425681, Int.negSucc 298328265,
    Int.ofNat 209579076, Int.ofNat 62393585, Int.negSucc 180295775, Int.ofNat 79247805, Int.ofNat 64810703, Int.negSucc 95014660, Int.ofNat 19746026, Int.ofNat 49555940,
    Int.negSucc 47331335, Int.ofNat 759467, Int.ofNat 31252108, Int.negSucc 22954657, Int.negSucc 2263764, Int.ofNat 14134545, Int.negSucc 9182660, Int.negSucc 985408,
    Int.ofNat 3915348, Int.negSucc 540253, Int.negSucc 314972, Int.negSucc 877233, Int.ofNat 1825559, Int.negSucc 511405, Int.negSucc 1739721, Int.ofNat 2664631,
    Int.negSucc 1370091, Int.negSucc 1843211, Int.ofNat 3294291, Int.negSucc 1142903, Int.negSucc 2068217, Int.ofNat 2784192, Int.negSucc 498303, Int.negSucc 1756135,
    Int.ofNat 1787337, Int.negSucc 286311, Int.negSucc 937573, Int.ofNat 1041653, Int.negSucc 456561, Int.negSucc 101205, Int.ofNat 317608, Int.negSucc 271755,
    Int.ofNat 147134, Int.negSucc 52225, Int.ofNat 7401, Int.ofNat 5331, Int.negSucc 5423, Int.ofNat 3025, Int.negSucc 1288, Int.ofNat 455
],
  [
    Int.negSucc 12091045992417, Int.ofNat 21000596260917, Int.negSucc 12829393535485, Int.ofNat 3091461236099, Int.ofNat 4436914763993, Int.negSucc 7382157289869, Int.ofNat 5671519842272, Int.negSucc 1202820052563,
    Int.negSucc 3379542521599, Int.ofNat 6036223343890, Int.negSucc 6106182051721, Int.ofNat 4237606827626, Int.negSucc 1714479185346, Int.negSucc 322659883036, Int.ofNat 1340351856660, Int.negSucc 1427603219679,
    Int.ofNat 1008661530611, Int.negSucc 509738006983, Int.ofNat 167389857662, Int.negSucc 17172794617, Int.negSucc 12750108170, Int.ofNat 3063067238, Int.ofNat 4089204751, Int.negSucc 2411878646,
    Int.negSucc 943951418, Int.ofNat 1491709327, Int.negSucc 193526400, Int.negSucc 612135725, Int.ofNat 312946303, Int.ofNat 226657713, Int.negSucc 280126266, Int.negSucc 29272000,
    Int.ofNat 220716661, Int.negSucc 113397449, Int.negSucc 86894825, Int.ofNat 142146151, Int.negSucc 42200997, Int.negSucc 65251475, Int.ofNat 73738744, Int.negSucc 11683186,
    Int.negSucc 35266711, Int.ofNat 30067864, Int.ofNat 1207446, Int.negSucc 16872523, Int.ofNat 8236675, Int.ofNat 4392536, Int.negSucc 6616242, Int.negSucc 180915,
    Int.ofNat 4165200, Int.negSucc 820211, Int.negSucc 2763693, Int.ofNat 3327118, Int.negSucc 203279, Int.negSucc 2875580, Int.ofNat 2837992, Int.negSucc 466283,
    Int.negSucc 2306957, Int.ofNat 2671440, Int.negSucc 529832, Int.negSucc 1868291, Int.ofNat 2180032, Int.negSucc 269273, Int.negSucc 1403419, Int.ofNat 1334452,
    Int.negSucc 199797, Int.negSucc 662107, Int.ofNat 719294, Int.negSucc 337106, Int.negSucc 9898, Int.ofNat 151260, Int.negSucc 149359, Int.ofNat 103751,
    Int.negSucc 63705, Int.ofNat 37746, Int.negSucc 21650, Int.ofNat 11594, Int.negSucc 5613, Int.ofNat 2418, Int.negSucc 922, Int.ofNat 312
],
  [
    Int.negSucc 7033696668931, Int.ofNat 12279505347441, Int.negSucc 7635471348009, Int.ofNat 1949143745270, Int.ofNat 2720220090005, Int.negSucc 4971923910517, Int.ofNat 4572344944006, Int.negSucc 2363020256050,
    Int.negSucc 303531178727, Int.ofNat 2249215358663, Int.negSucc 2924435312598, Int.ofNat 2464881083035, Int.negSucc 1422721149969, Int.ofNat 390461844762, Int.ofNat 269514393475, Int.negSucc 493558708007,
    Int.ofNat 421027156097, Int.negSucc 242997307891, Int.ofNat 92724809664, Int.negSucc 14955681334, Int.negSucc 6153560869, Int.ofNat 3426441021, Int.ofNat 1167429852, Int.negSucc 1606744828,
    Int.ofNat 182334780, Int.ofNat 480868086, Int.negSucc 155319823, Int.negSucc 201350920, Int.ofNat 105921597, Int.ofNat 160841704, Int.negSucc 205156241, Int.ofNat 14064795,
    Int.ofNat 156012020, Int.negSucc 136401988, Int.negSucc 5194575, Int.ofNat 100776186, Int.negSucc 77692003, Int.negSucc 5158858, Int.ofNat 54201281, Int.negSucc 38737066,
    Int.negSucc 2891277, Int.ofNat 24455327, Int.negSucc 15464873, Int.negSucc 2859198, Int.ofNat 10131189, Int.negSucc 4940370, Int.negSucc 2735948, Int.ofNat 3778159,
    Int.negSucc 959004, Int.negSucc 454864, Int.ofNat 1275461, Int.negSucc 212125, Int.negSucc 945516, Int.ofNat 495412, Int.ofNat 321176, Int.negSucc 749330,
    Int.ofNat 362590, Int.ofNat 168974, Int.negSucc 632191, Int.ofNat 583960, Int.ofNat 163077, Int.negSucc 573920, Int.ofNat 340350, Int.ofNat 43311,
    Int.negSucc 182243, Int.ofNat 130396, Int.negSucc 110735, Int.ofNat 139501, Int.negSucc 126702, Int.ofNat 47611, Int.ofNat 43514, Int.negSucc 93445,
    Int.ofNat 94378, Int.negSucc 68785, Int.ofNat 40125, Int.negSucc 19605, Int.ofNat 8227, Int.negSucc 3013, Int.ofNat 973, Int.negSucc 279
],
  [
    Int.negSucc 6911018261493, Int.ofNat 12092026697307, Int.negSucc 7572872238707, Int.ofNat 1967755847340, Int.ofNat 2755389392884, Int.negSucc 5198766692564, Int.ofNat 5034583016429, Int.negSucc 2969801396623,
    Int.ofNat 264123454539, Int.ofNat 1902100324033, Int.negSucc 2888490925349, Int.ofNat 2707464930870, Int.negSucc 1821184781221, Int.ofNat 801618531533, Int.negSucc 52552940317, Int.negSucc 295657853794,
    Int.ofNat 328314595808, Int.negSucc 213685615933, Int.ofNat 89587028926, Int.negSucc 17132850540, Int.negSucc 5257356206, Int.ofNat 3684318602, Int.ofNat 837652710, Int.negSucc 1413167356,
    Int.negSucc 44929320, Int.ofNat 679318086, Int.negSucc 113504095, Int.negSucc 491494422, Int.ofNat 397022078, Int.ofNat 104750102, Int.negSucc 382660011, Int.ofNat 227394177,
    Int.ofNat 83251234, Int.negSucc 215803274, Int.ofNat 112339426, Int.ofNat 51105432, Int.negSucc 107922740, Int.ofNat 48211655, Int.ofNat 30391130, Int.negSucc 51212521,
    Int.ofNat 18823906, Int.ofNat 16664890, Int.negSucc 22276535, Int.ofNat 6255104, Int.ofNat 7981550, Int.negSucc 9181967, Int.ofNat 1645391, Int.ofNat 3013708,
    Int.negSucc 2364025, Int.ofNat 1598259, Int.negSucc 638436, Int.negSucc 344670, Int.ofNat 765738, Int.negSucc 1136035, Int.ofNat 1072140, Int.negSucc 212166,
    Int.negSucc 1488930, Int.ofNat 1857574, Int.negSucc 186193, Int.negSucc 1537697, Int.ofNat 1615632, Int.negSucc 64933, Int.negSucc 1302941, Int.ofNat 1183688,
    Int.negSucc 67000, Int.negSucc 811266, Int.ofNat 834987, Int.negSucc 320611, Int.negSucc 155215, Int.ofNat 323661, Int.negSucc 254958, Int.ofNat 120963,
    Int.negSucc 25823, Int.negSucc 13353, Int.ofNat 18659, Int.negSucc 12596, Int.ofNat 6323, Int.negSucc 2601, Int.ofNat 913, Int.negSucc 279
],
  [
    Int.ofNat 5648761684903, Int.negSucc 9866735518624, Int.ofNat 6287941467423, Int.negSucc 2294349483999, Int.negSucc 330920335473, Int.ofNat 696231904707, Int.ofNat 828473085612, Int.negSucc 2972243446246,
    Int.ofNat 4364305708061, Int.negSucc 4262925262886, Int.ofNat 2816963117037, Int.negSucc 802989797040, Int.negSucc 906977465076, Int.ofNat 1793936472891, Int.negSucc 1836132196327, Int.ofNat 1358711064680,
    Int.negSucc 761065618436, Int.ofNat 308202954199, Int.negSucc 72780809300, Int.negSucc 2183798827, Int.ofNat 6153348337, Int.ofNat 1535204610, Int.negSucc 2401459111, Int.negSucc 239840137,
    Int.ofNat 1120142191, Int.negSucc 55649816, Int.negSucc 709126217, Int.ofNat 273803589, Int.ofNat 466609697, Int.negSucc 540102144, Int.ofNat 20326414, Int.ofNat 392140447,
    Int.negSucc 311126091, Int.negSucc 35825777, Int.ofNat 230715866, Int.negSucc 141151782, Int.negSucc 47431410, Int.ofNat 120665875, Int.negSucc 51185571, Int.negSucc 41288497,
    Int.ofNat 59858129, Int.negSucc 14638294, Int.negSucc 26869516, Int.ofNat 26724743, Int.negSucc 2147598, Int.negSucc 13475469, Int.ofNat 9144412, Int.ofNat 1518007,
    Int.negSucc 4450617, Int.ofNat 1107346, Int.ofNat 1506845, Int.negSucc 508170, Int.negSucc 1783127, Int.ofNat 1725038, Int.ofNat 508234, Int.negSucc 2790053,
    Int.ofNat 2153343, Int.ofNat 923246, Int.negSucc 2954161, Int.ofNat 1858750, Int.ofNat 1044341, Int.negSucc 2390056, Int.ofNat 1142895, Int.ofNat 736938,
    Int.negSucc 1341482, Int.ofNat 674924, Int.ofNat 136302, Int.negSucc 402194, Int.ofNat 239162, Int.negSucc 25867, Int.negSucc 51646, Int.ofNat 24594,
    Int.ofNat 20301, Int.negSucc 39807, Int.ofNat 35500, Int.negSucc 22694, Int.ofNat 11609, Int.negSucc 4983, Int.ofNat 1842, Int.negSucc 595
],
  [
    Int.ofNat 14583691641228, Int.negSucc 25257275922793, Int.ofNat 15221410310623, Int.negSucc 3283905438045, Int.negSucc 5894237747779, Int.ofNat 9384326426118, Int.negSucc 7103631456821, Int.ofNat 1412566789624,
    Int.ofNat 4396841530839, Int.negSucc 7777919562125, Int.ofNat 7896556966100, Int.negSucc 5555202224348, Int.ofNat 2361098191304, Int.ofNat 245918773213, Int.negSucc 1579755856064, Int.ofNat 1736721936321,
    Int.negSucc 1241901095381, Int.ofNat 631431790722, Int.negSucc 207849605063, Int.ofNat 21136946139, Int.ofNat 15981992463, Int.negSucc 3887225922, Int.negSucc 4785362980, Int.ofNat 2490996710,
    Int.ofNat 1513017262, Int.negSucc 1710688220, Int.negSucc 272444802, Int.ofNat 1210651934, Int.negSucc 444793883, Int.negSucc 575660057, Int.ofNat 678216492, Int.negSucc 67519421,
    Int.negSucc 404911618, Int.ofNat 324766125, Int.ofNat 36786415, Int.negSucc 235107028, Int.ofNat 143707108, Int.ofNat 46258073, Int.negSucc 122835842, Int.ofNat 60060041,
    Int.ofNat 29075416, Int.negSucc 54116290, Int.ofNat 21063532, Int.ofNat 14120646, Int.negSucc 18189168, Int.ofNat 2823646, Int.ofNat 6177989, Int.negSucc 2351727,
    Int.negSucc 3079232, Int.ofNat 2897287, Int.ofNat 1423705, Int.negSucc 4696738, Int.ofNat 2539748, Int.ofNat 1965986, Int.negSucc 3959617, Int.ofNat 2046564,
    Int.ofNat 974614, Int.negSucc 2644831, Int.ofNat 2130538, Int.ofNat 213917, Int.negSucc 2017776, Int.ofNat 1678568, Int.negSucc 63272, Int.negSucc 1064844,
    Int.ofNat 1022552, Int.negSucc 386915, Int.negSucc 133878, Int.ofNat 317514, Int.negSucc 280185, Int.ofNat 173869, Int.negSucc 75242, Int.ofNat 8046,
    Int.ofNat 25431, Int.negSucc 32951, Int.ofNat 26569, Int.negSucc 16637, Int.ofNat 8633, Int.negSucc 3825, Int.ofNat 1473, Int.negSucc 498
],
  [
    Int.ofNat 10610103136342, Int.negSucc 18623719728252, Int.ofNat 11717135306164, Int.negSucc 2800532474260, Int.negSucc 5303507542807, Int.ofNat 10306521845488, Int.negSucc 11229895492620, Int.ofNat 8598798241154,
    Int.negSucc 4026504005126, Int.negSucc 567984069808, Int.ofNat 3728775269876, Int.negSucc 4893784337365, Int.ofNat 4366941151889, Int.negSucc 2944476914026, Int.ofNat 1445370376200, Int.negSucc 381921557571,
    Int.negSucc 123325325457, Int.ofNat 218981499058, Int.negSucc 134446558870, Int.ofNat 38101113003, Int.ofNat 6482550634, Int.negSucc 9041517509, Int.negSucc 203404037, Int.ofNat 3747841042,
    Int.negSucc 1198304285, Int.negSucc 1475320864, Int.ofNat 1305814452, Int.ofNat 306680484, Int.negSucc 1056450665, Int.ofNat 447456217, Int.ofNat 434368846, Int.negSucc 613677753,
    Int.ofNat 148386477, Int.ofNat 295325483, Int.negSucc 303342967, Int.ofNat 23864750, Int.ofNat 176031352, Int.negSucc 135624845, Int.negSucc 19842358, Int.ofNat 100814012,
    Int.negSucc 57608364, Int.negSucc 23763066, Int.ofNat 53135915, Int.negSucc 22545199, Int.negSucc 16794029, Int.ofNat 24882966, Int.negSucc 7232375, Int.negSucc 8445287,
    Int.ofNat 9814480, Int.negSucc 2627558, Int.negSucc 3041588, Int.ofNat 2326387, Int.negSucc 53399, Int.ofNat 141152, Int.negSucc 1394505, Int.ofNat 455325,
    Int.ofNat 2062512, Int.negSucc 2672072, Int.ofNat 150688, Int.ofNat 2969303, Int.negSucc 2766677, Int.negSucc 639464, Int.ofNat 3076998, Int.negSucc 1960176,
    Int.negSucc 934876, Int.ofNat 2395272, Int.negSucc 1507103, Int.negSucc 250702, Int.ofNat 1257776, Int.negSucc 1152060, Int.ofNat 508652, Int.ofNat 50666,
    Int.negSucc 293607, Int.ofNat 293188, Int.negSucc 198682, Int.ofNat 106756, Int.negSucc 48114, Int.ofNat 18706, Int.negSucc 6377, Int.ofNat 1927
],
  [
    Int.negSucc 22394539329827, Int.ofNat 38908565866895, Int.negSucc 23861005836046, Int.ofNat 6087940498755, Int.ofNat 7373221822892, Int.negSucc 12223586864198, Int.ofNat 8550998616277, Int.negSucc 107323210267,
    Int.negSucc 8094082608531, Int.ofNat 12352805067076, Int.negSucc 11675618340639, Int.ofNat 7529378184742, Int.negSucc 2468852068562, Int.negSucc 1367255407711, Int.ofNat 3090227964207, Int.negSucc 3011173254277,
    Int.ofNat 2031389422924, Int.negSucc 988272446852, Int.ofNat 309765839995, Int.negSucc 26724113593, Int.negSucc 23793490652, Int.ofNat 4161650599, Int.ofNat 7522471485, Int.negSucc 3178062491,
    Int.negSucc 2532137769, Int.ofNat 2374929529, Int.ofNat 499508035, Int.negSucc 1558328793, Int.ofNat 368181876, Int.ofNat 851288901, Int.negSucc 737314340, Int.negSucc 125925632,
    Int.ofNat 576738843, Int.negSucc 292636179, Int.negSucc 184815945, Int.ofNat 311938125, Int.negSucc 87626579, Int.negSucc 143669997, Int.ofNat 154153950, Int.negSucc 13624333,
    Int.negSucc 87303890, Int.ofNat 69649616, Int.ofNat 3457941, Int.negSucc 42531836, Int.ofNat 25397469, Int.ofNat 5858786, Int.negSucc 14408711, Int.ofNat 5063863,
    Int.ofNat 3791842, Int.negSucc 3170684, Int.negSucc 2807106, Int.ofNat 2887295, Int.ofNat 2896377, Int.negSucc 5577032, Int.ofNat 1264839, Int.ofNat 4461699,
    Int.negSucc 5518931, Int.ofNat 1037502, Int.ofNat 4791654, Int.negSucc 5442661, Int.ofNat 70693, Int.ofNat 4862323, Int.negSucc 4047177, Int.negSucc 589342,
    Int.ofNat 3602555, Int.negSucc 2747969, Int.ofNat 60833, Int.ofNat 1699844, Int.negSucc 1710812, Int.ofNat 796208, Int.ofNat 40430, Int.negSucc 404158,
    Int.ofNat 400884, Int.negSucc 262009, Int.ofNat 133040, Int.negSucc 55433, Int.ofNat 19379, Int.negSucc 5715, Int.ofNat 1407, Int.negSucc 278
]
]

private def st_HH_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 14753741485509, Int.ofNat 25829499711363, Int.negSucc 16128280698446, Int.ofNat 3832059689937, Int.ofNat 6972205081129, Int.negSucc 13165381393572, Int.ofNat 13679366010562, Int.negSucc 9610717888233,
    Int.ofNat 3430117863210, Int.ofNat 2235733467142, Int.negSucc 5643864655423, Int.ofNat 6375369916073, Int.negSucc 5115454962875, Int.ofNat 3034524152456, Int.negSucc 1156302881362, Int.ofNat 2165708035,
    Int.ofNat 416366333873, Int.negSucc 377164601962, Int.ofNat 190669570739, Int.negSucc 45772561326, Int.negSucc 10271952006, Int.ofNat 10502735015, Int.ofNat 1209597281, Int.negSucc 4556425637,
    Int.ofNat 1060549988, Int.ofNat 1822688274, Int.negSucc 1309278407, Int.negSucc 495015617, Int.ofNat 1095601433, Int.negSucc 298934350, Int.negSucc 556750316, Int.ofNat 568568180,
    Int.negSucc 10019541, Int.negSucc 368553593, Int.ofNat 251762109, Int.ofNat 76610837, Int.negSucc 223981149, Int.ofNat 104962936, Int.ofNat 80927277, Int.negSucc 133067811,
    Int.ofNat 48029765, Int.ofNat 50082112, Int.negSucc 71331164, Int.ofNat 24672654, Int.ofNat 21365656, Int.negSucc 27382207, Int.ofNat 10456967, Int.ofNat 3641862,
    Int.negSucc 5166612, Int.negSucc 280768, Int.negSucc 252703, Int.ofNat 6116360, Int.negSucc 5736053, Int.negSucc 2491142, Int.ofNat 8247344, Int.negSucc 6282563,
    Int.negSucc 682529, Int.ofNat 7371222, Int.negSucc 7302807, Int.negSucc 210790, Int.ofNat 7051035, Int.negSucc 5932714, Int.negSucc 717087, Int.ofNat 5109011,
    Int.negSucc 3873415, Int.ofNat 16013, Int.ofNat 2372102, Int.negSucc 2196983, Int.ofNat 824122, Int.ofNat 262273, Int.negSucc 603599, Int.ofNat 470999,
    Int.negSucc 234590, Int.ofNat 74079, Int.negSucc 5703, Int.negSucc 10555, Int.ofNat 8755, Int.negSucc 4484, Int.ofNat 1793, Int.negSucc 599
],
  [
    Int.ofNat 20186926270826, Int.negSucc 35103482420799, Int.ofNat 21624057831727, Int.negSucc 5721506097731, Int.negSucc 6294978331555, Int.ofNat 10592117462860, Int.negSucc 7283888519592, Int.negSucc 236524258824,
    Int.ofNat 7471043638311, Int.negSucc 11130838642643, Int.ofNat 10373357534173, Int.negSucc 6556977352314, Int.ofNat 1990986802727, Int.ofNat 1417625207602, Int.negSucc 2901179040689, Int.ofNat 2768994145193,
    Int.negSucc 1847620953316, Int.ofNat 891170176087, Int.negSucc 276715840764, Int.ofNat 23207520575, Int.ofNat 21074571102, Int.negSucc 3381956347, Int.negSucc 6745092512, Int.ofNat 2705036327,
    Int.ofNat 2308058122, Int.negSucc 2077123028, Int.negSucc 449257363, Int.ofNat 1317371578, Int.negSucc 269168988, Int.negSucc 720145171, Int.ofNat 547896687, Int.ofNat 189539982,
    Int.negSucc 496074450, Int.ofNat 177902794, Int.ofNat 231775904, Int.negSucc 281845787, Int.ofNat 37391375, Int.ofNat 165462474, Int.negSucc 142591939, Int.negSucc 4409978,
    Int.ofNat 90620959, Int.negSucc 60628802, Int.negSucc 11918987, Int.ofNat 40843281, Int.negSucc 16516155, Int.negSucc 11382560, Int.ofNat 12708352, Int.ofNat 1573763,
    Int.negSucc 9762697, Int.ofNat 2579471, Int.ofNat 9239668, Int.negSucc 9026303, Int.negSucc 2100715, Int.ofNat 8889004, Int.negSucc 6069220, Int.negSucc 675580,
    Int.ofNat 6067547, Int.negSucc 6114682, Int.ofNat 486665, Int.ofNat 5145346, Int.negSucc 5005418, Int.ofNat 232985, Int.ofNat 3446716, Int.negSucc 3122045,
    Int.ofNat 616205, Int.ofNat 1214114, Int.negSucc 1462139, Int.ofNat 856398, Int.negSucc 243272, Int.negSucc 84734, Int.ofNat 195594, Int.negSucc 205235,
    Int.ofNat 173725, Int.negSucc 126487, Int.ofNat 79611, Int.negSucc 43383, Int.ofNat 20569, Int.negSucc 8542, Int.ofNat 3128, Int.negSucc 1016
],
  [
    Int.ofNat 12646314327300, Int.negSucc 22093127754238, Int.ofNat 13691896167977, Int.negSucc 3149616817548, Int.negSucc 5937818017493, Int.ofNat 10913904246951, Int.negSucc 10995873503205, Int.ofNat 7298622395198,
    Int.negSucc 2054232640444, Int.negSucc 2496996168184, Int.ofNat 4986615403738, Int.negSucc 5221983899824, Int.ofNat 3912398568151, Int.negSucc 2091322596073, Int.ofNat 583922760528, Int.ofNat 250452230814,
    Int.negSucc 474683712206, Int.ofNat 359312157872, Int.negSucc 166155041783, Int.ofNat 36080634462, Int.ofNat 9515769951, Int.negSucc 8148076645, Int.negSucc 1483023901, Int.ofNat 3662351288,
    Int.negSucc 633628018, Int.negSucc 1517356240, Int.ofNat 951454427, Int.ofNat 444138738, Int.negSucc 799115766, Int.ofNat 137058040, Int.ofNat 457632507, Int.negSucc 378498673,
    Int.negSucc 70985954, Int.ofNat 310428794, Int.negSucc 161280997, Int.negSucc 105475171, Int.ofNat 192097718, Int.negSucc 69109675, Int.negSucc 82628634, Int.ofNat 110601065,
    Int.negSucc 31657240, Int.negSucc 46459392, Int.ofNat 55844531, Int.negSucc 13052050, Int.negSucc 21991845, Int.ofNat 20965472, Int.negSucc 2624089, Int.negSucc 8844254,
    Int.ofNat 5656285, Int.ofNat 3935246, Int.negSucc 5072523, Int.negSucc 2353156, Int.ofNat 5402034, Int.negSucc 1754024, Int.negSucc 1940850, Int.ofNat 3692922,
    Int.negSucc 3102900, Int.negSucc 502220, Int.ofNat 4065843, Int.negSucc 3277622, Int.negSucc 754389, Int.ofNat 3053125, Int.negSucc 1867668, Int.negSucc 257345,
    Int.ofNat 978470, Int.negSucc 528170, Int.ofNat 134266, Int.negSucc 199705, Int.ofNat 352582, Int.negSucc 282790, Int.ofNat 49608, Int.ofNat 150242,
    Int.negSucc 220497, Int.ofNat 188717, Int.negSucc 121718, Int.ofNat 64047, Int.negSucc 28549, Int.ofNat 11017, Int.negSucc 3731, Int.ofNat 1120
],
  [
    Int.negSucc 13950149700983, Int.ofNat 24190210154949, Int.negSucc 14731194715557, Int.ofNat 3657829897939, Int.ofNat 4557123528569, Int.negSucc 7260441306228, Int.ofNat 4646678485882, Int.ofNat 772051281588,
    Int.negSucc 5769119003494, Int.ofNat 8068837595517, Int.negSucc 7195154293918, Int.ofNat 4235339267269, Int.negSucc 896448295932, Int.negSucc 1474877727342, Int.ofNat 2394369667586, Int.negSucc 2154105910909,
    Int.ofNat 1390131797956, Int.negSucc 651836507473, Int.ofNat 195111362737, Int.negSucc 13531278644, Int.negSucc 15301379126, Int.ofNat 1694445278, Int.ofNat 5044856717, Int.negSucc 1686196860,
    Int.negSucc 1851490865, Int.ofNat 1466562531, Int.ofNat 397455464, Int.negSucc 937813692, Int.ofNat 144690460, Int.ofNat 513656421, Int.negSucc 331107231, Int.negSucc 187706766,
    Int.ofNat 348140767, Int.negSucc 79931994, Int.negSucc 201974281, Int.ofNat 200035673, Int.negSucc 3585133, Int.negSucc 133592556, Int.ofNat 98781056, Int.ofNat 13976022,
    Int.negSucc 68857609, Int.ofNat 37529223, Int.ofNat 16157826, Int.negSucc 31235423, Int.ofNat 7751034, Int.ofNat 14457791, Int.negSucc 12977092, Int.negSucc 1645276,
    Int.ofNat 10608201, Int.negSucc 6201750, Int.negSucc 3562755, Int.ofNat 6302708, Int.negSucc 2343739, Int.negSucc 837788, Int.ofNat 1885189, Int.negSucc 2418965,
    Int.ofNat 1808939, Int.ofNat 645796, Int.negSucc 2700549, Int.ofNat 2129849, Int.ofNat 128125, Int.negSucc 1792612, Int.ofNat 1857595, Int.negSucc 800589,
    Int.negSucc 446933, Int.ofNat 1169859, Int.negSucc 1122609, Int.ofNat 555207, Int.ofNat 54619, Int.negSucc 378941, Int.ofNat 392516, Int.negSucc 250964,
    Int.ofNat 105312, Int.negSucc 19142, Int.negSucc 12303, Int.ofNat 15281, Int.negSucc 9863, Int.ofNat 4804, Int.negSucc 1931, Int.ofNat 665
],
  [
    Int.negSucc 11558075808049, Int.ofNat 20308210068103, Int.negSucc 12929416281445, Int.ofNat 3652109472741, Int.ofNat 4381619120396, Int.negSucc 8845927007963, Int.ofNat 9047427660625, Int.negSucc 5948220222481,
    Int.ofNat 1487023275193, Int.ofNat 2387327980626, Int.negSucc 4483724165026, Int.ofNat 4634383513631, Int.negSucc 3456210740606, Int.ofNat 1847021678089, Int.negSucc 521748797410, Int.negSucc 210948072598,
    Int.ofNat 409365515328, Int.negSucc 311023931235, Int.ofNat 144364619639, Int.negSucc 31879641621, Int.negSucc 7802362390, Int.ofNat 6962652650, Int.ofNat 1162145806, Int.negSucc 3071558584,
    Int.ofNat 583940872, Int.ofNat 1219049248, Int.negSucc 798426109, Int.negSucc 308222615, Int.ofNat 594934773, Int.negSucc 92569926, Int.negSucc 343880684, Int.ofNat 262518719,
    Int.ofNat 77672111, Int.negSucc 235705636, Int.ofNat 103971918, Int.ofNat 93665989, Int.negSucc 139654303, Int.ofNat 35781836, Int.ofNat 70546604, Int.negSucc 76380400,
    Int.ofNat 9319703, Int.ofNat 43485246, Int.negSucc 38587649, Int.ofNat 716181, Int.ofNat 23837302, Int.negSucc 18102197, Int.negSucc 579639, Int.ofNat 10898276,
    Int.negSucc 7853716, Int.ofNat 385239, Int.ofNat 2444258, Int.negSucc 2114049, Int.ofNat 2488268, Int.negSucc 2120733, Int.negSucc 408542, Int.ofNat 3269356,
    Int.negSucc 3492034, Int.ofNat 575041, Int.ofNat 2997327, Int.negSucc 3986129, Int.ofNat 1269200, Int.ofNat 2624274, Int.negSucc 3928833, Int.ofNat 1706401,
    Int.ofNat 1491901, Int.negSucc 2816488, Int.ofNat 1833443, Int.negSucc 76070, Int.negSucc 986739, Int.ofNat 1038971, Int.negSucc 569522, Int.ofNat 111314,
    Int.ofNat 119839, Int.negSucc 160404, Int.ofNat 117538, Int.negSucc 65163, Int.ofNat 29766, Int.negSucc 11629, Int.ofNat 3965, Int.negSucc 1195
],
  [
    Int.ofNat 14637626728375, Int.negSucc 25576404282899, Int.ofNat 16071970899047, Int.negSucc 4727667626103, Int.negSucc 4088363846028, Int.ofNat 7640310898225, Int.negSucc 5855835994777, Int.ofNat 929079968067,
    Int.ofNat 4105863207716, Int.negSucc 6934920665469, Int.ofNat 6840585532185, Int.negSucc 4600090429452, Int.ofNat 1694047247466, Int.ofNat 590517217637, Int.negSucc 1679017231638, Int.ofNat 1707819633647,
    Int.negSucc 1181517151309, Int.ofNat 589140123558, Int.negSucc 192047350274, Int.ofNat 20486821674, Int.ofNat 13565243999, Int.negSucc 3374379645, Int.negSucc 3999622247, Int.ofNat 2106615567,
    Int.ofNat 1184516104, Int.negSucc 1413521519, Int.negSucc 45165428, Int.ofNat 731397531, Int.negSucc 252864772, Int.negSucc 321728825, Int.ofNat 290776592, Int.ofNat 78794777,
    Int.negSucc 241664194, Int.ofNat 77405355, Int.ofNat 129964420, Int.negSucc 139303489, Int.negSucc 1887380, Int.ofNat 102436684, Int.negSucc 71614568, Int.negSucc 20046088,
    Int.ofNat 63199627, Int.negSucc 32845493, Int.negSucc 16480413, Int.ofNat 32319561, Int.negSucc 13060793, Int.negSucc 9162193, Int.ofNat 12760595, Int.negSucc 3429040,
    Int.negSucc 3060719, Int.ofNat 1401319, Int.ofNat 753856, Int.ofNat 1336788, Int.negSucc 3572883, Int.ofNat 2059644, Int.ofNat 2217732, Int.negSucc 5014635,
    Int.ofNat 3317590, Int.ofNat 1847670, Int.negSucc 5732595, Int.ofNat 4025773, Int.ofNat 1796046, Int.negSucc 5606197, Int.ofNat 3806198, Int.ofNat 971630,
    Int.negSucc 3840408, Int.ofNat 3044995, Int.negSucc 497870, Int.negSucc 1311749, Int.ofNat 1563244, Int.negSucc 893454, Int.ofNat 171565, Int.ofNat 204837,
    Int.negSucc 270164, Int.ofNat 196393, Int.negSucc 107471, Int.ofNat 48110, Int.negSucc 18259, Int.ofNat 5984, Int.negSucc 1710, Int.ofNat 427
],
  [
    Int.ofNat 2632946662033, Int.negSucc 4622553574086, Int.ofNat 2876622149185, Int.negSucc 526161923463, Int.negSucc 1766874282992, Int.ofNat 3383236560674, Int.negSucc 3944621113767, Int.ofNat 3429585897473,
    Int.negSucc 2156533236915, Int.ofNat 637837533334, Int.ofNat 629996527656, Int.negSucc 1344434856792, Int.ofNat 1467537592719, Int.negSucc 1173354685817, Int.ofNat 719408826205, Int.negSucc 318870296023,
    Int.ofNat 72751780948, Int.ofNat 24247498209, Int.negSucc 32445432283, Int.ofNat 12959769125, Int.ofNat 855171160, Int.negSucc 3081103301, Int.ofNat 386446653, Int.ofNat 1198555214,
    Int.negSucc 643447743, Int.negSucc 321740719, Int.ofNat 462987700, Int.negSucc 17418529, Int.negSucc 265624741, Int.ofNat 134044608, Int.ofNat 106701382, Int.negSucc 143632221,
    Int.negSucc 710975, Int.ofNat 108769164, Int.negSucc 63764524, Int.negSucc 48689344, Int.ofNat 90456274, Int.negSucc 32507223, Int.negSucc 46924561, Int.ofNat 65492000,
    Int.negSucc 21379653, Int.negSucc 26812090, Int.ofNat 37250237, Int.negSucc 14667235, Int.negSucc 9872691, Int.ofNat 14756310, Int.negSucc 6182988, Int.negSucc 296363,
    Int.ofNat 717274, Int.negSucc 488204, Int.ofNat 2601574, Int.negSucc 4729482, Int.ofNat 3433074, Int.ofNat 1814701, Int.negSucc 6266631, Int.ofNat 5503085,
    Int.ofNat 86330, Int.negSucc 6059089, Int.ofNat 6773667, Int.negSucc 902441, Int.negSucc 5796906, Int.ofNat 6503372, Int.negSucc 1260946, Int.negSucc 3954317,
    Int.ofNat 4695067, Int.negSucc 1844637, Int.negSucc 1129405, Int.ofNat 2163550, Int.negSucc 1544552, Int.ofNat 489598, Int.ofNat 199105, Int.negSucc 402643,
    Int.ofNat 332802, Int.negSucc 197988, Int.ofNat 94907, Int.negSucc 38346, Int.ofNat 13364, Int.negSucc 4071, Int.ofNat 1092, Int.negSucc 259
],
  [
    Int.negSucc 10318755098260, Int.ofNat 18057553813130, Int.negSucc 11386251870827, Int.ofNat 3301321448428, Int.ofNat 3201169920036, Int.negSucc 6159035766586, Int.ofNat 5365671804515, Int.negSucc 2168274883015,
    Int.negSucc 1427044527287, Int.ofNat 3782246125344, Int.negSucc 4253064116864, Int.ofNat 3194555766843, Int.negSucc 1498430225880, Int.ofNat 19057503667, Int.ofNat 794766396662, Int.negSucc 946561231394,
    Int.ofNat 706715111364, Int.negSucc 375031404289, Int.ofNat 132266488313, Int.negSucc 18468080063, Int.negSucc 8388073424, Int.ofNat 3357734160, Int.ofNat 2141363317, Int.negSucc 1706415126,
    Int.negSucc 425300244, Int.ofNat 938561952, Int.negSucc 154176787, Int.negSucc 413941889, Int.ofNat 259123503, Int.ofNat 106164087, Int.negSucc 179564022, Int.ofNat 5872829,
    Int.ofNat 112520731, Int.negSucc 49574333, Int.negSucc 69283133, Int.ofNat 88924919, Int.negSucc 10175354, Int.negSucc 62825675, Int.ofNat 60189791, Int.negSucc 4701105,
    Int.negSucc 34830104, Int.ofNat 29900376, Int.negSucc 4156802, Int.negSucc 12178126, Int.ofNat 9162315, Int.ofNat 128861, Int.negSucc 795386, Int.negSucc 3573564,
    Int.ofNat 2698410, Int.ofNat 2542691, Int.negSucc 6309764, Int.ofNat 5723416, Int.ofNat 473257, Int.negSucc 6990129, Int.ofNat 7013008, Int.negSucc 1025011,
    Int.negSucc 5335455, Int.ofNat 7062139, Int.negSucc 2757312, Int.negSucc 3926378, Int.ofNat 6760390, Int.negSucc 3414406, Int.negSucc 2172127, Int.ofNat 4788514,
    Int.negSucc 3255223, Int.ofNat 141796, Int.ofNat 1839700, Int.negSucc 1985684, Int.ofNat 1112982, Int.negSucc 205288, Int.negSucc 290413, Int.ofNat 401325,
    Int.negSucc 318806, Int.ofNat 196058, Int.negSucc 101269, Int.ofNat 45523, Int.negSucc 18146, Int.ofNat 6483, Int.negSucc 2090, Int.ofNat 610
]
]

private def st_HH_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 4099875910684, Int.negSucc 7218578478250, Int.ofNat 4703494277580, Int.negSucc 1717186298343, Int.negSucc 582290634889, Int.ofNat 1491030243833, Int.negSucc 1025837927837, Int.negSucc 202144672493,
    Int.ofNat 1386889028148, Int.negSucc 1947140662759, Int.ofNat 1744786344113, Int.negSucc 1032407874867, Int.ofNat 222396151246, Int.ofNat 355883016662, Int.negSucc 582075766367, Int.ofNat 525695272879,
    Int.negSucc 340961967487, Int.ofNat 161517907910, Int.negSucc 49805475168, Int.ofNat 4619457391, Int.ofNat 3347301793, Int.negSucc 573529758, Int.negSucc 1001383658, Int.ofNat 361337883,
    Int.ofNat 358853153, Int.negSucc 276195993, Int.negSucc 89258652, Int.ofNat 180935929, Int.negSucc 25552770, Int.negSucc 83402054, Int.ofNat 44559315, Int.ofNat 25371378,
    Int.negSucc 22983259, Int.negSucc 26214629, Int.ofNat 36830773, Int.ofNat 5898993, Int.negSucc 44895262, Int.ofNat 36965696, Int.ofNat 6279187, Int.negSucc 35369894,
    Int.ofNat 25524600, Int.ofNat 998548, Int.negSucc 16786505, Int.ofNat 12458021, Int.ofNat 1150074, Int.negSucc 5275080, Int.negSucc 110768, Int.ofNat 2332141,
    Int.negSucc 33507, Int.negSucc 3247694, Int.ofNat 5415120, Int.negSucc 1309693, Int.negSucc 5879580, Int.ofNat 7144294, Int.negSucc 1674017, Int.negSucc 4610980,
    Int.ofNat 7003928, Int.negSucc 3666341, Int.negSucc 3145345, Int.ofNat 7090408, Int.negSucc 4310016, Int.negSucc 1760374, Int.ofNat 5017150, Int.negSucc 3607331,
    Int.ofNat 304688, Int.ofNat 1791700, Int.negSucc 1932571, Int.ofNat 1066406, Int.negSucc 217774, Int.negSucc 222162, Int.ofNat 323049, Int.negSucc 266299,
    Int.ofNat 175133, Int.negSucc 100033, Int.ofNat 51070, Int.negSucc 23500, Int.ofNat 9758, Int.negSucc 3654, Int.ofNat 1233, Int.negSucc 375
],
  [
    Int.ofNat 2422732243463, Int.negSucc 4162276335610, Int.ofNat 2406747754624, Int.negSucc 310611479438, Int.negSucc 1321482016558, Int.ofNat 1986375685919, Int.negSucc 1669124634909, Int.ofNat 766517989303,
    Int.ofNat 175206197694, Int.negSucc 741987336243, Int.ofNat 805513394179, Int.negSucc 499975909987, Int.ofNat 78846391507, Int.ofNat 241952156484, Int.negSucc 370624162521, Int.ofNat 334846602316,
    Int.negSucc 220635654896, Int.ofNat 107495278773, Int.negSucc 34891236083, Int.ofNat 3991613426, Int.ofNat 2318699304, Int.negSucc 695392100, Int.negSucc 610502977, Int.ofNat 368154143,
    Int.ofNat 174111512, Int.negSucc 244600115, Int.ofNat 18742165, Int.ofNat 116077917, Int.negSucc 69013238, Int.negSucc 18552833, Int.ofNat 27517442, Int.ofNat 14051576,
    Int.negSucc 32428373, Int.ofNat 4515007, Int.ofNat 34444962, Int.negSucc 38058789, Int.ofNat 10618617, Int.ofNat 18600893, Int.negSucc 27846913, Int.ofNat 13132796,
    Int.ofNat 3484880, Int.negSucc 9511515, Int.ofNat 8590137, Int.negSucc 2370791, Int.negSucc 773553, Int.negSucc 1261125, Int.negSucc 516143, Int.ofNat 3279323,
    Int.negSucc 3107136, Int.ofNat 4076790, Int.negSucc 2036607, Int.negSucc 5050398, Int.ofNat 7888436, Int.negSucc 3125305, Int.negSucc 3029925, Int.ofNat 6754477,
    Int.negSucc 6436016, Int.ofNat 237568, Int.ofNat 7515708, Int.negSucc 8233895, Int.ofNat 893663, Int.ofNat 6212835, Int.negSucc 6440396, Int.ofNat 1574774,
    Int.ofNat 2639682, Int.negSucc 3312429, Int.ofNat 1615852, Int.ofNat 142987, Int.negSucc 856877, Int.ofNat 722363, Int.negSucc 329450, Int.ofNat 42554,
    Int.ofNat 70856, Int.negSucc 78219, Int.ofNat 51328, Int.negSucc 26068, Int.ofNat 11055, Int.negSucc 4050, Int.ofNat 1306, Int.negSucc 375
],
  [
    Int.negSucc 3141177239023, Int.ofNat 5431227632718, Int.negSucc 3255399414013, Int.ofNat 687953108625, Int.ofNat 1263239754052, Int.negSucc 1999598037436, Int.ofNat 1556576901749, Int.negSucc 477843006073,
    Int.negSucc 544176272247, Int.ofNat 1031007158165, Int.negSucc 892085170847, Int.ofNat 360588769124, Int.ofNat 215727782465, Int.negSucc 579064433574, Int.ofNat 655231323986, Int.negSucc 522799402944,
    Int.ofNat 317021211103, Int.negSucc 143355089360, Int.ofNat 42505290005, Int.negSucc 3681780969, Int.negSucc 2784099473, Int.ofNat 464166609, Int.ofNat 772911667, Int.negSucc 260794398,
    Int.negSucc 281891881, Int.ofNat 205714592, Int.ofNat 71683714, Int.negSucc 144543475, Int.ofNat 37811003, Int.ofNat 40686554, Int.negSucc 21557581, Int.negSucc 16725983,
    Int.ofNat 11840452, Int.ofNat 21918768, Int.negSucc 32125531, Int.ofNat 8542447, Int.ofNat 15605572, Int.negSucc 19779412, Int.ofNat 5976922, Int.ofNat 5220201,
    Int.negSucc 2170230, Int.negSucc 2205560, Int.ofNat 1181241, Int.ofNat 3370028, Int.negSucc 8376247, Int.ofNat 5045103, Int.ofNat 3880160, Int.negSucc 7298828,
    Int.ofNat 6601746, Int.negSucc 3415813, Int.negSucc 4518400, Int.ofNat 9473980, Int.negSucc 5640262, Int.negSucc 1268465, Int.ofNat 6072904, Int.negSucc 8048953,
    Int.ofNat 4336604, Int.ofNat 4883912, Int.negSucc 10706670, Int.ofNat 5985341, Int.ofNat 4145840, Int.negSucc 9016783, Int.ofNat 5298033, Int.ofNat 1402577,
    Int.negSucc 4753492, Int.ofNat 3592284, Int.negSucc 687283, Int.negSucc 1257085, Int.ofNat 1550528, Int.negSucc 913245, Int.ofNat 207490, Int.ofNat 178615,
    Int.negSucc 264555, Int.ofNat 205224, Int.negSucc 120048, Int.ofNat 57988, Int.negSucc 24045, Int.ofNat 8739, Int.negSucc 2820, Int.ofNat 814
],
  [
    Int.ofNat 1066046358441, Int.negSucc 1838087067991, Int.ofNat 1085552012396, Int.negSucc 193934675264, Int.negSucc 492992688855, Int.ofNat 772388927206, Int.negSucc 656698234552, Int.ofNat 327582734191,
    Int.negSucc 12341684625, Int.negSucc 136875067843, Int.ofNat 96858680953, Int.ofNat 53126373424, Int.negSucc 203113671270, Int.ofNat 278130252455, Int.negSucc 264172889403, Int.ofNat 193452579053,
    Int.negSucc 111103808267, Int.ofNat 48345803113, Int.negSucc 14026452110, Int.ofNat 1351124907, Int.ofNat 764320931, Int.negSucc 149667528, Int.negSucc 181923883, Int.ofNat 60456336,
    Int.ofNat 50978226, Int.negSucc 21972683, Int.negSucc 32688221, Int.ofNat 33097142, Int.negSucc 3400599, Int.negSucc 9224028, Int.ofNat 6942503, Int.negSucc 5249019,
    Int.ofNat 9160137, Int.negSucc 9775416, Int.negSucc 12161, Int.ofNat 7096548, Int.negSucc 6374473, Int.ofNat 1200356, Int.ofNat 2795573, Int.ofNat 1525770,
    Int.negSucc 5179683, Int.ofNat 1857662, Int.ofNat 3307297, Int.negSucc 8270889, Int.ofNat 6841629, Int.ofNat 2120669, Int.negSucc 7528681, Int.ofNat 7501975,
    Int.negSucc 4413375, Int.negSucc 3657576, Int.ofNat 9836473, Int.negSucc 6961898, Int.negSucc 399286, Int.ofNat 5732346, Int.negSucc 8122747, Int.ofNat 5625805,
    Int.ofNat 2895647, Int.negSucc 10348161, Int.ofNat 8131074, Int.ofNat 1698918, Int.negSucc 8807140, Int.ofNat 7225125, Int.negSucc 503840, Int.negSucc 4447160,
    Int.ofNat 4618832, Int.negSucc 1820892, Int.negSucc 832333, Int.ofNat 1804858, Int.negSucc 1392631, Int.ofNat 549626, Int.ofNat 68219, Int.negSucc 308844,
    Int.ofNat 299060, Int.negSucc 201041, Int.ofNat 108715, Int.negSucc 49881, Int.ofNat 19937, Int.negSucc 7049, Int.ofNat 2226, Int.negSucc 632
],
  [
    Int.ofNat 461137100968, Int.negSucc 791240883991, Int.ofNat 464394156804, Int.negSucc 102476069140, Int.negSucc 129621049433, Int.ofNat 150357612303, Int.ofNat 4454556399, Int.negSucc 215703359947,
    Int.ofNat 355766247717, Int.negSucc 356063333477, Int.ofNat 230850450324, Int.negSucc 52308432862, Int.negSucc 98983364358, Int.ofNat 175394051029, Int.negSucc 175206874016, Int.ofNat 128450642466,
    Int.negSucc 71711232068, Int.ofNat 29053952493, Int.negSucc 6879566614, Int.negSucc 240722167, Int.ofNat 645743144, Int.ofNat 106220859, Int.negSucc 229993168, Int.negSucc 14288006,
    Int.ofNat 128055320, Int.negSucc 47989162, Int.negSucc 40481651, Int.ofNat 41555936, Int.ofNat 1400734, Int.negSucc 16571156, Int.negSucc 2708097, Int.ofNat 17237638,
    Int.negSucc 10618324, Int.negSucc 6625820, Int.ofNat 12505846, Int.negSucc 4668127, Int.negSucc 1246083, Int.ofNat 847752, Int.ofNat 3761159, Int.negSucc 4301575,
    Int.negSucc 3240188, Int.ofNat 8710701, Int.negSucc 7944381, Int.ofNat 2576259, Int.ofNat 5714090, Int.negSucc 9065366, Int.ofNat 5946683, Int.negSucc 1682374,
    Int.negSucc 3892466, Int.ofNat 8586963, Int.negSucc 6456854, Int.negSucc 398863, Int.ofNat 5530163, Int.negSucc 7643531, Int.ofNat 5866747, Int.ofNat 1716403,
    Int.negSucc 9926986, Int.ofNat 9356034, Int.ofNat 284909, Int.negSucc 8774085, Int.ofNat 8284689, Int.negSucc 1394866, Int.negSucc 4317686, Int.ofNat 4951197,
    Int.negSucc 2157451, Int.negSucc 655755, Int.ofNat 1740214, Int.negSucc 1375949, Int.ofNat 560453, Int.ofNat 35765, Int.negSucc 267150, Int.ofNat 262211,
    Int.negSucc 176124, Int.ofNat 95200, Int.negSucc 43863, Int.ofNat 17725, Int.negSucc 6387, Int.ofNat 2074, Int.negSucc 611, Int.ofNat 164
],
  [
    Int.negSucc 817352336219, Int.ofNat 1392455055926, Int.negSucc 783413884632, Int.ofNat 93836958552, Int.ofNat 380295546226, Int.negSucc 486854137357, Int.ofNat 277382361690, Int.ofNat 51436066345,
    Int.negSucc 285975085914, Int.ofNat 310175220267, Int.negSucc 144439178801, Int.negSucc 97466655010, Int.ofNat 290859180212, Int.negSucc 366427157976, Int.ofNat 328218838132, Int.negSucc 227872793433,
    Int.ofNat 123222074539, Int.negSucc 49175042033, Int.ofNat 11916488343, Int.negSucc 36467828, Int.negSucc 895203643, Int.negSucc 116293664, Int.ofNat 289683700, Int.ofNat 22606677,
    Int.negSucc 147758320, Int.ofNat 38097429, Int.ofNat 61570535, Int.negSucc 46430443, Int.negSucc 9037233, Int.ofNat 20666914, Int.ofNat 2912797, Int.negSucc 16841947,
    Int.ofNat 5975756, Int.ofNat 9905726, Int.negSucc 10511427, Int.ofNat 3079218, Int.ofNat 230735, Int.ofNat 1866507, Int.negSucc 2959366, Int.negSucc 3570412,
    Int.ofNat 10411776, Int.negSucc 8723619, Int.ofNat 672764, Int.ofNat 8314492, Int.negSucc 11009903, Int.ofNat 5279770, Int.ofNat 1461831, Int.negSucc 5661774,
    Int.ofNat 7692525, Int.negSucc 5346947, Int.negSucc 237388, Int.ofNat 5008283, Int.negSucc 7338126, Int.ofNat 6386289, Int.ofNat 10535, Int.negSucc 8944730,
    Int.ofNat 11143449, Int.negSucc 2610024, Int.negSucc 8283638, Int.ofNat 10616287, Int.negSucc 3640354, Int.negSucc 4302522, Int.ofNat 6425920, Int.negSucc 3257987,
    Int.negSucc 670235, Int.ofNat 2311764, Int.negSucc 1761612, Int.ofNat 546770, Int.ofNat 245281, Int.negSucc 436088, Int.ofNat 308378, Int.negSucc 136182,
    Int.ofNat 30843, Int.ofNat 8378, Int.negSucc 13708, Int.ofNat 9049, Int.negSucc 4376, Int.ofNat 1735, Int.negSucc 589, Int.ofNat 175
],
  [
    Int.ofNat 520631239876, Int.negSucc 866113989165, Int.ofNat 426103428909, Int.ofNat 71606809320, Int.negSucc 414385903667, Int.ofNat 495212140183, Int.negSucc 353760575224, Int.ofNat 131057102012,
    Int.ofNat 24415027956, Int.negSucc 37335458437, Int.negSucc 70928894209, Int.ofNat 217473463013, Int.negSucc 318167811435, Int.ofNat 332540128985, Int.negSucc 272114393659, Int.ofNat 178361157988,
    Int.negSucc 92293987181, Int.ofNat 35424447942, Int.negSucc 8254897921, Int.ofNat 27964671, Int.ofNat 546621764, Int.ofNat 94806046, Int.negSucc 164076610, Int.negSucc 33370369,
    Int.ofNat 84981975, Int.negSucc 5800307, Int.negSucc 45249817, Int.ofNat 23659707, Int.ofNat 8348369, Int.negSucc 9168965, Int.negSucc 5430031, Int.ofNat 8698449,
    Int.ofNat 2547298, Int.negSucc 10369250, Int.ofNat 8195517, Int.negSucc 2623704, Int.negSucc 923833, Int.ofNat 1764615, Int.negSucc 4963847, Int.ofNat 8692575,
    Int.negSucc 6581819, Int.negSucc 605072, Int.ofNat 8532248, Int.negSucc 10988382, Int.ofNat 5366605, Int.ofNat 2107845, Int.negSucc 6668216, Int.ofNat 7777630,
    Int.negSucc 5122144, Int.ofNat 252586, Int.ofNat 4520419, Int.negSucc 7579262, Int.ofNat 7210444, Int.negSucc 1227696, Int.negSucc 8097789, Int.ofNat 12251406,
    Int.negSucc 5368415, Int.negSucc 6829890, Int.ofNat 12337195, Int.negSucc 6613007, Int.negSucc 3245734, Int.ofNat 7872339, Int.negSucc 5193798, Int.negSucc 60202,
    Int.ofNat 3010900, Int.negSucc 2679623, Int.ofNat 909715, Int.ofNat 435268, Int.negSucc 797049, Int.ofNat 548737, Int.negSucc 194655, Int.negSucc 20858,
    Int.ofNat 87038, Int.negSucc 75622, Int.ofNat 45521, Int.negSucc 22019, Int.ofNat 9030, Int.negSucc 3224, Int.ofNat 1017, Int.negSucc 286
],
  [
    Int.ofNat 67166060914, Int.negSucc 139564239974, Int.ofNat 153315433981, Int.negSucc 171048802285, Int.ofNat 188403518200, Int.negSucc 203060879653, Int.ofNat 214273679207, Int.negSucc 220820884989,
    Int.ofNat 219640059183, Int.negSucc 206769813788, Int.ofNat 180147660863, Int.negSucc 142037911270, Int.ofNat 99033316275, Int.negSucc 59377826209, Int.ofNat 29368643733, Int.negSucc 11088951979,
    Int.ofNat 2618969505, Int.negSucc 79591066, Int.negSucc 83781158, Int.negSucc 109878107, Int.ofNat 89978984, Int.ofNat 18094300, Int.negSucc 48800930, Int.ofNat 5568006,
    Int.ofNat 29080987, Int.negSucc 22387637, Int.ofNat 669689, Int.ofNat 5801135, Int.ofNat 2709820, Int.negSucc 6998259, Int.ofNat 865639, Int.ofNat 8166531,
    Int.negSucc 10399249, Int.ofNat 5649822, Int.negSucc 1063321, Int.negSucc 1591957, Int.ofNat 3547248, Int.negSucc 6114478, Int.ofNat 7761006, Int.negSucc 4274667,
    Int.negSucc 2629470, Int.ofNat 7966987, Int.negSucc 8636821, Int.ofNat 3913558, Int.ofNat 2167578, Int.negSucc 5669427, Int.ofNat 6723018, Int.negSucc 5131812,
    Int.ofNat 740249, Int.ofNat 4597719, Int.negSucc 8385671, Int.ofNat 7772419, Int.negSucc 1159596, Int.negSucc 8413635, Int.ofNat 12792899, Int.negSucc 6238714,
    Int.negSucc 6309964, Int.ofNat 12967890, Int.negSucc 7988578, Int.negSucc 2431415, Int.ofNat 8278157, Int.negSucc 6218557, Int.ofNat 601097, Int.ofNat 3072052,
    Int.negSucc 3126000, Int.ofNat 1268233, Int.ofNat 355092, Int.negSucc 907501, Int.ofNat 689386, Int.negSucc 274946, Int.negSucc 7251, Int.ofNat 108960,
    Int.negSucc 104202, Int.ofNat 67115, Int.negSucc 34557, Int.ofNat 15087, Int.negSucc 5746, Int.ofNat 1941, Int.negSucc 587, Int.ofNat 160
]
]

private def st_HH_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 206375347308, Int.ofNat 357744327328, Int.negSucc 221131936590, Int.ofNat 71246388355, Int.ofNat 23464259236, Int.negSucc 31996643977, Int.negSucc 26355331061, Int.ofNat 99300217051,
    Int.negSucc 135312862983, Int.ofNat 111819937703, Int.negSucc 42294826419, Int.negSucc 37984275038, Int.ofNat 95037970830, Int.negSucc 113080541075, Int.ofNat 97339142084, Int.negSucc 65150034197,
    Int.ofNat 33779636911, Int.negSucc 12670662439, Int.ofNat 2660038111, Int.ofNat 188861094, Int.negSucc 223457459, Int.negSucc 75310071, Int.ofNat 75749595, Int.ofNat 31556374,
    Int.negSucc 54084316, Int.ofNat 8791843, Int.ofNat 21085325, Int.negSucc 11616269, Int.negSucc 4143855, Int.ofNat 2622826, Int.ofNat 8227013, Int.negSucc 11886861,
    Int.ofNat 4427209, Int.ofNat 3747812, Int.negSucc 6677767, Int.ofNat 6102247, Int.negSucc 5106768, Int.ofNat 4531774, Int.negSucc 914373, Int.negSucc 4923298,
    Int.ofNat 8478753, Int.negSucc 7521743, Int.ofNat 2076837, Int.ofNat 3861457, Int.negSucc 6648896, Int.ofNat 6846045, Int.negSucc 4438957, Int.negSucc 282648,
    Int.ofNat 5629114, Int.negSucc 9310554, Int.ofNat 7699648, Int.ofNat 22538, Int.negSucc 9538097, Int.ofNat 13066830, Int.negSucc 6024526, Int.negSucc 6642660,
    Int.ofNat 13528955, Int.negSucc 8602157, Int.negSucc 2301257, Int.ofNat 8725111, Int.negSucc 6740147, Int.ofNat 779146, Int.ofNat 3177349, Int.negSucc 3254586,
    Int.ofNat 1313423, Int.ofNat 336557, Int.negSucc 858917, Int.ofNat 624782, Int.negSucc 234830, Int.negSucc 7120, Int.ofNat 82017, Int.negSucc 71585,
    Int.ofNat 41798, Int.negSucc 19384, Int.ofNat 7600, Int.negSucc 2609, Int.ofNat 804, Int.negSucc 228, Int.ofNat 60, Int.negSucc 15
],
  [
    Int.negSucc 807534286, Int.ofNat 3676837633, Int.negSucc 8343076163, Int.ofNat 12343449157, Int.negSucc 13457469511, Int.ofNat 12514238768, Int.negSucc 12918004822, Int.ofNat 18004763194,
    Int.negSucc 28254420483, Int.ofNat 40466344122, Int.negSucc 49498905826, Int.ofNat 51283956552, Int.negSucc 45049628580, Int.ofNat 33415209266, Int.negSucc 20611419775, Int.ofNat 10203290826,
    Int.negSucc 3733710862, Int.ofNat 779800680, Int.ofNat 49940165, Int.negSucc 66715544, Int.negSucc 13474147, Int.ofNat 12923003, Int.ofNat 14624526, Int.negSucc 15741732,
    Int.negSucc 1196086, Int.ofNat 11429554, Int.negSucc 8927870, Int.ofNat 4417091, Int.negSucc 5129141, Int.ofNat 6963265, Int.negSucc 5092740, Int.negSucc 971858,
    Int.ofNat 6471371, Int.negSucc 8375675, Int.ofNat 7678886, Int.negSucc 5196794, Int.ofNat 1783596, Int.ofNat 2833754, Int.negSucc 7475679, Int.ofNat 8984997,
    Int.negSucc 6504528, Int.ofNat 1015128, Int.ofNat 4850934, Int.negSucc 8018251, Int.ofNat 7846545, Int.negSucc 4392080, Int.negSucc 1690771, Int.ofNat 7699051,
    Int.negSucc 10207218, Int.ofNat 6640538, Int.ofNat 2202757, Int.negSucc 10956487, Int.ofNat 12715922, Int.negSucc 4816426, Int.negSucc 7293754, Int.ofNat 13484211,
    Int.negSucc 8602157, Int.negSucc 2068278, Int.ofNat 8731134, Int.negSucc 7173628, Int.ofNat 1245480, Int.ofNat 3078689, Int.negSucc 3493106, Int.ofNat 1596397,
    Int.ofNat 209691, Int.negSucc 884275, Int.ofNat 703760, Int.negSucc 294202, Int.ofNat 15744, Int.ofNat 82175, Int.negSucc 78882, Int.ofNat 48155,
    Int.negSucc 23032, Int.ofNat 9255, Int.negSucc 3242, Int.ofNat 1018, Int.negSucc 293, Int.ofNat 79, Int.negSucc 20, Int.ofNat 5
],
  [
    Int.ofNat 12846962913, Int.negSucc 25752264522, Int.ofNat 25866608665, Int.negSucc 25927258753, Int.ofNat 25898153920, Int.negSucc 25846949143, Int.ofNat 25804838592, Int.negSucc 25582270996,
    Int.ofNat 24726152184, Int.negSucc 22728769807, Int.ofNat 19365890671, Int.negSucc 14929282169, Int.ofNat 10161814904, Int.negSucc 5928773978, Int.ofNat 2833890447, Int.negSucc 1015082139,
    Int.ofNat 208796176, Int.ofNat 15496017, Int.negSucc 20466672, Int.negSucc 1324225, Int.ofNat 3298210, Int.ofNat 1338783, Int.ofNat 903631, Int.negSucc 7026837,
    Int.ofNat 9704652, Int.negSucc 8245858, Int.ofNat 5223731, Int.negSucc 3424444, Int.ofNat 1218978, Int.ofNat 2229028, Int.negSucc 6003879, Int.ofNat 8526631,
    Int.negSucc 7896129, Int.ofNat 5307426, Int.negSucc 1334055, Int.negSucc 3129956, Int.ofNat 6674224, Int.negSucc 8796004, Int.ofNat 7518502, Int.negSucc 3113319,
    Int.negSucc 2506669, Int.ofNat 7579610, Int.negSucc 9293314, Int.ofNat 7061115, Int.negSucc 1911247, Int.negSucc 5033230, Int.ofNat 10067889, Int.negSucc 10091052,
    Int.ofNat 4378580, Int.ofNat 5125540, Int.negSucc 12360960, Int.ofNat 11772545, Int.negSucc 2807646, Int.negSucc 8453010, Int.ofNat 13292813, Int.negSucc 7998642,
    Int.negSucc 2301257, Int.ofNat 8731134, Int.negSucc 7318584, Int.ofNat 1493207, Int.ofNat 2999555, Int.negSucc 3648713, Int.ofNat 1814596, Int.ofNat 95564,
    Int.negSucc 895925, Int.ofNat 769817, Int.negSucc 349309, Int.ofNat 39456, Int.ofNat 80663, Int.negSucc 85291, Int.ofNat 54314, Int.negSucc 26748,
    Int.ofNat 11002, Int.negSucc 3932, Int.ofNat 1256, Int.negSucc 367, Int.ofNat 100, Int.negSucc 26, Int.ofNat 6, Int.negSucc 1
],
  [
    Int.negSucc 6891067096, Int.ofNat 13691671814, Int.negSucc 13417202961, Int.ofNat 12952548842, Int.negSucc 12292277514, Int.ofNat 11431005841, Int.negSucc 10358766305, Int.ofNat 9066325679,
    Int.negSucc 7565911516, Int.ofNat 5921767220, Int.negSucc 4261377585, Int.ofNat 2752880418, Int.negSucc 1546895491, Int.ofNat 721198447, Int.negSucc 254754462, Int.ofNat 53160212,
    Int.ofNat 1659279, Int.negSucc 1668416, Int.negSucc 5133799, Int.ofNat 6936980, Int.negSucc 6830827, Int.ofNat 7463360, Int.negSucc 8319003, Int.ofNat 7122567,
    Int.negSucc 4364701, Int.ofNat 747756, Int.ofNat 2534815, Int.negSucc 5432192, Int.ofNat 7931293, Int.negSucc 8948951, Int.ofNat 8178520, Int.negSucc 5030335,
    Int.ofNat 521834, Int.ofNat 4164786, Int.negSucc 8076552, Int.ofNat 9692321, Int.negSucc 8638568, Int.ofNat 4593411, Int.ofNat 1490255, Int.negSucc 7199251,
    Int.ofNat 10587654, Int.negSucc 9860000, Int.ofNat 4924599, Int.ofNat 2219026, Int.negSucc 8970396, Int.ofNat 11903743, Int.negSucc 8854093, Int.ofNat 816593,
    Int.ofNat 8381481, Int.negSucc 13173612, Int.ofNat 9913284, Int.negSucc 91933, Int.negSucc 9843352, Int.ofNat 12802944, Int.negSucc 6805728, Int.negSucc 2960445,
    Int.ofNat 8725111, Int.negSucc 7173628, Int.ofNat 1493207, Int.ofNat 2969627, Int.negSucc 3725043, Int.ofNat 1952007, Int.ofNat 9604, Int.negSucc 899003,
    Int.ofNat 820734, Int.negSucc 396525, Int.ofNat 61927, Int.ofNat 78012, Int.negSucc 90657, Int.ofNat 60027, Int.negSucc 30375, Int.ofNat 12773,
    Int.negSucc 4653, Int.ofNat 1511, Int.negSucc 448, Int.ofNat 124, Int.negSucc 32, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 2137492384, Int.negSucc 4221242542, Int.ofNat 4062436099, Int.negSucc 3803645182, Int.ofNat 3455344055, Int.negSucc 3031434574, Int.ofNat 2552086823, Int.negSucc 2042405228,
    Int.ofNat 1534946135, Int.negSucc 1065609432, Int.ofNat 669334670, Int.negSucc 369660567, Int.ofNat 172544553, Int.negSucc 64293259, Int.ofNat 18387389, Int.negSucc 6371221,
    Int.ofNat 6430660, Int.negSucc 7977179, Int.ofNat 7654576, Int.negSucc 6613279, Int.ofNat 4965857, Int.negSucc 3049659, Int.ofNat 351253, Int.ofNat 2731134,
    Int.negSucc 5458177, Int.ofNat 7622335, Int.negSucc 8424798, Int.ofNat 8193451, Int.negSucc 6276331, Int.ofNat 3013346, Int.ofNat 1095334, Int.negSucc 5412968,
    Int.ofNat 8368690, Int.negSucc 9591345, Int.ofNat 8181977, Int.negSucc 4289760, Int.negSucc 976534, Int.ofNat 6593997, Int.negSucc 10108118, Int.ofNat 10241191,
    Int.negSucc 6659661, Int.negSucc 43414, Int.ofNat 6943423, Int.negSucc 11299563, Int.ofNat 10971511, Int.negSucc 5010362, Int.negSucc 3776994, Int.ofNat 11077209,
    Int.negSucc 12786710, Int.ofNat 6969956, Int.ofNat 3075420, Int.negSucc 11083170, Int.ofNat 11823081, Int.negSucc 5071505, Int.negSucc 3930149, Int.ofNat 8661713,
    Int.negSucc 6740147, Int.ofNat 1245480, Int.ofNat 2999555, Int.negSucc 3725043, Int.ofNat 1998895, Int.negSucc 36512, Int.negSucc 898462, Int.ofNat 855193,
    Int.negSucc 432703, Int.ofNat 81054, Int.ofNat 74898, Int.negSucc 94909, Int.ofNat 65059, Int.negSucc 33745, Int.ofNat 14486, Int.negSucc 5373,
    Int.ofNat 1773, Int.negSucc 534, Int.ofNat 150, Int.negSucc 40, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 477954076, Int.ofNat 938985926, Int.negSucc 889476936, Int.ofNat 810967110, Int.negSucc 709343985, Int.ofNat 592224112, Int.negSucc 468744127, Int.ofNat 348339142,
    Int.negSucc 240263647, Int.ofNat 151435933, Int.negSucc 86037784, Int.ofNat 43540181, Int.negSucc 20399349, Int.ofNat 10065262, Int.negSucc 6766698, Int.ofNat 5526155,
    Int.negSucc 4426203, Int.ofNat 2572263, Int.negSucc 392377, Int.negSucc 1939330, Int.ofNat 4296528, Int.negSucc 6303215, Int.ofNat 7963975, Int.negSucc 8531359,
    Int.ofNat 8175520, Int.negSucc 6447363, Int.ofNat 3699696, Int.negSucc 163324, Int.negSucc 3777961, Int.ofNat 7073952, Int.negSucc 9320182, Int.ofNat 9442918,
    Int.negSucc 7397695, Int.ofNat 3401524, Int.ofNat 1931546, Int.negSucc 6863790, Int.ofNat 10241603, Int.negSucc 10502623, Int.ofNat 7157321, Int.negSucc 1233330,
    Int.negSucc 5706083, Int.ofNat 10737842, Int.negSucc 11599788, Int.ofNat 7671804, Int.ofNat 130927, Int.negSucc 8228333, Int.ofNat 12567714, Int.negSucc 10731359,
    Int.ofNat 3071839, Int.ofNat 6249405, Int.negSucc 11750468, Int.ofNat 10199432, Int.negSucc 2906815, Int.negSucc 5030902, Int.ofNat 8453403, Int.negSucc 6025897,
    Int.ofNat 779146, Int.ofNat 3078689, Int.negSucc 3648713, Int.ofNat 1952007, Int.negSucc 36512, Int.negSucc 897853, Int.ofNat 872546, Int.negSucc 455423,
    Int.ofNat 94978, Int.ofNat 72029, Int.negSucc 98040, Int.ofNat 69200, Int.negSucc 36689, Int.ofNat 16051, Int.negSucc 6056, Int.ofNat 2030,
    Int.negSucc 620, Int.ofNat 177, Int.negSucc 48, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85886744, Int.negSucc 168083002, Int.ofNat 157008263, Int.negSucc 140083349, Int.ofNat 118660231, Int.negSucc 95261823, Int.ofNat 71755026, Int.negSucc 50538357,
    Int.ofNat 32785423, Int.negSucc 19566606, Int.ofNat 10529933, Int.negSucc 5107458, Int.ofNat 1970465, Int.negSucc 49519, Int.negSucc 1468273, Int.ofNat 3045337,
    Int.negSucc 4517094, Int.ofNat 5994145, Int.negSucc 6968750, Int.ofNat 7641968, Int.negSucc 7513305, Int.ofNat 6774344, Int.negSucc 5150617, Int.ofNat 2795549,
    Int.ofNat 30660, Int.negSucc 3182813, Int.ofNat 5897884, Int.negSucc 8009461, Int.ofNat 8704258, Int.negSucc 7832815, Int.ofNat 5318299, Int.negSucc 1328339,
    Int.negSucc 3074592, Int.ofNat 7183396, Int.negSucc 9582240, Int.ofNat 9431419, Int.negSucc 6587572, Int.ofNat 1290316, Int.ofNat 4632128, Int.negSucc 9344549,
    Int.ofNat 10981250, Int.negSucc 8274060, Int.ofNat 2172117, Int.ofNat 5245814, Int.negSucc 10837208, Int.ofNat 11510368, Int.negSucc 6804100, Int.negSucc 1316496,
    Int.ofNat 8850503, Int.negSucc 11482304, Int.ofNat 7894452, Int.negSucc 505468, Int.negSucc 6043272, Int.ofNat 8003463, Int.negSucc 5054125, Int.ofNat 150265,
    Int.ofNat 3177349, Int.negSucc 3493106, Int.ofNat 1814596, Int.ofNat 9604, Int.negSucc 898462, Int.ofNat 872546, Int.negSucc 463168, Int.ofNat 102311,
    Int.ofNat 70025, Int.negSucc 100086, Int.ofNat 72283, Int.negSucc 39053, Int.ofNat 17380, Int.negSucc 6664, Int.ofNat 2268, Int.negSucc 703,
    Int.ofNat 203, Int.negSucc 55, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12000148, Int.ofNat 23286829, Int.negSucc 21248643, Int.ofNat 18129503, Int.negSucc 14286167, Int.ofNat 10178031, Int.negSucc 6140835, Int.ofNat 2604508,
    Int.ofNat 402569, Int.negSucc 2630536, Int.ofNat 4426197, Int.negSucc 5611124, Int.ofNat 6688053, Int.negSucc 7315532, Int.ofNat 7912543, Int.negSucc 7971432,
    Int.ofNat 7795874, Int.negSucc 6962164, Int.ofNat 5663988, Int.negSucc 3796627, Int.ofNat 1393024, Int.ofNat 1187997, Int.negSucc 4038232, Int.ofNat 6378795,
    Int.negSucc 8310117, Int.ofNat 9027172, Int.negSucc 8537661, Int.ofNat 6639962, Int.negSucc 3305196, Int.negSucc 638227, Int.ofNat 4993682, Int.negSucc 8311573,
    Int.ofNat 10046493, Int.negSucc 9466432, Int.ofNat 6167682, Int.negSucc 1266186, Int.negSucc 4584492, Int.ofNat 9183846, Int.negSucc 10960428, Int.ofNat 9273596,
    Int.negSucc 3822587, Int.negSucc 3123120, Int.ofNat 9095674, Int.negSucc 11727174, Int.ofNat 9056163, Int.negSucc 2536627, Int.negSucc 5088579, Int.ofNat 10311800,
    Int.negSucc 10088135, Int.ofNat 5039708, Int.ofNat 1860808, Int.negSucc 6744469, Int.ofNat 7238449, Int.negSucc 3873787, Int.negSucc 563231, Int.ofNat 3253220,
    Int.negSucc 3254586, Int.ofNat 1596397, Int.ofNat 95564, Int.negSucc 899003, Int.ofNat 855193, Int.negSucc 455423, Int.ofNat 102311, Int.ofNat 69307,
    Int.negSucc 101093, Int.ofNat 74183, Int.negSucc 40706, Int.ofNat 18395, Int.negSucc 7158, Int.ofNat 2471, Int.negSucc 776, Int.ofNat 227,
    Int.negSucc 63, Int.ofNat 16, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_bxc4_p8 : List (List Int) := [
  [
    Int.negSucc 1200241, Int.ofNat 2615112, Int.negSucc 2885293, Int.ofNat 3515206, Int.negSucc 4094459, Int.ofNat 4869977, Int.negSucc 5466121, Int.ofNat 6093647,
    Int.negSucc 6480011, Int.ofNat 6780807, Int.negSucc 6855728, Int.ofNat 6739434, Int.negSucc 6427539, Int.ofNat 5783623, Int.negSucc 4959261, Int.ofNat 3677958,
    Int.negSucc 2265035, Int.ofNat 412310, Int.ofNat 1433399, Int.negSucc 3455643, Int.ofNat 5225790, Int.negSucc 6652768, Int.ofNat 7520189, Int.negSucc 7455667,
    Int.ofNat 6618986, Int.negSucc 4616587, Int.ofNat 1975333, Int.ofNat 1262696, Int.negSucc 4473317, Int.ofNat 6925562, Int.negSucc 8337552, Int.ofNat 7775437,
    Int.negSucc 5598451, Int.ofNat 1819251, Int.ofNat 2730643, Int.negSucc 6538844, Int.ofNat 8944120, Int.negSucc 8417043, Int.ofNat 5185965, Int.negSucc 147361,
    Int.negSucc 5456943, Int.ofNat 8845950, Int.negSucc 8902714, Int.ofNat 5322515, Int.ofNat 993552, Int.negSucc 6603510, Int.ofNat 9164575, Int.negSucc 7441017,
    Int.ofNat 1939246, Int.ofNat 3880624, Int.negSucc 6953610, Int.ofNat 6137499, Int.negSucc 2565330, Int.negSucc 1270232, Int.ofNat 3260715, Int.negSucc 2932560,
    Int.ofNat 1313423, Int.ofNat 209691, Int.negSucc 895925, Int.ofNat 820734, Int.negSucc 432703, Int.ofNat 94978, Int.ofNat 70025, Int.negSucc 101093,
    Int.ofNat 74825, Int.negSucc 41556, Int.ofNat 19031, Int.negSucc 7508, Int.ofNat 2628, Int.negSucc 836, Int.ofNat 248, Int.negSucc 70,
    Int.ofNat 19, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2090056, Int.negSucc 4183342, Int.ofNat 4136580, Int.negSucc 4086883, Int.ofNat 3951000, Int.negSucc 3792836, Int.ofNat 3492703, Int.negSucc 3158861,
    Int.ofNat 2627826, Int.negSucc 2071030, Int.ofNat 1277601, Int.negSucc 488432, Int.negSucc 541234, Int.ofNat 1507886, Int.negSucc 2647751, Int.ofNat 3624726,
    Int.negSucc 4602623, Int.ofNat 5281199, Int.negSucc 5693080, Int.ofNat 5677734, Int.negSucc 5124307, Int.ofNat 4117651, Int.negSucc 2481491, Int.ofNat 585123,
    Int.ofNat 1650049, Int.negSucc 3683240, Int.ofNat 5355297, Int.negSucc 6247580, Int.ofNat 6033253, Int.negSucc 4767588, Int.ofNat 2321616, Int.ofNat 663285,
    Int.negSucc 3740388, Int.ofNat 6091210, Int.negSucc 6905101, Int.ofNat 5988508, Int.negSucc 3155542, Int.negSucc 714905, Int.ofNat 4503834, Int.negSucc 6993746,
    Int.ofNat 6929401, Int.negSucc 4304732, Int.negSucc 117002, Int.ofNat 4769892, Int.negSucc 7406491, Int.ofNat 7046584, Int.negSucc 3624142, Int.negSucc 1337583,
    Int.ofNat 5268423, Int.negSucc 6575452, Int.ofNat 4749609, Int.negSucc 1237607, Int.negSucc 1878759, Int.ofNat 3161439, Int.negSucc 2533397, Int.ofNat 987279,
    Int.ofNat 336557, Int.negSucc 884275, Int.ofNat 769817, Int.negSucc 396525, Int.ofNat 81054, Int.ofNat 72029, Int.negSucc 100086, Int.ofNat 74183,
    Int.negSucc 41556, Int.ofNat 19247, Int.negSucc 7689, Int.ofNat 2726, Int.negSucc 879, Int.ofNat 264, Int.negSucc 75, Int.ofNat 20,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 149001, Int.negSucc 425574, Int.ofNat 468811, Int.negSucc 760381, Int.ofNat 984318, Int.negSucc 1431546, Int.ofNat 1840218, Int.negSucc 2417200,
    Int.ofNat 2989471, Int.negSucc 3631392, Int.ofNat 4295923, Int.negSucc 4878579, Int.ofNat 5488175, Int.negSucc 5817701, Int.ofNat 6137531, Int.negSucc 5971430,
    Int.ofNat 5713038, Int.negSucc 4841884, Int.ofNat 3779759, Int.negSucc 2180965, Int.ofNat 357035, Int.ofNat 1624424, Int.negSucc 3687870, Int.ofNat 5267402,
    Int.negSucc 6551341, Int.ofNat 6742501, Int.negSucc 6170481, Int.ofNat 4435615, Int.negSucc 1801320, Int.negSucc 1160168, Int.ofNat 4361896, Int.negSucc 6477189,
    Int.ofNat 7504343, Int.negSucc 6653835, Int.ofNat 3924158, Int.negSucc 316346, Int.negSucc 3949190, Int.ofNat 6820488, Int.negSucc 7685549, Int.ofNat 6136771,
    Int.negSucc 1953553, Int.negSucc 2643373, Int.ofNat 6430525, Int.negSucc 7850677, Int.ofNat 5593644, Int.negSucc 1552779, Int.negSucc 2985359, Int.ofNat 5989457,
    Int.negSucc 5628881, Int.ofNat 3192401, Int.negSucc 14412, Int.negSucc 2310421, Int.ofNat 2933478, Int.negSucc 2073090, Int.ofNat 643672, Int.ofNat 459205,
    Int.negSucc 858917, Int.ofNat 703760, Int.negSucc 349309, Int.ofNat 61927, Int.ofNat 74898, Int.negSucc 98040, Int.ofNat 72283, Int.negSucc 40706,
    Int.ofNat 19031, Int.negSucc 7689, Int.ofNat 2760, Int.negSucc 901, Int.ofNat 274, Int.negSucc 79, Int.ofNat 22, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1647995, Int.ofNat 3383980, Int.negSucc 3386315, Int.ofNat 3558233, Int.negSucc 3639795, Int.ofNat 3869503, Int.negSucc 3998838, Int.ofNat 4234108,
    Int.negSucc 4353420, Int.ofNat 4509594, Int.negSucc 4530402, Int.ofNat 4491377, Int.negSucc 4299759, Int.ofNat 3937246, Int.negSucc 3420061, Int.ofNat 2643079,
    Int.negSucc 1745496, Int.ofNat 582578, Int.ofNat 606685, Int.negSucc 1918070, Int.ofNat 3090293, Int.negSucc 4076372, Int.ofNat 4716161, Int.negSucc 4802203,
    Int.ofNat 4390090, Int.negSucc 3254066, Int.ofNat 1677602, Int.ofNat 306143, Int.negSucc 2343841, Int.ofNat 3969632, Int.negSucc 5029234, Int.ofNat 4901051,
    Int.negSucc 3797107, Int.ofNat 1669480, Int.ofNat 1037808, Int.negSucc 3388224, Int.ofNat 5078424, Int.negSucc 5067110, Int.ofNat 3490897, Int.negSucc 794414,
    Int.negSucc 2465762, Int.ofNat 4575064, Int.negSucc 5002562, Int.ofNat 3456302, Int.negSucc 218793, Int.negSucc 2751570, Int.ofNat 4387849, Int.negSucc 4009859,
    Int.ofNat 1631015, Int.ofNat 986892, Int.negSucc 2514116, Int.ofNat 2577309, Int.negSucc 1577532, Int.ofNat 309982, Int.ofNat 561631, Int.negSucc 815827,
    Int.ofNat 624782, Int.negSucc 294202, Int.ofNat 39456, Int.ofNat 78012, Int.negSucc 94909, Int.ofNat 69200, Int.negSucc 39053, Int.ofNat 18395,
    Int.negSucc 7508, Int.ofNat 2726, Int.negSucc 901, Int.ofNat 277, Int.negSucc 81, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1306234, Int.negSucc 2579607, Int.ofNat 2577737, Int.negSucc 2510002, Int.ofNat 2458460, Int.negSucc 2341497, Int.ofNat 2211672, Int.negSucc 2020296,
    Int.ofNat 1775383, Int.negSucc 1481477, Int.ofNat 1089195, Int.negSucc 676772, Int.ofNat 132079, Int.ofNat 379542, Int.negSucc 1023281, Int.ofNat 1553203,
    Int.negSucc 2156425, Int.ofNat 2548694, Int.negSucc 2887962, Int.ofNat 2938418, Int.negSucc 2774831, Int.ofNat 2324661, Int.negSucc 1555891, Int.ofNat 643840,
    Int.ofNat 511504, Int.negSucc 1523215, Int.ofNat 2465640, Int.negSucc 2955490, Int.ofNat 2969525, Int.negSucc 2440198, Int.ofNat 1300988, Int.ofNat 56974,
    Int.negSucc 1570935, Int.ofNat 2682860, Int.negSucc 3137406, Int.ofNat 2809487, Int.negSucc 1539798, Int.negSucc 111880, Int.ofNat 1817320, Int.negSucc 2940540,
    Int.ofNat 2926666, Int.negSucc 1915633, Int.ofNat 77979, Int.ofNat 1871686, Int.negSucc 2945236, Int.ofNat 2987280, Int.negSucc 1738490, Int.negSucc 164144,
    Int.ofNat 1678885, Int.negSucc 2475432, Int.ofNat 2116745, Int.negSucc 1080005, Int.ofNat 12114, Int.ofNat 631134, Int.negSucc 753166, Int.ofNat 536136,
    Int.negSucc 234830, Int.ofNat 15744, Int.ofNat 80663, Int.negSucc 90657, Int.ofNat 65059, Int.negSucc 36689, Int.ofNat 17380, Int.negSucc 7158,
    Int.ofNat 2628, Int.negSucc 879, Int.ofNat 274, Int.negSucc 81, Int.ofNat 23, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 156813, Int.ofNat 223749, Int.negSucc 229808, Int.ofNat 59614, Int.ofNat 24275, Int.negSucc 271736, Int.ofNat 451703, Int.negSucc 767153,
    Int.ofNat 1041284, Int.negSucc 1398455, Int.ofNat 1743175, Int.negSucc 2086056, Int.ofNat 2439322, Int.negSucc 2673441, Int.ofNat 2922907, Int.negSucc 2922349,
    Int.ofNat 2914816, Int.negSucc 2560374, Int.ofNat 2153800, Int.negSucc 1410855, Int.ofNat 578989, Int.ofNat 404258, Int.negSucc 1447162, Int.ofNat 2289921,
    Int.negSucc 3048071, Int.ofNat 3243432, Int.negSucc 3130457, Int.ofNat 2370159, Int.negSucc 1181154, Int.negSucc 235958, Int.ofNat 1845660, Int.negSucc 2925057,
    Int.ofNat 3583647, Int.negSucc 3277054, Int.ofNat 2080538, Int.negSucc 439230, Int.negSucc 1638936, Int.ofNat 3012533, Int.negSucc 3551551, Int.ofNat 2952709,
    Int.negSucc 1055742, Int.negSucc 966024, Int.ofNat 2754060, Int.negSucc 3523722, Int.ofNat 2589968, Int.negSucc 1038205, Int.negSucc 873732, Int.ofNat 2250029,
    Int.negSucc 2218795, Int.ofNat 1594535, Int.negSucc 616336, Int.negSucc 228865, Int.ofNat 660112, Int.negSucc 671887, Int.ofNat 442003, Int.negSucc 174976,
    Int.negSucc 7120, Int.ofNat 82175, Int.negSucc 85291, Int.ofNat 60027, Int.negSucc 33745, Int.ofNat 16051, Int.negSucc 6664, Int.ofNat 2471,
    Int.negSucc 836, Int.ofNat 264, Int.negSucc 79, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 569758, Int.ofNat 1193701, Int.negSucc 1192669, Int.ofNat 1297198, Int.negSucc 1346190, Int.ofNat 1491022, Int.negSucc 1579449, Int.ofNat 1743519,
    Int.negSucc 1849416, Int.ofNat 1995762, Int.negSucc 2081088, Int.ofNat 2154049, Int.negSucc 2162777, Int.ofNat 2092832, Int.negSucc 1957904, Int.ofNat 1681300,
    Int.negSucc 1347825, Int.ofNat 845507, Int.negSucc 313581, Int.negSucc 337785, Int.ofNat 961684, Int.negSucc 1556417, Int.ofNat 2036252, Int.negSucc 2276853,
    Int.ofNat 2311209, Int.negSucc 1961155, Int.ofNat 1374417, Int.negSucc 493445, Int.negSucc 511650, Int.ofNat 1425975, Int.negSucc 2189047, Int.ofNat 2412253,
    Int.negSucc 2197778, Int.ofNat 1400519, Int.negSucc 188322, Int.negSucc 1003289, Int.ofNat 2088725, Int.negSucc 2425128, Int.ofNat 2047811, Int.negSucc 1030787,
    Int.negSucc 499313, Int.ofNat 1668010, Int.negSucc 2260176, Int.ofNat 1985083, Int.negSucc 752565, Int.negSucc 515749, Int.ofNat 1483752, Int.negSucc 1740569,
    Int.ofNat 1063672, Int.negSucc 218908, Int.negSucc 399547, Int.ofNat 646955, Int.negSucc 575741, Int.ofNat 347180, Int.negSucc 118224, Int.negSucc 27310,
    Int.ofNat 82017, Int.negSucc 78882, Int.ofNat 54314, Int.negSucc 30375, Int.ofNat 14486, Int.negSucc 6056, Int.ofNat 2268, Int.negSucc 776,
    Int.ofNat 248, Int.negSucc 75, Int.ofNat 22, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 574479, Int.negSucc 1141946, Int.ofNat 1151720, Int.negSucc 1146939, Int.ofNat 1153445, Int.negSucc 1143926, Int.ofNat 1134516, Int.negSucc 1107180,
    Int.ofNat 1063330, Int.negSucc 1000483, Int.ofNat 900833, Int.negSucc 784426, Int.ofNat 612030, Int.negSucc 432222, Int.ofNat 187019, Int.ofNat 45088,
    Int.negSucc 330843, Int.ofNat 570527, Int.negSucc 822320, Int.ofNat 989011, Int.negSucc 1100674, Int.ofNat 1100619, Int.negSucc 980071, Int.ofNat 761526,
    Int.negSucc 407446, Int.ofNat 30117, Int.ofNat 405039, Int.negSucc 743434, Int.ofNat 985333, Int.negSucc 1036646, Int.ofNat 869086, Int.negSucc 540088,
    Int.ofNat 46442, Int.ofNat 428690, Int.negSucc 819815, Int.ofNat 989647, Int.negSucc 860100, Int.ofNat 505319, Int.ofNat 32105, Int.negSucc 532312,
    Int.ofNat 827630, Int.negSucc 825111, Int.ofNat 479453, Int.ofNat 60893, Int.negSucc 551023, Int.ofNat 851372, Int.negSucc 760227, Int.ofNat 373392,
    Int.ofNat 88881, Int.negSucc 495777, Int.ofNat 595872, Int.negSucc 470700, Int.ofNat 256569, Int.negSucc 67619, Int.negSucc 43448, Int.ofNat 79877,
    Int.negSucc 71585, Int.ofNat 48155, Int.negSucc 26748, Int.ofNat 12773, Int.negSucc 5373, Int.ofNat 2030, Int.negSucc 703, Int.ofNat 227,
    Int.negSucc 70, Int.ofNat 20, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_HH_bxc4_p9 : List (List Int) := [
  [
    Int.negSucc 238634, Int.ofNat 441403, Int.negSucc 453766, Int.ofNat 395261, Int.negSucc 380227, Int.ofNat 297715, Int.negSucc 249018, Int.ofNat 141109,
    Int.negSucc 52670, Int.negSucc 78240, Int.ofNat 207269, Int.negSucc 349745, Int.ofNat 507453, Int.negSucc 635706, Int.ofNat 789502, Int.negSucc 861755,
    Int.ofNat 955730, Int.negSucc 922364, Int.ofNat 889314, Int.negSucc 716509, Int.ofNat 512844, Int.negSucc 219529, Int.negSucc 121953, Int.ofNat 433722,
    Int.negSucc 766379, Int.ofNat 926650, Int.negSucc 1027769, Int.ofNat 892980, Int.negSucc 617235, Int.ofNat 216801, Int.ofNat 303747, Int.negSucc 695297,
    Int.ofNat 1025599, Int.negSucc 1048323, Int.ofNat 800855, Int.negSucc 376050, Int.negSucc 263865, Int.ofNat 721460, Int.negSucc 1002132, Int.ofNat 942952,
    Int.negSucc 458057, Int.negSucc 87692, Int.ofNat 660260, Int.negSucc 987179, Int.ofNat 811870, Int.negSucc 495085, Int.negSucc 18744, Int.ofNat 455907,
    Int.negSucc 522611, Int.ofNat 515711, Int.negSucc 363937, Int.ofNat 174592, Int.negSucc 25380, Int.negSucc 54729, Int.ofNat 75706, Int.negSucc 63633,
    Int.ofNat 41798, Int.negSucc 23032, Int.ofNat 11002, Int.negSucc 4653, Int.ofNat 1773, Int.negSucc 620, Int.ofNat 203, Int.negSucc 63,
    Int.ofNat 19, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 37479, Int.ofNat 103328, Int.negSucc 97243, Int.ofNat 146930, Int.negSucc 163937, Int.ofNat 233161, Int.negSucc 273285, Int.ofNat 357635,
    Int.negSucc 418153, Int.ofNat 507844, Int.negSucc 580111, Int.ofNat 657143, Int.negSucc 723052, Int.ofNat 760178, Int.negSucc 790552, Int.ofNat 755300,
    Int.negSucc 714294, Int.ofNat 581659, Int.negSucc 441808, Int.ofNat 216196, Int.ofNat 15130, Int.negSucc 276821, Int.ofNat 530376, Int.negSucc 715425,
    Int.ofNat 860036, Int.negSucc 842979, Int.ofNat 746271, Int.negSucc 483558, Int.ofNat 134157, Int.ofNat 243509, Int.negSucc 636146, Int.ofNat 846819,
    Int.negSucc 932634, Int.ofNat 756069, Int.negSucc 372887, Int.negSucc 73200, Int.ofNat 586707, Int.negSucc 846823, Int.ofNat 874570, Int.negSucc 620465,
    Int.ofNat 72606, Int.ofNat 406694, Int.negSucc 771635, Int.ofNat 845010, Int.negSucc 497490, Int.ofNat 104239, Int.ofNat 305766, Int.negSucc 536679,
    Int.ofNat 418060, Int.negSucc 262624, Int.ofNat 104661, Int.ofNat 7261, Int.negSucc 60954, Int.ofNat 69706, Int.negSucc 55319, Int.ofNat 35489,
    Int.negSucc 19384, Int.ofNat 9255, Int.negSucc 3932, Int.ofNat 1511, Int.negSucc 534, Int.ofNat 177, Int.negSucc 55, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 128332, Int.negSucc 265536, Int.ofNat 266787, Int.negSucc 285287, Int.ofNat 295785, Int.negSucc 321834, Int.ofNat 339039, Int.negSucc 368293,
    Int.ofNat 387297, Int.negSucc 412314, Int.ofNat 425096, Int.negSucc 434982, Int.ofNat 430359, Int.negSucc 411954, Int.ofNat 377402, Int.negSucc 319311,
    Int.ofNat 245895, Int.negSucc 146017, Int.ofNat 36684, Int.ofNat 88463, Int.negSucc 209894, Int.ofNat 319940, Int.negSucc 406417, Int.ofNat 445740,
    Int.negSucc 441766, Int.ofNat 369248, Int.negSucc 248019, Int.ofNat 79907, Int.ofNat 112394, Int.negSucc 280243, Int.ofNat 416999, Int.negSucc 452852,
    Int.ofNat 403892, Int.negSucc 254392, Int.ofNat 27702, Int.ofNat 187698, Int.negSucc 381651, Int.ofNat 439943, Int.negSucc 367280, Int.ofNat 186896,
    Int.ofNat 85566, Int.negSucc 289825, Int.ofNat 392057, Int.negSucc 347376, Int.ofNat 136831, Int.ofNat 74674, Int.negSucc 232938, Int.ofNat 278579,
    Int.negSucc 172815, Int.ofNat 48810, Int.ofNat 30096, Int.negSucc 62465, Int.ofNat 62281, Int.negSucc 46969, Int.ofNat 29449, Int.negSucc 15938,
    Int.ofNat 7600, Int.negSucc 3242, Int.ofNat 1256, Int.negSucc 448, Int.ofNat 150, Int.negSucc 48, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99413, Int.ofNat 194776, Int.negSucc 199206, Int.ofNat 195465, Int.negSucc 199183, Int.ofNat 194599, Int.negSucc 195318, Int.ofNat 187775,
    Int.negSucc 182147, Int.ofNat 168915, Int.negSucc 153099, Int.ofNat 131630, Int.negSucc 102639, Int.ofNat 72008, Int.negSucc 29970, Int.negSucc 7188,
    Int.ofNat 56342, Int.negSucc 92254, Int.ofNat 135281, Int.negSucc 157473, Int.ofNat 176145, Int.negSucc 171825, Int.ofNat 151360, Int.negSucc 115938,
    Int.ofNat 58010, Int.negSucc 3768, Int.negSucc 64451, Int.ofNat 108121, Int.negSucc 142410, Int.ofNat 144672, Int.negSucc 115442, Int.ofNat 70718,
    Int.ofNat 1652, Int.negSucc 58938, Int.ofNat 107718, Int.negSucc 125361, Int.ofNat 100304, Int.negSucc 60018, Int.negSucc 7244, Int.ofNat 60819,
    Int.negSucc 85789, Int.ofNat 86545, Int.negSucc 43941, Int.negSucc 12947, Int.ofNat 55131, Int.negSucc 92927, Int.ofNat 81600, Int.negSucc 44042,
    Int.ofNat 7571, Int.ofNat 43814, Int.negSucc 60026, Int.ofNat 53961, Int.negSucc 38902, Int.ofNat 23865, Int.negSucc 12795, Int.ofNat 6092,
    Int.negSucc 2609, Int.ofNat 1018, Int.negSucc 367, Int.ofNat 124, Int.negSucc 40, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 43769, Int.negSucc 80413, Int.ofNat 84154, Int.negSucc 73760, Int.ofNat 73441, Int.negSucc 59485, Int.ofNat 53945, Int.negSucc 36093,
    Int.ofNat 24068, Int.negSucc 2569, Int.negSucc 16513, Int.ofNat 39956, Int.negSucc 64721, Int.ofNat 86075, Int.negSucc 111795, Int.ofNat 124417,
    Int.negSucc 142363, Int.ofNat 138351, Int.negSucc 137467, Int.ofNat 111535, Int.negSucc 83901, Int.ofNat 39326, Int.ofNat 11245, Int.negSucc 58045,
    Int.ofNat 109546, Int.negSucc 132180, Int.ofNat 149863, Int.negSucc 127662, Int.ofNat 88137, Int.negSucc 28566, Int.negSucc 48475, Int.ofNat 101955,
    Int.negSucc 149897, Int.ofNat 146820, Int.negSucc 107814, Int.ofNat 45290, Int.ofNat 48708, Int.negSucc 105671, Int.ofNat 139752, Int.negSucc 122266,
    Int.ofNat 44905, Int.ofNat 27670, Int.negSucc 102830, Int.ofNat 137623, Int.negSucc 98498, Int.ofNat 58226, Int.ofNat 7292, Int.negSucc 56220,
    Int.ofNat 49789, Int.negSucc 54655, Int.ofNat 45317, Int.negSucc 31399, Int.ofNat 18872, Int.negSucc 10025, Int.ofNat 4764, Int.negSucc 2047,
    Int.ofNat 804, Int.negSucc 293, Int.ofNat 100, Int.negSucc 32, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7124, Int.ofNat 9253, Int.negSucc 11001, Int.ofNat 2889, Int.negSucc 1130, Int.negSucc 9985, Int.ofNat 15554, Int.negSucc 29286,
    Int.ofNat 38706, Int.negSucc 53936, Int.ofNat 66442, Int.negSucc 80794, Int.ofNat 94108, Int.negSucc 103616, Int.ofNat 113412, Int.negSucc 112882,
    Int.ofNat 113082, Int.negSucc 97820, Int.ofNat 82634, Int.negSucc 51803, Int.ofNat 19974, Int.ofNat 19410, Int.negSucc 59491, Int.ofNat 91097,
    Int.negSucc 119730, Int.ofNat 123442, Int.negSucc 117550, Int.ofNat 83685, Int.negSucc 36122, Int.negSucc 19135, Int.ofNat 80801, Int.negSucc 116318,
    Int.ofNat 137571, Int.negSucc 117708, Int.ofNat 66679, Int.negSucc 4042, Int.negSucc 74455, Int.ofNat 115342, Int.negSucc 126302, Int.ofNat 95005,
    Int.negSucc 17026, Int.negSucc 50252, Int.ofNat 106639, Int.negSucc 122767, Int.ofNat 75786, Int.negSucc 27654, Int.negSucc 28472, Int.ofNat 62708,
    Int.negSucc 47449, Int.ofNat 36878, Int.negSucc 24677, Int.ofNat 14554, Int.negSucc 7662, Int.ofNat 3634, Int.negSucc 1567, Int.ofNat 620,
    Int.negSucc 228, Int.ofNat 79, Int.negSucc 26, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6418, Int.ofNat 15017, Int.negSucc 14772, Int.ofNat 18801, Int.negSucc 20529, Int.ofNat 26217, Int.negSucc 29850, Int.ofNat 36759,
    Int.negSucc 41958, Int.ofNat 49180, Int.negSucc 55076, Int.ofNat 61015, Int.negSucc 65946, Int.ofNat 68273, Int.negSucc 69713, Int.ofNat 65751,
    Int.negSucc 60765, Int.ofNat 48592, Int.negSucc 35177, Int.ofNat 15461, Int.ofNat 5241, Int.negSucc 27425, Int.ofNat 49028, Int.negSucc 64100,
    Int.ofNat 75313, Int.negSucc 72970, Int.ofNat 63040, Int.negSucc 40138, Int.ofNat 9124, Int.ofNat 22931, Int.negSucc 56375, Int.ofNat 73940,
    Int.negSucc 80216, Int.ofNat 65192, Int.negSucc 31689, Int.negSucc 5882, Int.ofNat 49443, Int.negSucc 71630, Int.ofNat 73449, Int.negSucc 52741,
    Int.ofNat 6466, Int.ofNat 33630, Int.negSucc 63999, Int.ofNat 71226, Int.negSucc 43083, Int.ofNat 11985, Int.ofNat 19806, Int.negSucc 38343,
    Int.ofNat 29075, Int.negSucc 18870, Int.ofNat 10938, Int.negSucc 5710, Int.ofNat 2704, Int.negSucc 1169, Int.ofNat 466, Int.negSucc 173,
    Int.ofNat 60, Int.negSucc 20, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7376, Int.negSucc 15231, Int.ofNat 15604, Int.negSucc 16891, Int.ofNat 18086, Int.negSucc 20046, Int.ofNat 21927, Int.negSucc 24283,
    Int.ofNat 26541, Int.negSucc 28805, Int.ofNat 30877, Int.negSucc 32298, Int.ofNat 33315, Int.negSucc 32919, Int.ofNat 31781, Int.negSucc 28600,
    Int.ofNat 24294, Int.negSucc 17855, Int.ofNat 10095, Int.negSucc 1108, Int.negSucc 8827, Int.ofNat 17912, Int.negSucc 26652, Int.ofNat 31876,
    Int.negSucc 34634, Int.ofNat 32221, Int.negSucc 25441, Int.ofNat 14832, Int.negSucc 163, Int.negSucc 13454, Int.ofNat 27075, Int.negSucc 34036,
    Int.ofNat 34770, Int.negSucc 27937, Int.ofNat 12430, Int.ofNat 3982, Int.negSucc 22072, Int.ofNat 32182, Int.negSucc 32097, Int.ofNat 23427,
    Int.negSucc 3812, Int.negSucc 14438, Int.ofNat 27428, Int.negSucc 31278, Int.ofNat 20322, Int.negSucc 5613, Int.negSucc 8103, Int.ofNat 16732,
    Int.negSucc 14032, Int.ofNat 8006, Int.negSucc 4148, Int.ofNat 1960, Int.negSucc 850, Int.ofNat 341, Int.negSucc 128, Int.ofNat 45,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_HH_bxc4_M : List (List Int) := st_HH_bxc4_p0 ++ st_HH_bxc4_p1 ++ st_HH_bxc4_p2 ++ st_HH_bxc4_p3 ++ st_HH_bxc4_p4 ++ st_HH_bxc4_p5 ++ st_HH_bxc4_p6 ++ st_HH_bxc4_p7 ++ st_HH_bxc4_p8 ++ st_HH_bxc4_p9
def st_HH_bxc4 : List (List Int) × Nat := (st_HH_bxc4_M, 8054952359486465)
private def bx_HH_4_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 6033118639857973119, Int.ofNat 11130177978041692489, Int.negSucc 8610112133471486560, Int.ofNat 5256890436354404619, Int.negSucc 1995372094798047284, Int.negSucc 410411581319414972, Int.ofNat 1595687737073130622, Int.negSucc 1648983270757004753,
    Int.ofNat 984877060135708769, Int.negSucc 118174326234365855, Int.negSucc 547677987430881648, Int.ofNat 832835436104302784, Int.negSucc 771716690896458666, Int.ofNat 520118319241750542, Int.negSucc 244743229784739518, Int.ofNat 49756478234627586,
    Int.ofNat 39946046240960885, Int.negSucc 53018096083798027, Int.ofNat 33120780764539724, Int.negSucc 11783254114212434, Int.ofNat 824664116960770, Int.ofNat 1398095427583918, Int.negSucc 381403063415988, Int.negSucc 376482031952070,
    Int.ofNat 263429822005652, Int.ofNat 63577517631337, Int.negSucc 141032992490130, Int.ofNat 27069361638945, Int.ofNat 55658436108700, Int.negSucc 33842664836648, Int.negSucc 19344719939708, Int.ofNat 31879497747102,
    Int.negSucc 7293225221137, Int.negSucc 12879403236285, Int.ofNat 10676868273156, Int.ofNat 402762438990, Int.negSucc 3262548860444, Int.negSucc 2383854001648, Int.ofNat 5268461381820, Int.negSucc 999071550119,
    Int.negSucc 5213232189917, Int.ofNat 6574890939196, Int.negSucc 1961568299487, Int.negSucc 3220557392490, Int.ofNat 4561936548697, Int.negSucc 2471133198411, Int.negSucc 453485241886, Int.ofNat 2080685521044,
    Int.negSucc 1857147445253, Int.ofNat 987858741205, Int.negSucc 228030750415, Int.negSucc 951374580871, Int.ofNat 1747418370362, Int.negSucc 1143045511871, Int.negSucc 192313205273, Int.ofNat 1454071980917,
    Int.negSucc 1816225885268, Int.ofNat 531957946071, Int.ofNat 1502638031941, Int.negSucc 2145599221255, Int.ofNat 438136181976, Int.ofNat 1703063145448, Int.negSucc 1746809469833, Int.ofNat 27668387051,
    Int.ofNat 1238546528153, Int.negSucc 1066771451071, Int.ofNat 89670206505, Int.ofNat 700921837153, Int.negSucc 799586561727, Int.ofNat 357441748581, Int.ofNat 72223461890, Int.negSucc 277461700579,
    Int.ofNat 313874963066, Int.negSucc 215405318015, Int.ofNat 130133101177, Int.negSucc 62034918271, Int.ofNat 26224407268, Int.negSucc 9975209382, Int.ofNat 3126974696, Int.negSucc 1005998992
],
  [
    Int.ofNat 11130177978041692489, Int.negSucc 20484203212167572338, Int.ofNat 15709296380517224605, Int.negSucc 9376698469375154730, Int.ofNat 3256776125022450680, Int.ofNat 1196740701910745596, Int.negSucc 3304085193019514477, Int.ofNat 3258533288451071189,
    Int.negSucc 1875044903219006749, Int.ofNat 150654208445549227, Int.ofNat 1143830743551482799, Int.negSucc 1676567962914094353, Int.ofNat 1530748383608101466, Int.negSucc 1020022032653323576, Int.ofNat 472598055416784218, Int.negSucc 89910120689557801,
    Int.negSucc 83181804540437315, Int.ofNat 105869431978540991, Int.negSucc 65101732265927011, Int.ofNat 22711459618223241, Int.negSucc 1314693039994376, Int.negSucc 2827152503849435, Int.ofNat 722575288092993, Int.ofNat 767415261542924,
    Int.negSucc 517994790674131, Int.negSucc 135157657569294, Int.ofNat 281420522694222, Int.negSucc 50526554520711, Int.negSucc 112216851787458, Int.ofNat 66273530862712, Int.ofNat 40011326517776, Int.negSucc 63592509613662,
    Int.ofNat 13872207271757, Int.ofNat 26195440801426, Int.negSucc 21361663534380, Int.negSucc 916842902838, Int.ofNat 6420988541128, Int.ofNat 4689979974979, Int.negSucc 10401616421582, Int.ofNat 1693543918563,
    Int.ofNat 10495208213527, Int.negSucc 12939756214694, Int.ofNat 3693633904639, Int.ofNat 6651463434758, Int.negSucc 8941531254743, Int.ofNat 4756621351108, Int.ofNat 1038977072734, Int.negSucc 4133437489975,
    Int.ofNat 3451879091588, Int.negSucc 1979539678936, Int.ofNat 505352338851, Int.ofNat 1776614809368, Int.negSucc 3437352859799, Int.ofNat 2521993764638, Int.ofNat 396805112121, Int.negSucc 3035234240130,
    Int.ofNat 3685882271162, Int.negSucc 1072261219697, Int.negSucc 3253263329023, Int.ofNat 4257669422274, Int.negSucc 581227059075, Int.negSucc 3267387896115, Int.ofNat 3336363920828, Int.negSucc 224663354567,
    Int.negSucc 2485135365651, Int.ofNat 2251271074018, Int.negSucc 102071157048, Int.negSucc 1461569341850, Int.ofNat 1508794916549, Int.negSucc 748771399055, Int.negSucc 129791216000, Int.ofNat 601689365499,
    Int.negSucc 588144097858, Int.ofNat 451722521192, Int.negSucc 250738980323, Int.ofNat 124998933695, Int.negSucc 52655607032, Int.ofNat 19072047133, Int.negSucc 6631121912, Int.ofNat 1801013108
],
  [
    Int.negSucc 8610112133471486560, Int.ofNat 15709296380517224605, Int.negSucc 11666471895546764316, Int.ofNat 6362940787543884598, Int.negSucc 1347384396774619487, Int.negSucc 2132995426247222975, Int.ofNat 3535007571902982176, Int.negSucc 3093817928685365545,
    Int.ofNat 1581269235270727293, Int.ofNat 99081974950211571, Int.negSucc 1278078191997727655, Int.ofNat 1700845203122843630, Int.negSucc 1488721220937853101, Int.ofNat 958840459391861297, Int.negSucc 423049894429210052, Int.ofNat 62460965805440404,
    Int.ofNat 92128314523677945, Int.negSucc 104972658504389565, Int.ofNat 61621674175728462, Int.negSucc 20209295637586308, Int.ofNat 372397627817906, Int.ofNat 2893203632695806, Int.negSucc 599416682950506, Int.negSucc 806901893415755,
    Int.ofNat 489252439048296, Int.ofNat 159131647797409, Int.negSucc 278810942555316, Int.ofNat 39559561260050, Int.ofNat 115488303838238, Int.negSucc 62436082145529, Int.negSucc 43018307895295, Int.ofNat 62915798099171,
    Int.negSucc 11780576991802, Int.negSucc 26826499527301, Int.ofNat 20556316437363, Int.ofNat 1599314937282, Int.negSucc 6369352640948, Int.negSucc 5222373002288, Int.ofNat 10458069183209, Int.negSucc 1462327083953,
    Int.negSucc 10792296883165, Int.ofNat 12983889822078, Int.negSucc 3456678988274, Int.negSucc 6734955835199, Int.ofNat 9080808504585, Int.negSucc 4720477322879, Int.negSucc 1100232632492, Int.ofNat 4212709382914,
    Int.negSucc 3669422019444, Int.ofNat 1915584283375, Int.negSucc 380938411064, Int.negSucc 1980057106814, Int.ofNat 3509170951403, Int.negSucc 2213748420498, Int.negSucc 487538040265, Int.ofNat 2967945364727,
    Int.negSucc 3597398680886, Int.ofNat 942176495648, Int.ofNat 3097171419778, Int.negSucc 4245909692173, Int.ofNat 750854741980, Int.ofNat 3470349093846, Int.negSucc 3444542737383, Int.negSucc 37067976475,
    Int.ofNat 2515779531754, Int.negSucc 2096880375856, Int.ofNat 123085255193, Int.ofNat 1425886451524, Int.negSucc 1588690800766, Int.ofNat 691135872052, Int.ofNat 163739220417, Int.negSucc 561379075551,
    Int.ofNat 625667053295, Int.negSucc 426188648118, Int.ofNat 255851018739, Int.negSucc 121428724899, Int.ofNat 51055039713, Int.negSucc 19352698178, Int.ofNat 6032525880, Int.negSucc 1934893538
],
  [
    Int.ofNat 5256890436354404619, Int.negSucc 9376698469375154730, Int.ofNat 6362940787543884598, Int.negSucc 2497306803527058177, Int.negSucc 991191981873103106, Int.ofNat 3149697489381786262, Int.negSucc 3624359360498895333, Int.ofNat 2700322335127569793,
    Int.negSucc 1076819927310112470, Int.negSucc 484756330947440760, Int.ofNat 1464183389186009210, Int.negSucc 1714866695448662616, Int.ofNat 1407080926319604411, Int.negSucc 856072597805840030, Int.ofNat 344543842047295519, Int.negSucc 21219692829172734,
    Int.negSucc 104111007579166061, Int.ofNat 102280415467017522, Int.negSucc 55683580836282205, Int.ofNat 16264167350022130, Int.ofNat 995556887033834, Int.negSucc 2919706247732141, Int.ofNat 386202058446487, Int.ofNat 862082141716733,
    Int.negSucc 437491995573034, Int.negSucc 196602728097583, Int.ofNat 272222669883656, Int.negSucc 21319202936003, Int.negSucc 119502254887857, Int.ofNat 55342040398331, Int.ofNat 48368118534089, Int.negSucc 61577172136017,
    Int.ofNat 8263313670103, Int.ofNat 28155252524406, Int.negSucc 19689556801170, Int.negSucc 2455452564456, Int.ofNat 6042005877819, Int.ofNat 5599570343852, Int.negSucc 10203719267985, Int.ofNat 603781556184,
    Int.ofNat 11217519058828, Int.negSucc 12581921195431, Int.ofNat 2754641254292, Int.ofNat 7234602387914, Int.negSucc 8849964049637, Int.ofNat 4304130633904, Int.ofNat 1427376494725, Int.negSucc 4242764697931,
    Int.ofNat 3356165545774, Int.negSucc 1845315858186, Int.ofNat 349526683243, Int.ofNat 1929168117701, Int.negSucc 3446340987248, Int.ofNat 2371174557405, Int.ofNat 588719696759, Int.negSucc 3148320081607,
    Int.ofNat 3613533382981, Int.negSucc 837364023183, Int.negSucc 3432162852741, Int.ofNat 4178133263704, Int.negSucc 324018432875, Int.negSucc 3404941911831, Int.ofNat 3223221434689, Int.negSucc 35446774595,
    Int.negSucc 2549504503132, Int.ofNat 2177649711662, Int.ofNat 4679352872, Int.negSucc 1512667134566, Int.ofNat 1487184605388, Int.negSucc 697976325978, Int.negSucc 165577357360, Int.ofNat 614701417130,
    Int.negSucc 584388808207, Int.ofNat 441590575040, Int.negSucc 242502225641, Int.ofNat 119537707588, Int.negSucc 49969395803, Int.ofNat 17902631189, Int.negSucc 6184511537, Int.ofNat 1659798855
],
  [
    Int.negSucc 1995372094798047284, Int.ofNat 3256776125022450680, Int.negSucc 1347384396774619487, Int.negSucc 991191981873103106, Int.ofNat 2887868822907013841, Int.negSucc 3712895853422698311, Int.ofNat 3310319994775873942, Int.negSucc 2002015314461601461,
    Int.ofNat 386864735492598335, Int.ofNat 946083080448918799, Int.negSucc 1647111301348094212, Int.ofNat 1685271804159278684, Int.negSucc 1274022696527147454, Int.ofNat 713639593790559245, Int.negSucc 244152843362781346, Int.negSucc 27270004119851911,
    Int.ofNat 115284584829213619, Int.negSucc 96426642020351238, Int.ofNat 47285632822895896, Int.negSucc 11259958102325881, Int.negSucc 2505183411845234, Int.ofNat 2806152942897614, Int.negSucc 83718266207478, Int.negSucc 914340248287867,
    Int.ofNat 356916830321506, Int.ofNat 244297407652212, Int.negSucc 258585920421287, Int.negSucc 3965430381228, Int.ofNat 123702008481202, Int.negSucc 45070181446707, Int.negSucc 54710229148730, Int.ofNat 59034687951043,
    Int.negSucc 3368162179888, Int.negSucc 29367669570144, Int.ofNat 17855371870699, Int.ofNat 3804877452624, Int.negSucc 5698100731923, Int.negSucc 6539593960056, Int.ofNat 10063664805235, Int.ofNat 185460479647,
    Int.negSucc 11781224589536, Int.ofNat 12364654860770, Int.negSucc 2041213018035, Int.negSucc 7544579461055, Int.ofNat 8881003612266, Int.negSucc 4035321286588, Int.negSucc 1657638849786, Int.ofNat 4335823577662,
    Int.negSucc 3519581466960, Int.ofNat 1731504353016, Int.negSucc 154469372511, Int.negSucc 2203343440372, Int.ofNat 3534671322924, Int.negSucc 1985348759139, Int.negSucc 794176631322, Int.ofNat 3132935202157,
    Int.negSucc 3473597463471, Int.ofNat 571350377978, Int.ofNat 3356593693237, Int.negSucc 4087868450485, Int.ofNat 371700983203, Int.ofNat 3644803513563, Int.negSucc 3281502650097, Int.negSucc 311959687800,
    Int.ofNat 2619518429547, Int.negSucc 1978994967117, Int.negSucc 44656419634, Int.ofNat 1492267283727, Int.negSucc 1552748559211, Int.ofNat 619276656281, Int.ofNat 219996837978, Int.negSucc 579075334038,
    Int.ofNat 618454101541, Int.negSucc 412138514588, Int.ofNat 242794821410, Int.negSucc 113727411705, Int.ofNat 47043128802, Int.negSucc 17646793596, Int.ofNat 5407801559, Int.negSucc 1718824383
],
  [
    Int.negSucc 410411581319414972, Int.ofNat 1196740701910745596, Int.negSucc 2132995426247222975, Int.ofNat 3149697489381786262, Int.negSucc 3712895853422698311, Int.ofNat 3487658426876874342, Int.negSucc 2483772334524830766, Int.ofNat 1029776472679983732,
    Int.ofNat 397229270145147659, Int.negSucc 1388745680654415226, Int.ofNat 1759858878670153165, Int.negSucc 1579198111877409249, Int.ofNat 1083203522863364598, Int.negSucc 539189566062958150, Int.ofNat 132855385501463760, Int.ofNat 74630288022025922,
    Int.negSucc 121400167054290893, Int.ofNat 86280662053766293, Int.negSucc 36757651076721015, Int.ofNat 5781890247971365, Int.ofNat 3808779096078533, Int.negSucc 2458474791420188, Int.negSucc 290251249041781, Int.ofNat 938714332417426,
    Int.negSucc 244385719583021, Int.negSucc 295083168216430, Int.ofNat 234028387109280, Int.ofNat 35316045790290, Int.negSucc 125374362182925, Int.ofNat 30733455897650, Int.ofNat 62248767787122, Int.negSucc 54952389301328,
    Int.negSucc 2786981020045, Int.ofNat 30727802106295, Int.negSucc 15786904210256, Int.negSucc 5147278004756, Int.ofNat 4892620165299, Int.ofNat 7303544996518, Int.negSucc 9495818800648, Int.negSucc 1636719920202,
    Int.ofNat 12435438496941, Int.negSucc 11631676164065, Int.ofNat 858523699833, Int.ofNat 8250622539570, Int.negSucc 8530940579231, Int.ofNat 3367362415055, Int.ofNat 2155302135095, Int.negSucc 4401227899392,
    Int.ofNat 3139138943720, Int.negSucc 1570612830067, Int.ofNat 34738859772, Int.ofNat 2218512485970, Int.negSucc 3429572165615, Int.ofNat 2044469051424, Int.ofNat 967851842040, Int.negSucc 3343187051218,
    Int.ofNat 3430563038396, Int.negSucc 358052363063, Int.negSucc 3753488289187, Int.ofNat 3975767656244, Int.ofNat 191493031394, Int.negSucc 3644496248441, Int.ofNat 2967946389439, Int.ofNat 339221230461,
    Int.negSucc 2653694208089, Int.ofNat 2013700490174, Int.ofNat 215058883226, Int.negSucc 1602702486182, Int.ofNat 1435832215538, Int.negSucc 595208476865, Int.negSucc 234054613950, Int.ofNat 637149713669,
    Int.negSucc 575114540460, Int.ofNat 421006504895, Int.negSucc 226371895756, Int.ofNat 109097617315, Int.negSucc 44912521165, Int.ofNat 15739757047, Int.negSucc 5367692603, Int.ofNat 1406040525
],
  [
    Int.ofNat 1595687737073130622, Int.negSucc 3304085193019514477, Int.ofNat 3535007571902982176, Int.negSucc 3624359360498895333, Int.ofNat 3310319994775873942, Int.negSucc 2483772334524830766, Int.ofNat 1262085032945131767, Int.ofNat 55842974588383129,
    Int.negSucc 1124711610341401014, Int.ofNat 1703099529629477413, Int.negSucc 1742337516959591224, Int.ofNat 1377701187883465699, Int.negSucc 840685802437792830, Int.ofNat 348121079420597384, Int.negSucc 24931466903858463, Int.negSucc 112021854971770129,
    Int.ofNat 118925326714132485, Int.negSucc 71531784379889509, Int.ofNat 24924862876841750, Int.negSucc 584581741062841, Int.negSucc 4565274671693123, Int.ofNat 1830193336916586, Int.ofNat 688370171028343, Int.negSucc 904369481014223,
    Int.ofNat 99875684356119, Int.ofNat 339980228990672, Int.negSucc 195047610035379, Int.negSucc 70521495064970, Int.ofNat 122883688857516, Int.negSucc 12721365934630, Int.negSucc 68991203348560, Int.ofNat 48545051046661,
    Int.ofNat 10019367727553, Int.negSucc 31337354901994, Int.ofNat 12579624795544, Int.ofNat 6759095220560, Int.negSucc 3968819759523, Int.negSucc 8483977604103, Int.ofNat 8887314158298, Int.ofNat 2997160133185,
    Int.negSucc 13030594120019, Int.ofNat 10952835983074, Int.ofNat 325727303826, Int.negSucc 8636377633039, Int.ofNat 8326087689026, Int.negSucc 2847960984996, Int.negSucc 2502050840487, Int.ofNat 4440487067941,
    Int.negSucc 3224725730572, Int.ofNat 1414728834246, Int.ofNat 224443159092, Int.negSucc 2542981776195, Int.ofNat 3517936377295, Int.negSucc 1570497437662, Int.negSucc 1293033677863, Int.ofNat 3356818038189,
    Int.negSucc 3207067580600, Int.negSucc 58829563037, Int.ofNat 3730198867316, Int.negSucc 3753547999588, Int.negSucc 263321008853, Int.ofNat 3872381657665, Int.negSucc 2960235111476, Int.negSucc 758121639985,
    Int.ofNat 2750337121712, Int.negSucc 1758321652401, Int.negSucc 318626342086, Int.ofNat 1583369771213, Int.negSucc 1478668117349, Int.ofNat 498270364289, Int.ofNat 308022423017, Int.negSucc 603093638721,
    Int.ofNat 603444156487, Int.negSucc 388252032074, Int.ofNat 221719896573, Int.negSucc 101630120066, Int.ofNat 40901164311, Int.negSucc 15078947586, Int.ofNat 4488973577, Int.negSucc 1405316396
],
  [
    Int.negSucc 1648983270757004753, Int.ofNat 3258533288451071189, Int.negSucc 3093817928685365545, Int.ofNat 2700322335127569793, Int.negSucc 2002015314461601461, Int.ofNat 1029776472679983732, Int.ofNat 55842974588383129, Int.negSucc 1016049221565615794,
    Int.ofNat 1632671686425968372, Int.negSucc 1800496285066542033, Int.ofNat 1564619873622546137, Int.negSucc 1087388085774610125, Int.ofNat 568413468631930440, Int.negSucc 162687565047296135, Int.negSucc 64348729238122316, Int.ofNat 132173005469222302,
    Int.negSucc 106216390582335660, Int.ofNat 53104027758251916, Int.negSucc 13108583530445459, Int.negSucc 3530784767355436, Int.ofNat 4533211619472362, Int.negSucc 957433407785483, Int.negSucc 1036041108477457, Int.ofNat 785194031546411,
    Int.ofNat 66701707918202, Int.negSucc 365864758870390, Int.ofNat 139297220019516, Int.ofNat 105967445544267, Int.negSucc 112988620226424, Int.negSucc 8964797662227, Int.ofNat 74502051183381, Int.negSucc 39660020705951,
    Int.negSucc 17764932135418, Int.ofNat 31193303391385, Int.negSucc 9064001247452, Int.negSucc 7984154214196, Int.ofNat 2352108027855, Int.ofNat 9388323469678, Int.negSucc 7683007578971, Int.negSucc 5008705809174,
    Int.ofNat 13628789874424, Int.negSucc 9677092541063, Int.negSucc 1939935388183, Int.ofNat 9366951895644, Int.negSucc 7741611036316, Int.ofNat 1923610611120, Int.ofNat 3105969272435, Int.negSucc 4493484268339,
    Int.ofNat 2760919164508, Int.negSucc 1148265619088, Int.negSucc 440186413480, Int.ofNat 2605982276347, Int.negSucc 3317362434246, Int.ofNat 1499830931972, Int.ofNat 1515331339357, Int.negSucc 3551990749699,
    Int.ofNat 3064600795408, Int.ofNat 372186210401, Int.negSucc 4135700541244, Int.ofNat 3569646990871, Int.ofNat 954085997120, Int.negSucc 3909766488044, Int.ofNat 2519833167086, Int.ofNat 883085252670,
    Int.negSucc 2747462959253, Int.ofNat 1730411555054, Int.ofNat 518849012646, Int.negSucc 1706586824265, Int.ofNat 1340088150222, Int.negSucc 439844082051, Int.negSucc 328457242779, Int.ofNat 662114930582,
    Int.negSucc 557211073239, Int.ofNat 389631908190, Int.negSucc 203132281268, Int.ofNat 94632118734, Int.negSucc 38079533864, Int.ofNat 12902443483, Int.negSucc 4315874819, Int.ofNat 1088900029
]
]

private def bx_HH_4_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 984877060135708769, Int.negSucc 1875044903219006749, Int.ofNat 1581269235270727293, Int.negSucc 1076819927310112470, Int.ofNat 386864735492598335, Int.ofNat 397229270145147659, Int.negSucc 1124711610341401014, Int.ofNat 1632671686425968372,
    Int.negSucc 1811102790904711473, Int.ofNat 1650170341893482341, Int.negSucc 1243161777455238889, Int.ofNat 743751657434892074, Int.negSucc 301277165346859669, Int.ofNat 7402972875184361, Int.ofNat 122498818354400755, Int.negSucc 131560096932403022,
    Int.ofNat 84332648965582941, Int.negSucc 33193275593817073, Int.ofNat 2900213561327779, Int.ofNat 5915026998380566, Int.negSucc 3664601695843639, Int.negSucc 26224239066686, Int.ofNat 1242842538088491, Int.negSucc 568752102111196,
    Int.negSucc 235849796182114, Int.ofNat 360306972379040, Int.negSucc 68015862692971, Int.negSucc 135928935128732, Int.ofNat 94150628055893, Int.ofNat 32535003026357, Int.negSucc 76153422058762, Int.ofNat 27710570942416,
    Int.ofNat 25518532373845, Int.negSucc 29491702895456, Int.ofNat 4513677641454, Int.ofNat 9042317075622, Int.negSucc 590837987659, Int.negSucc 10382512989179, Int.ofNat 6235229817457, Int.ofNat 6822354547897,
    Int.negSucc 13847561798100, Int.ofNat 8294760938239, Int.ofNat 3499734709944, Int.negSucc 9580836459479, Int.ofNat 7141919757397, Int.negSucc 1160559603635, Int.negSucc 3478565278666, Int.ofNat 4389096626335,
    Int.negSucc 2736881344223, Int.ofNat 957428037390, Int.ofNat 750037864453, Int.negSucc 2937888288849, Int.ofNat 3369031388629, Int.negSucc 932217127941, Int.negSucc 1947899451413, Int.ofNat 3553997787141,
    Int.negSucc 2716545460587, Int.negSucc 943077095608, Int.ofNat 4116099306338, Int.negSucc 3149675020460, Int.negSucc 1135919248060, Int.ofNat 4052057562415, Int.negSucc 2419106689137, Int.negSucc 1343376765133,
    Int.ofNat 2843013436036, Int.negSucc 1406564978504, Int.negSucc 683156473226, Int.ofNat 1669170875139, Int.negSucc 1348268129180, Int.ofNat 328997643259, Int.ofNat 418218324280, Int.negSucc 625646833274,
    Int.ofNat 576952751533, Int.negSucc 354299271200, Int.ofNat 193814511084, Int.negSucc 86225196975, Int.ofNat 33373431064, Int.negSucc 12009524036, Int.ofNat 3428783780, Int.negSucc 1050837233
],
  [
    Int.negSucc 118174326234365855, Int.ofNat 150654208445549227, Int.ofNat 99081974950211571, Int.negSucc 484756330947440760, Int.ofNat 946083080448918799, Int.negSucc 1388745680654415226, Int.ofNat 1703099529629477413, Int.negSucc 1800496285066542033,
    Int.ofNat 1650170341893482341, Int.negSucc 1295659828667010847, Int.ofNat 839484926055673923, Int.negSucc 402381095150334329, Int.ofNat 77514345592125298, Int.ofNat 98097655691941049, Int.negSucc 143756197699600822, Int.ofNat 111817715128519468,
    Int.negSucc 57032979913042685, Int.ofNat 14782881685661252, Int.ofNat 4272884288309047, Int.negSucc 6294917507217086, Int.ofNat 2156711124493461, Int.ofNat 912069157521994, Int.negSucc 1233323967766370, Int.ofNat 270866263104461,
    Int.ofNat 376388066081615, Int.negSucc 312157900153864, Int.negSucc 13390751521336, Int.ofNat 154016776136524, Int.negSucc 64856066467826, Int.negSucc 55945225280063, Int.ofNat 73215535960997, Int.negSucc 13422096981407,
    Int.negSucc 32065500594886, Int.ofNat 26101217395653, Int.ofNat 2826981036, Int.negSucc 9150900643708, Int.negSucc 1964520875433, Int.ofNat 10864230022136, Int.negSucc 4060930202744, Int.negSucc 9128252807237,
    Int.ofNat 13923271152493, Int.negSucc 6292254198030, Int.negSucc 5344811082986, Int.ofNat 10044567718426, Int.negSucc 6210651607981, Int.ofNat 35524382486, Int.ofNat 4071126877647, Int.negSucc 4367240194392,
    Int.ofNat 2188974399684, Int.negSucc 578972687059, Int.negSucc 1063437025678, Int.ofNat 3016804789943, Int.negSucc 3008797640260, Int.ofNat 697275333475, Int.ofNat 2179955771221, Int.negSucc 3663793805578,
    Int.ofNat 2422161526444, Int.ofNat 1331153896987, Int.negSucc 4440058875706, Int.ofNat 2857508881800, Int.ofNat 1914317008170, Int.negSucc 4078053365562, Int.ofNat 1823648092564, Int.ofNat 1551290982851,
    Int.negSucc 2755361485924, Int.ofNat 1296421412376, Int.ofNat 891665479754, Int.negSucc 1786003141394, Int.ofNat 1182420711177, Int.negSucc 235034058461, Int.negSucc 437559468669, Int.ofNat 680000499849,
    Int.negSucc 527061344120, Int.ofNat 347644155812, Int.negSucc 174151300271, Int.ofNat 77518403532, Int.negSucc 30267357765, Int.ofNat 9791311297, Int.negSucc 3191906942, Int.ofNat 764284418
],
  [
    Int.negSucc 547677987430881648, Int.ofNat 1143830743551482799, Int.negSucc 1278078191997727655, Int.ofNat 1464183389186009210, Int.negSucc 1647111301348094212, Int.ofNat 1759858878670153165, Int.negSucc 1742337516959591224, Int.ofNat 1564619873622546137,
    Int.negSucc 1243161777455238889, Int.ofNat 839484926055673923, Int.negSucc 439210917290230023, Int.ofNat 120321182510170471, Int.ofNat 74081897784846864, Int.negSucc 145784326326779875, Int.ofNat 131318856563629739, Int.negSucc 79526166260468141,
    Int.ofNat 29750555153975195, Int.negSucc 737229840160273, Int.negSucc 7638686035111389, Int.ofNat 4912629183941604, Int.negSucc 421457696711053, Int.negSucc 1479096421463757, Int.ofNat 980532263099500, Int.ofNat 61135215481493,
    Int.negSucc 454483857403986, Int.ofNat 219986598041977, Int.ofNat 93352294484470, Int.negSucc 153084040110896, Int.ofNat 26662841886275, Int.ofNat 75384810676681, Int.negSucc 63396483569166, Int.negSucc 2854891283485,
    Int.ofNat 36634464542393, Int.negSucc 20745795374750, Int.negSucc 4817765368964, Int.ofNat 8536427626815, Int.ofNat 4412944678801, Int.negSucc 10892450393119, Int.ofNat 1500168094710, Int.ofNat 10972554860644,
    Int.negSucc 13209462111028, Int.ofNat 4065181910938, Int.ofNat 7000482263470, Int.negSucc 9762058894943, Int.ofNat 5094615438682, Int.ofNat 895796093490, Int.negSucc 4339975739359, Int.ofNat 4028684449704,
    Int.negSucc 2026581186598, Int.ofNat 360046347018, Int.ofNat 1397277810314, Int.negSucc 3281187220834, Int.ofNat 2967574367317, Int.negSucc 51108058067, Int.negSucc 2674744307922, Int.ofNat 3593631456178,
    Int.negSucc 1913786008389, Int.negSucc 2026585580158, Int.ofNat 4352947493636, Int.negSucc 2180363444953, Int.negSucc 2176253585165, Int.ofNat 4038680181424, Int.negSucc 1601943799851, Int.negSucc 1997520990632,
    Int.ofNat 2807172402688, Int.negSucc 901592014025, Int.negSucc 1103487094194, Int.ofNat 1708227548016, Int.negSucc 1142992809380, Int.ofNat 117695880671, Int.ofNat 535865624634, Int.negSucc 636992141429,
    Int.ofNat 535408208528, Int.negSucc 310789813739, Int.ofNat 160961379050, Int.negSucc 68959123874, Int.ofNat 25353117510, Int.negSucc 8844860953, Int.ofNat 2387203755, Int.negSucc 711839072
],
  [
    Int.ofNat 832835436104302784, Int.negSucc 1676567962914094353, Int.ofNat 1700845203122843630, Int.negSucc 1714866695448662616, Int.ofNat 1685271804159278684, Int.negSucc 1579198111877409249, Int.ofNat 1377701187883465699, Int.negSucc 1087388085774610125,
    Int.ofNat 743751657434892074, Int.negSucc 402381095150334329, Int.ofNat 120321182510170471, Int.ofNat 64248736736099205, Int.negSucc 144240245105333324, Int.ofNat 142126085521774029, Int.negSucc 96428940509378154, Int.ofNat 44105514188749772,
    Int.negSucc 7789894650350268, Int.negSucc 7210789602036739, Int.ofNat 7411694857254534, Int.negSucc 2496376276480067, Int.negSucc 1039151678209219, Int.ofNat 1579683424098449, Int.negSucc 533218678245801, Int.negSucc 353053789288358,
    Int.ofNat 442576142148483, Int.negSucc 93023439398481, Int.negSucc 156879458503211, Int.ofNat 129316978877933, Int.ofNat 16739951670593, Int.negSucc 87000165092284, Int.ofNat 47135635307608, Int.ofNat 18845950796515,
    Int.negSucc 37656408123406, Int.ofNat 13539935604333, Int.ofNat 8615245510908, Int.negSucc 6513554915774, Int.negSucc 7361431436526, Int.ofNat 10076993107517, Int.ofNat 1693018548245, Int.negSucc 12899952859991,
    Int.ofNat 12196427915066, Int.negSucc 1362999472542, Int.negSucc 8637011274863, Int.ofNat 9601342875452, Int.negSucc 3788411837882, Int.negSucc 2061051434855, Int.ofNat 4752189563781, Int.negSucc 3875028587421,
    Int.ofNat 1424674794958, Int.ofNat 119774047003, Int.negSucc 1791683739249, Int.ofNat 3324706075630, Int.negSucc 2387628570497, Int.negSucc 367313095814, Int.ofNat 2854907533119, Int.negSucc 3525437751118,
    Int.ofNat 1418551341383, Int.ofNat 2430580827167, Int.negSucc 4466572300671, Int.ofNat 1750864631156, Int.ofNat 2950824279233, Int.negSucc 3983904220429, Int.ofNat 850067258361, Int.ofNat 2251150697540,
    Int.negSucc 2584122583329, Int.ofNat 694781489778, Int.ofNat 1287092686124, Int.negSucc 1791899516795, Int.ofNat 948518995391, Int.ofNat 8278758062, Int.negSucc 545372043255, Int.ofNat 679936075046,
    Int.negSucc 481755465274, Int.ofNat 296350069582, Int.negSucc 141471477316, Int.ofNat 59437301994, Int.negSucc 22357586328, Int.ofNat 6808725096, Int.negSucc 2149211829, Int.ofNat 480021184
],
  [
    Int.negSucc 771716690896458666, Int.ofNat 1530748383608101466, Int.negSucc 1488721220937853101, Int.ofNat 1407080926319604411, Int.negSucc 1274022696527147454, Int.ofNat 1083203522863364598, Int.negSucc 840685802437792830, Int.ofNat 568413468631930440,
    Int.negSucc 301277165346859669, Int.ofNat 77514345592125298, Int.ofNat 74081897784846864, Int.negSucc 144240245105333324, Int.ofNat 145469467505048787, Int.negSucc 105328607053279346, Int.ofNat 54302693373396394, Int.negSucc 14524199297181024,
    Int.negSucc 5529403702190531, Int.ofNat 9099092782407540, Int.negSucc 4757655669493423, Int.ofNat 20033821304694, Int.ofNat 1820375138607130, Int.negSucc 1214083897673395, Int.ofNat 14163656406096, Int.ofNat 527819694800499,
    Int.negSucc 335303280371126, Int.negSucc 43773866244768, Int.ofNat 187419394524492, Int.negSucc 82350206336383, Int.negSucc 58318893244881, Int.ofNat 86914207918307, Int.negSucc 24586241076606, Int.negSucc 32942390565458,
    Int.ofNat 34810521820081, Int.negSucc 5321910829978, Int.negSucc 11305659360764, Int.ofNat 3515186300478, Int.ofNat 9482278797030, Int.negSucc 8200586884132, Int.negSucc 5151053106409, Int.ofNat 13935054938465,
    Int.negSucc 10036799929480, Int.negSucc 1524277383920, Int.ofNat 9872095735564, Int.negSucc 8521719504088, Int.ofNat 2179016861105, Int.ofNat 2983498658341, Int.negSucc 4773752884538, Int.ofNat 3249904397426,
    Int.negSucc 1111105582875, Int.negSucc 361993323926, Int.ofNat 2102362856611, Int.negSucc 3409724341299, Int.ofNat 2186570311819, Int.ofNat 1036965472872, Int.negSucc 3318065996965, Int.ofNat 3306360217831,
    Int.negSucc 743853787654, Int.negSucc 3162311195292, Int.ofNat 4224035801289, Int.negSucc 797458997852, Int.negSucc 3227627874622, Int.ofNat 3659855144873, Int.negSucc 495724378921, Int.negSucc 2597141439181,
    Int.ofNat 2539671445104, Int.negSucc 246463276118, Int.negSucc 1517933928624, Int.ofNat 1652640822672, Int.negSucc 851787500212, Int.negSucc 120460661721, Int.ofNat 641411774446, Int.negSucc 627136051883,
    Int.ofNat 476804791027, Int.negSucc 259514144321, Int.ofNat 125744616300, Int.negSucc 51489086529, Int.ofNat 17735823485, Int.negSucc 5957950310, Int.ofNat 1494694229, Int.negSucc 430951271
],
  [
    Int.ofNat 520118319241750542, Int.negSucc 1020022032653323576, Int.ofNat 958840459391861297, Int.negSucc 856072597805840030, Int.ofNat 713639593790559245, Int.negSucc 539189566062958150, Int.ofNat 348121079420597384, Int.negSucc 162687565047296135,
    Int.ofNat 7402972875184361, Int.ofNat 98097655691941049, Int.negSucc 145784326326779875, Int.ofNat 142126085521774029, Int.negSucc 105328607053279346, Int.ofNat 57972140169479512, Int.negSucc 18596591004151021, Int.negSucc 3760163471719768,
    Int.ofNat 9927574409341155, Int.negSucc 6666026284838780, Int.ofNat 1358988883185970, Int.ofNat 1658169497057125, Int.negSucc 1779622309596073, Int.ofNat 547562577126429, Int.ofNat 416910554012686, Int.negSucc 535384364998214,
    Int.ofNat 156779361625850, Int.ofNat 157883444551415, Int.negSucc 174683923160879, Int.ofNat 20099962091545, Int.ofNat 89281843494032, Int.negSucc 73041826264032, Int.negSucc 807004085898, Int.ofNat 41838246111361,
    Int.negSucc 27298728222601, Int.negSucc 3229584825065, Int.ofNat 11734220968717, Int.ofNat 613738166897, Int.negSucc 11266689164730, Int.ofNat 5331047625320, Int.ofNat 8683221229066, Int.negSucc 14403259574782,
    Int.ofNat 7558628218350, Int.ofNat 4463994380641, Int.negSucc 10636280452054, Int.ofNat 7454437143045, Int.negSucc 650625066311, Int.negSucc 3915123367027, Int.ofNat 4821686713107, Int.negSucc 2939884595507,
    Int.ofNat 521700364619, Int.ofNat 906745909735, Int.negSucc 2523139183418, Int.ofNat 3344519594503, Int.negSucc 1361469382611, Int.negSucc 1613645844973, Int.ofNat 3359217476443, Int.negSucc 2963791450905,
    Int.ofNat 32407467143, Int.ofNat 3476452319577, Int.negSucc 3977292535684, Int.ofNat 235272019106, Int.ofNat 3842287107778, Int.negSucc 3446480581930, Int.negSucc 360964338552, Int.ofNat 2829321330687,
    Int.negSucc 2143370427755, Int.negSucc 54314886909, Int.ofNat 1632384340450, Int.negSucc 1672589708721, Int.ofNat 635618733439, Int.ofNat 267965588438, Int.negSucc 632230681568, Int.ofNat 652115176440,
    Int.negSucc 420485147347, Int.ofNat 238641547710, Int.negSucc 107737684161, Int.ofNat 42155895143, Int.negSucc 15168459557, Int.ofNat 4277640017, Int.negSucc 1298904285, Int.ofNat 264898171
],
  [
    Int.negSucc 244743229784739518, Int.ofNat 472598055416784218, Int.negSucc 423049894429210052, Int.ofNat 344543842047295519, Int.negSucc 244152843362781346, Int.ofNat 132855385501463760, Int.negSucc 24931466903858463, Int.negSucc 64348729238122316,
    Int.ofNat 122498818354400755, Int.negSucc 143756197699600822, Int.ofNat 131318856563629739, Int.negSucc 96428940509378154, Int.ofNat 54302693373396394, Int.negSucc 18596591004151021, Int.negSucc 3020160007717223, Int.ofNat 10196744061178861,
    Int.negSucc 7890417237849728, Int.ofNat 2546645027112399, Int.ofNat 1254263506320286, Int.negSucc 2127436994809335, Int.ofNat 1098480640652178, Int.ofNat 145674541703455, Int.negSucc 625759536667556, Int.ofNat 380789020842722,
    Int.ofNat 40216783134923, Int.negSucc 216134774333867, Int.ofNat 118527653294557, Int.ofNat 44744422053019, Int.negSucc 101563294981399, Int.ofNat 46529552106614, Int.ofNat 25195123619398, Int.negSucc 44051823267946,
    Int.ofNat 16501715502157, Int.ofNat 10054705518117, Int.negSucc 9836153510896, Int.negSucc 5028008891945, Int.ofNat 11185751657016, Int.negSucc 1191158907933, Int.negSucc 11902263464339, Int.ofNat 13560190601560,
    Int.negSucc 3904942393967, Int.negSucc 7293394767219, Int.ofNat 10797708971547, Int.negSucc 5502800433979, Int.negSucc 1180171471416, Int.ofNat 4564388727951, Int.negSucc 4498141927369, Int.ofNat 2060546471249,
    Int.negSucc 69309821039, Int.negSucc 1169807897895, Int.ofNat 2736184014651, Int.negSucc 3113612431289, Int.ofNat 947028951950, Int.ofNat 2194869796791, Int.negSucc 3643101050245, Int.ofNat 2520023306541,
    Int.ofNat 751202801921, Int.negSucc 4076804178393, Int.ofNat 3497564354632, Int.ofNat 925499228672, Int.negSucc 4025340938180, Int.ofNat 2764080246475, Int.ofNat 820169570498, Int.negSucc 2964939521080,
    Int.ofNat 1953932838404, Int.ofNat 508687677522, Int.negSucc 1836685029890, Int.ofNat 1459238540715, Int.negSucc 480798987520, Int.negSucc 359330841360, Int.ofNat 712753840789, Int.negSucc 588365742800,
    Int.ofNat 402149830284, Int.negSucc 203819390603, Int.ofNat 91226866525, Int.negSucc 35443754264, Int.ofNat 11256648266, Int.negSucc 3616337082, Int.ofNat 825903922, Int.negSucc 228773250
],
  [
    Int.ofNat 49756478234627586, Int.negSucc 89910120689557801, Int.ofNat 62460965805440404, Int.negSucc 21219692829172734, Int.negSucc 27270004119851911, Int.ofNat 74630288022025922, Int.negSucc 112021854971770129, Int.ofNat 132173005469222302,
    Int.negSucc 131560096932403022, Int.ofNat 111817715128519468, Int.negSucc 79526166260468141, Int.ofNat 44105514188749772, Int.negSucc 14524199297181024, Int.negSucc 3760163471719768, Int.ofNat 10196744061178861, Int.negSucc 8305736886510106,
    Int.ofNat 3233737754533000, Int.ofNat 864887269183584, Int.negSucc 2276408244975379, Int.ofNat 1543382122354309, Int.negSucc 188444234037119, Int.negSucc 601930874420060, Int.ofNat 566528858919492, Int.negSucc 130007474683661,
    Int.negSucc 191426185560494, Int.ofNat 201737531840810, Int.negSucc 34210509721786, Int.negSucc 94021270347840, Int.ofNat 90174408520830, Int.negSucc 11848106939509, Int.negSucc 43078312594027, Int.ofNat 37912190832608,
    Int.negSucc 3627121878698, Int.negSucc 14403226224542, Int.ofNat 5523691505750, Int.ofNat 9022500234062, Int.negSucc 9774580837615, Int.negSucc 3404958096273, Int.ofNat 14117928943090, Int.negSucc 11532426370033,
    Int.ofNat 259873339277, Int.ofNat 9484411920085, Int.negSucc 10039415674307, Int.ofNat 3554662115103, Int.ofNat 2552571485212, Int.negSucc 4947380842212, Int.ofNat 4059647765415, Int.negSucc 1620658010643,
    Int.negSucc 420486326380, Int.ofNat 1708315577075, Int.negSucc 3067404452769, Int.ofNat 2853378989055, Int.ofNat 67737371102, Int.negSucc 2826133015365, Int.ofNat 3443516534526, Int.negSucc 1845241379444,
    Int.negSucc 1616799404090, Int.ofNat 4150997262348, Int.negSucc 2769839989150, Int.negSucc 1549824152069, Int.ofNat 4271289345265, Int.negSucc 2334396202889, Int.negSucc 1654613963484, Int.ofNat 3081268723556,
    Int.negSucc 1383514478061, Int.negSucc 870755658542, Int.ofNat 1834016341733, Int.negSucc 1389270237181, Int.ofNat 261207390070, Int.ofNat 510135727515, Int.negSucc 678037661856, Int.ofNat 590869315213,
    Int.negSucc 345712245531, Int.ofNat 179012486167, Int.negSucc 75882834043, Int.ofNat 27228121068, Int.negSucc 9305514287, Int.ofNat 2381141045, Int.negSucc 690880007, Int.ofNat 125106100
]
]

private def bx_HH_4_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 39946046240960885, Int.negSucc 83181804540437315, Int.ofNat 92128314523677945, Int.negSucc 104111007579166061, Int.ofNat 115284584829213619, Int.negSucc 121400167054290893, Int.ofNat 118925326714132485, Int.negSucc 106216390582335660,
    Int.ofNat 84332648965582941, Int.negSucc 57032979913042685, Int.ofNat 29750555153975195, Int.negSucc 7789894650350268, Int.negSucc 5529403702190531, Int.ofNat 9927574409341155, Int.negSucc 7890417237849728, Int.ofNat 3233737754533000,
    Int.ofNat 707042908113106, Int.negSucc 2315248501865583, Int.ofNat 1819675883962556, Int.negSucc 479044354594920, Int.negSucc 510504106928598, Int.ofNat 684941036672463, Int.negSucc 303993582301830, Int.negSucc 113529486426834,
    Int.ofNat 247557412212718, Int.negSucc 121805368830643, Int.negSucc 52102424891202, Int.ofNat 113847154410029, Int.negSucc 57541957441222, Int.negSucc 22394269159691, Int.ofNat 50075272505457, Int.negSucc 24962537437949,
    Int.negSucc 8021136243381, Int.ofNat 14214166147412, Int.ofNat 498725809076, Int.negSucc 11584411324816, Int.ofNat 6007644019375, Int.ofNat 8494993705865, Int.negSucc 15110474625034, Int.ofNat 8230169215478,
    Int.ofNat 3976371964826, Int.negSucc 11061427333165, Int.ofNat 8679941184053, Int.negSucc 1110246773682, Int.negSucc 4078595206865, Int.ofNat 5066747488019, Int.negSucc 3413341004031, Int.ofNat 630716441952,
    Int.ofNat 970994425123, Int.negSucc 1980088956994, Int.ofNat 3079703038245, Int.negSucc 2191511894857, Int.negSucc 691291818555, Int.ofNat 3150278993986, Int.negSucc 3370631151378, Int.ofNat 1139937141464,
    Int.ofNat 2357338152401, Int.negSucc 4380235911303, Int.ofNat 2023213988834, Int.ofNat 2715616856066, Int.negSucc 4221483950885, Int.ofNat 1306890908258, Int.ofNat 2130411084960, Int.negSucc 2900392024551,
    Int.ofNat 1027677123850, Int.ofNat 1251194789783, Int.negSucc 1954529252308, Int.ofNat 1107117133626, Int.negSucc 61812377660, Int.negSucc 563514548301, Int.ofNat 730053895296, Int.negSucc 518156147802,
    Int.ofNat 316346324232, Int.negSucc 148374990982, Int.ofNat 60459765492, Int.negSucc 22128290313, Int.ofNat 6352639051, Int.negSucc 1938161573, Int.ofNat 392051048, Int.negSucc 103639568
],
  [
    Int.negSucc 53018096083798027, Int.ofNat 105869431978540991, Int.negSucc 104972658504389565, Int.ofNat 102280415467017522, Int.negSucc 96426642020351238, Int.ofNat 86280662053766293, Int.negSucc 71531784379889509, Int.ofNat 53104027758251916,
    Int.negSucc 33193275593817073, Int.ofNat 14782881685661252, Int.negSucc 737229840160273, Int.negSucc 7210789602036739, Int.ofNat 9099092782407540, Int.negSucc 6666026284838780, Int.ofNat 2546645027112399, Int.ofNat 864887269183584,
    Int.negSucc 2315248501865583, Int.ofNat 1912071246453655, Int.negSucc 644226780734789, Int.negSucc 418874712080347, Int.ofNat 742744078976788, Int.negSucc 444589522323475, Int.negSucc 14176976061815, Int.ofNat 253680173674284,
    Int.negSucc 196943440496366, Int.ofNat 9955236094301, Int.ofNat 110806427657088, Int.negSucc 97244697044148, Int.ofNat 12322166480990, Int.ofNat 47526916479348, Int.negSucc 44448055675764, Int.ofNat 7926947607400,
    Int.ofNat 15961229913981, Int.negSucc 10272384017290, Int.negSucc 6616815540004, Int.ofNat 11540862844485, Int.negSucc 850400823978, Int.negSucc 12537117510072, Int.ofNat 14006423894506, Int.negSucc 3701925204962,
    Int.negSucc 7456765280179, Int.ofNat 11319951127588, Int.negSucc 6248489746885, Int.negSucc 1192700262912, Int.ofNat 4798751216740, Int.negSucc 4710846014538, Int.ofNat 2516680445044, Int.negSucc 128118290079,
    Int.negSucc 1290754792696, Int.ofNat 2396873491564, Int.negSucc 3135059792885, Int.ofNat 1670321779079, Int.ofNat 1711365336900, Int.negSucc 3634990172443, Int.ofNat 2847859689335, Int.negSucc 178923036526,
    Int.negSucc 3193991704881, Int.ofNat 4057208023452, Int.negSucc 812363363669, Int.negSucc 3243301559451, Int.ofNat 3895629092516, Int.negSucc 668325373815, Int.negSucc 2740364397757, Int.ofNat 2801209304861,
    Int.negSucc 345617774477, Int.negSucc 1604837228058, Int.ofNat 1799088425089, Int.negSucc 937278147713, Int.negSucc 131882417441, Int.ofNat 693756892259, Int.negSucc 667670027457, Int.ofNat 497639440044,
    Int.negSucc 263538655126, Int.ofNat 122927760964, Int.negSucc 48586250114, Int.ofNat 15685267427, Int.negSucc 5054960868, Int.ofNat 1142577304, Int.negSucc 314567801, Int.ofNat 48611957
],
  [
    Int.ofNat 33120780764539724, Int.negSucc 65101732265927011, Int.ofNat 61621674175728462, Int.negSucc 55683580836282205, Int.ofNat 47285632822895896, Int.negSucc 36757651076721015, Int.ofNat 24924862876841750, Int.negSucc 13108583530445459,
    Int.ofNat 2900213561327779, Int.ofNat 4272884288309047, Int.negSucc 7638686035111389, Int.ofNat 7411694857254534, Int.negSucc 4757655669493423, Int.ofNat 1358988883185970, Int.ofNat 1254263506320286, Int.negSucc 2276408244975379,
    Int.ofNat 1819675883962556, Int.negSucc 644226780734789, Int.negSucc 381773076875113, Int.ofNat 761929572515439, Int.negSucc 532361695635256, Int.ofNat 72195420688832, Int.ofNat 235578455514620, Int.negSucc 248617742748024,
    Int.ofNat 74918914760229, Int.ofNat 87464541513706, Int.negSucc 122194688866342, Int.ofNat 51838545521374, Int.ofNat 30355093626614, Int.negSucc 55673364906754, Int.ofNat 27635290144686, Int.ofNat 8165135304815,
    Int.negSucc 17689531168998, Int.ofNat 2583051822631, Int.ofNat 11405349239964, Int.negSucc 8783581319889, Int.negSucc 5362513370276, Int.ofNat 15321102360304, Int.negSucc 11157888593800, Int.negSucc 1125579911948,
    Int.ofNat 10360669406160, Int.negSucc 10560435038872, Int.ofNat 3615296573612, Int.ofNat 3257267095658, Int.negSucc 5437878792720, Int.ofNat 4204631863156, Int.negSucc 1719724236296, Int.negSucc 746440984464,
    Int.ofNat 1865262347788, Int.negSucc 2619949875427, Int.ofNat 2832675456000, Int.negSucc 576036851594, Int.negSucc 2425720725784, Int.ofNat 3514814918352, Int.negSucc 2282610015997, Int.negSucc 727544198566,
    Int.ofNat 3643306509895, Int.negSucc 3669925704275, Int.negSucc 116590544085, Int.ofNat 4072157055306, Int.negSucc 3491907364955, Int.negSucc 542484326736, Int.ofNat 3081735109759, Int.negSucc 2254190554777,
    Int.negSucc 142678986456, Int.ofNat 1812117949669, Int.negSucc 1782582216462, Int.ofNat 617169307909, Int.ofNat 345946382332, Int.negSucc 695520191348, Int.ofNat 682425371187, Int.negSucc 421392298089,
    Int.ofNat 227872733338, Int.negSucc 98317581596, Int.ofNat 35822976436, Int.negSucc 12261198084, Int.ofNat 3099668892, Int.negSucc 891581286, Int.ofNat 153622703, Int.negSucc 38484949
],
  [
    Int.negSucc 11783254114212434, Int.ofNat 22711459618223241, Int.negSucc 20209295637586308, Int.ofNat 16264167350022130, Int.negSucc 11259958102325881, Int.ofNat 5781890247971365, Int.negSucc 584581741062841, Int.negSucc 3530784767355436,
    Int.ofNat 5915026998380566, Int.negSucc 6294917507217086, Int.ofNat 4912629183941604, Int.negSucc 2496376276480067, Int.ofNat 20033821304694, Int.ofNat 1658169497057125, Int.negSucc 2127436994809335, Int.ofNat 1543382122354309,
    Int.negSucc 479044354594920, Int.negSucc 418874712080347, Int.ofNat 761929572515439, Int.negSucc 561537614063641, Int.ofNat 121983342332842, Int.ofNat 213644892947848, Int.negSucc 276660473419243, Int.ofNat 127946620040413,
    Int.ofNat 55118272699931, Int.negSucc 131966558516830, Int.ofNat 86142276585474, Int.ofNat 4455157951156, Int.negSucc 56792633079949, Int.ofNat 45838762594014, Int.negSucc 6144955548823, Int.negSucc 18390690574739,
    Int.ofNat 12821307955253, Int.ofNat 5597550751235, Int.negSucc 12634444850750, Int.ofNat 2917390644932, Int.ofNat 11201941016118, Int.negSucc 15356489240435, Int.ofNat 6215890186596, Int.ofNat 6229716948866,
    Int.negSucc 11702450087295, Int.ofNat 8358567932811, Int.negSucc 326617403514, Int.negSucc 4982401579052, Int.ofNat 5186309530716, Int.negSucc 3223584191969, Int.ofNat 579304113367, Int.ofNat 1244855295314,
    Int.negSucc 1993320626807, Int.ofNat 2752249735397, Int.negSucc 2399251104305, Int.negSucc 185582755668, Int.ofNat 3127429411113, Int.negSucc 3586386535157, Int.ofNat 1433739983695, Int.ofNat 1760467826493,
    Int.negSucc 4139757188859, Int.ofNat 2869872111669, Int.ofNat 1590351975511, Int.negSucc 4273059233615, Int.ofNat 2511236677903, Int.ofNat 1271437979379, Int.negSucc 3237311367189, Int.ofNat 1879948134514,
    Int.ofNat 798031492398, Int.negSucc 2058964276367, Int.ofNat 1473193340972, Int.negSucc 365434643559, Int.negSucc 479359049598, Int.ofNat 781534019786, Int.negSucc 597179997761, Int.ofNat 382400743125,
    Int.negSucc 182769976003, Int.ofNat 75573026385, Int.negSucc 27653616287, Int.ofNat 7831673617, Int.negSucc 2362156889, Int.ofNat 453891182, Int.negSucc 117699415, Int.ofNat 14584796
],
  [
    Int.ofNat 824664116960770, Int.negSucc 1314693039994376, Int.ofNat 372397627817906, Int.ofNat 995556887033834, Int.negSucc 2505183411845234, Int.ofNat 3808779096078533, Int.negSucc 4565274671693123, Int.ofNat 4533211619472362,
    Int.negSucc 3664601695843639, Int.ofNat 2156711124493461, Int.negSucc 421457696711053, Int.negSucc 1039151678209219, Int.ofNat 1820375138607130, Int.negSucc 1779622309596073, Int.ofNat 1098480640652178, Int.negSucc 188444234037119,
    Int.negSucc 510504106928598, Int.ofNat 742744078976788, Int.negSucc 532361695635256, Int.ofNat 121983342332842, Int.ofNat 204061686025658, Int.negSucc 288482317372578, Int.ofNat 161566310730927, Int.ofNat 25460351872163,
    Int.negSucc 130845684930922, Int.ofNat 111042784466718, Int.negSucc 22501896062813, Int.negSucc 48745279798738, Int.ofNat 58436825348553, Int.negSucc 22490403765671, Int.negSucc 13043363528856, Int.ofNat 19789619387958,
    Int.negSucc 3446512881701, Int.negSucc 12073290702037, Int.ofNat 9907612709971, Int.ofNat 4156171007839, Int.negSucc 15007061087554, Int.ofNat 12760697880280, Int.negSucc 364785499149, Int.negSucc 9855027737691,
    Int.ofNat 11371873623534, Int.negSucc 5288707697608, Int.negSucc 2419903919849, Int.ofNat 5693211554969, Int.negSucc 4678389466480, Int.ofNat 2259451798053, Int.ofNat 125935551929, Int.negSucc 1786438219854,
    Int.ofNat 2461939313654, Int.negSucc 2777351489150, Int.ofNat 1716299109395, Int.ofNat 1482922556110, Int.negSucc 3668322106751, Int.ofNat 2907643236825, Int.negSucc 401309407268, Int.negSucc 2652934130903,
    Int.ofNat 4019711535222, Int.negSucc 1759889316151, Int.negSucc 2456516329609, Int.ofNat 4368713145907, Int.negSucc 1736149914173, Int.negSucc 2333015685044, Int.ofNat 3268214028268, Int.negSucc 1037182390774,
    Int.negSucc 1312043608436, Int.ofNat 2009472951560, Int.negSucc 1295050958532, Int.ofNat 63460421031, Int.ofNat 666422920620, Int.negSucc 727963640843, Int.ofNat 574089196093, Int.negSucc 310493841562,
    Int.ofNat 146904308088, Int.negSucc 57944830437, Int.ofNat 18429926401, Int.negSucc 5854028370, Int.ofNat 1255223283, Int.negSucc 337754117, Int.ofNat 46612173, Int.negSucc 10982456
],
  [
    Int.ofNat 1398095427583918, Int.negSucc 2827152503849435, Int.ofNat 2893203632695806, Int.negSucc 2919706247732141, Int.ofNat 2806152942897614, Int.negSucc 2458474791420188, Int.ofNat 1830193336916586, Int.negSucc 957433407785483,
    Int.negSucc 26224239066686, Int.ofNat 912069157521994, Int.negSucc 1479096421463757, Int.ofNat 1579683424098449, Int.negSucc 1214083897673395, Int.ofNat 547562577126429, Int.ofNat 145674541703455, Int.negSucc 601930874420060,
    Int.ofNat 684941036672463, Int.negSucc 444589522323475, Int.ofNat 72195420688832, Int.ofNat 213644892947848, Int.negSucc 288482317372578, Int.ofNat 173173106952865, Int.ofNat 8741953166885, Int.negSucc 126324680535107,
    Int.ofNat 126436966528727, Int.negSucc 45291527422343, Int.negSucc 36771619003339, Int.ofNat 64409766404020, Int.negSucc 38039150199187, Int.negSucc 3457919390406, Int.ofNat 22041726553597, Int.negSucc 12199174028187,
    Int.negSucc 7093010850994, Int.ofNat 13690960200734, Int.negSucc 3087702668469, Int.negSucc 11319565810796, Int.ofNat 15982233723030, Int.negSucc 7441745679136, Int.negSucc 5687123296546, Int.ofNat 12248516498960,
    Int.negSucc 9419290067254, Int.ofNat 1630871570185, Int.ofNat 4902867954855, Int.negSucc 6032859972834, Int.ofNat 3625509641209, Int.negSucc 1088328628231, Int.negSucc 1179778503114, Int.ofNat 2238899449240,
    Int.negSucc 2406201155681, Int.ofNat 2447906794883, Int.negSucc 695141486201, Int.negSucc 2297198918863, Int.ofNat 3675398903696, Int.negSucc 2353551554220, Int.negSucc 625733115463, Int.ofNat 3368111805580,
    Int.negSucc 3820812612162, Int.ofNat 597511457341, Int.ofNat 3703663169325, Int.negSucc 4028867228382, Int.ofNat 277327067586, Int.ofNat 2912213042474, Int.negSucc 2819300627102, Int.ofNat 425898091115,
    Int.ofNat 1750111286878, Int.negSucc 2053735768704, Int.ofNat 883492574145, Int.ofNat 220079947232, Int.negSucc 712130832502, Int.ofNat 754770621372, Int.negSucc 477902912253, Int.ofNat 262066971856,
    Int.negSucc 112617472913, Int.ofNat 40374565649, Int.negSucc 13575021134, Int.ofNat 3251752785, Int.negSucc 910505770, Int.ofNat 139966218, Int.negSucc 33911810, Int.ofNat 3005561
],
  [
    Int.negSucc 381403063415988, Int.ofNat 722575288092993, Int.negSucc 599416682950506, Int.ofNat 386202058446487, Int.negSucc 83718266207478, Int.negSucc 290251249041781, Int.ofNat 688370171028343, Int.negSucc 1036041108477457,
    Int.ofNat 1242842538088491, Int.negSucc 1233323967766370, Int.ofNat 980532263099500, Int.negSucc 533218678245801, Int.ofNat 14163656406096, Int.ofNat 416910554012686, Int.negSucc 625759536667556, Int.ofNat 566528858919492,
    Int.negSucc 303993582301830, Int.negSucc 14176976061815, Int.ofNat 235578455514620, Int.negSucc 276660473419243, Int.ofNat 161566310730927, Int.ofNat 8741953166885, Int.negSucc 124317940962138, Int.ofNat 132921016246019,
    Int.negSucc 59941675957253, Int.negSucc 26052427380217, Int.ofNat 66102995104634, Int.negSucc 49731137395509, Int.ofNat 7536061002732, Int.ofNat 21016438020827, Int.negSucc 19162241775303, Int.ofNat 53184371945,
    Int.ofNat 13543887706028, Int.negSucc 9524458222249, Int.negSucc 5540065120679, Int.ofNat 15598132842739, Int.negSucc 12744999344085, Int.ofNat 461873625926, Int.ofNat 10516675178219, Int.negSucc 11864655998841,
    Int.ofNat 5797610035927, Int.ofNat 2047031777130, Int.negSucc 6251769691359, Int.ofNat 5069385401793, Int.negSucc 2318499506556, Int.ofNat 16983997368, Int.ofNat 1644887500340, Int.negSucc 2334414298660,
    Int.ofNat 2553380027373, Int.negSucc 2044040202230, Int.negSucc 276645290378, Int.ofNat 3282556834303, Int.negSucc 3691079901799, Int.ofNat 1203421116026, Int.ofNat 1823781899321, Int.negSucc 3872873575097,
    Int.ofNat 2980736404633, Int.ofNat 1012285971764, Int.negSucc 4131584474440, Int.ofNat 3149169787661, Int.ofNat 693228180626, Int.negSucc 3399067842232, Int.ofNat 2426075093130, Int.ofNat 485954913885,
    Int.negSucc 2125673468690, Int.ofNat 1729488444370, Int.negSucc 571564139825, Int.negSucc 436660348216, Int.ofNat 831547981752, Int.negSucc 656676882506, Int.ofNat 426278101238, Int.negSucc 202451669363,
    Int.ofNat 82244022944, Int.negSucc 29453166226, Int.ofNat 7895074102, Int.negSucc 2307964068, Int.ofNat 395387521, Int.negSucc 98683037, Int.ofNat 9738150, Int.negSucc 2140052
],
  [
    Int.negSucc 376482031952070, Int.ofNat 767415261542924, Int.negSucc 806901893415755, Int.ofNat 862082141716733, Int.negSucc 914340248287867, Int.ofNat 938714332417426, Int.negSucc 904369481014223, Int.ofNat 785194031546411,
    Int.negSucc 568752102111196, Int.ofNat 270866263104461, Int.ofNat 61135215481493, Int.negSucc 353053789288358, Int.ofNat 527819694800499, Int.negSucc 535384364998214, Int.ofNat 380789020842722, Int.negSucc 130007474683661,
    Int.negSucc 113529486426834, Int.ofNat 253680173674284, Int.negSucc 248617742748024, Int.ofNat 127946620040413, Int.ofNat 25460351872163, Int.negSucc 126324680535107, Int.ofNat 132921016246019, Int.negSucc 64747383573913,
    Int.negSucc 19288690128655, Int.ofNat 65627783112118, Int.negSucc 56807450554740, Int.ofNat 16688560839507, Int.ofNat 17548230485077, Int.negSucc 23711804256503, Int.ofNat 6668673877749, Int.ofNat 11011627539209,
    Int.negSucc 13677640134503, Int.ofNat 968324982928, Int.ofNat 13168091550052, Int.negSucc 15848381608366, Int.ofNat 6732297534977, Int.ofNat 6389520253045, Int.negSucc 12823535184569, Int.ofNat 9586479752026,
    Int.negSucc 1767861790469, Int.negSucc 4834649259090, Int.ofNat 6486005567774, Int.negSucc 4020489180609, Int.ofNat 1099308938996, Int.ofNat 849327241806, Int.negSucc 2304360296867, Int.ofNat 2664151270405,
    Int.negSucc 2273113028150, Int.ofNat 1177283182831, Int.ofNat 1648561209873, Int.negSucc 3770092280652, Int.ofNat 2795764561348, Int.negSucc 64363636774, Int.negSucc 2693853174810, Int.ofNat 3830893607705,
    Int.negSucc 1901642790181, Int.negSucc 2147594846862, Int.ofNat 4514205306389, Int.negSucc 2229784543442, Int.negSucc 2123693396707, Int.ofNat 3537174224033, Int.negSucc 1440744165254, Int.negSucc 1163601406662,
    Int.ofNat 2177575937982, Int.negSucc 1527729534319, Int.ofNat 161442976616, Int.ofNat 680803330436, Int.negSucc 783312652420, Int.ofNat 625554137730, Int.negSucc 335146416693, Int.ofNat 155464863088,
    Int.negSucc 59756819176, Int.ofNat 17968033121, Int.negSucc 5504825898, Int.ofNat 1051844722, Int.negSucc 270977050, Int.ofNat 29780683, Int.negSucc 6681737, Int.ofNat 319229
]
]

private def bx_HH_4_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 263429822005652, Int.negSucc 517994790674131, Int.ofNat 489252439048296, Int.negSucc 437491995573034, Int.ofNat 356916830321506, Int.negSucc 244385719583021, Int.ofNat 99875684356119, Int.ofNat 66701707918202,
    Int.negSucc 235849796182114, Int.ofNat 376388066081615, Int.negSucc 454483857403986, Int.ofNat 442576142148483, Int.negSucc 335303280371126, Int.ofNat 156779361625850, Int.ofNat 40216783134923, Int.negSucc 191426185560494,
    Int.ofNat 247557412212718, Int.negSucc 196943440496366, Int.ofNat 74918914760229, Int.ofNat 55118272699931, Int.negSucc 130845684930922, Int.ofNat 126436966528727, Int.negSucc 59941675957253, Int.negSucc 19288690128655,
    Int.ofNat 65001192116860, Int.negSucc 60569686972214, Int.ofNat 22810606171171, Int.ofNat 13608887193965, Int.negSucc 25649953183276, Int.ofNat 12387824159843, Int.ofNat 7459055934742, Int.negSucc 15042467959726,
    Int.ofNat 6325263993702, Int.ofNat 9186203254864, Int.negSucc 16916072520673, Int.ofNat 11368896775690, Int.ofNat 1462549067371, Int.negSucc 11694454821360, Int.ofNat 12451676980234, Int.negSucc 5344643484372,
    Int.negSucc 2494539145465, Int.ofNat 6677250051267, Int.negSucc 5805920124571, Int.ofNat 2188129065470, Int.ofNat 227086350615, Int.negSucc 1722669167628, Int.ofNat 2552299514639, Int.negSucc 2319123082054,
    Int.ofNat 1840922402077, Int.negSucc 203254335403, Int.negSucc 2552438003581, Int.ofNat 3799923051634, Int.negSucc 2052007617007, Int.negSucc 1178865826080, Int.ofNat 3482872947896, Int.negSucc 3541585596070,
    Int.ofNat 525285789364, Int.ofNat 3601136958100, Int.negSucc 4164176940326, Int.ofNat 561514361030, Int.ofNat 2903895708159, Int.negSucc 3141562394306, Int.ofNat 682238972065, Int.ofNat 1806928919828,
    Int.negSucc 2256532014566, Int.ofNat 1016087550348, Int.ofNat 198076100922, Int.negSucc 760979444751, Int.ofNat 812860754807, Int.negSucc 507288137264, Int.ofNat 271820196713, Int.negSucc 113240954675,
    Int.ofNat 38321424482, Int.negSucc 12360072454, Int.ofNat 2637339870, Int.negSucc 702917088, Int.ofNat 86078667, Int.negSucc 19737684, Int.ofNat 1050798, Int.negSucc 213372
],
  [
    Int.ofNat 63577517631337, Int.negSucc 135157657569294, Int.ofNat 159131647797409, Int.negSucc 196602728097583, Int.ofNat 244297407652212, Int.negSucc 295083168216430, Int.ofNat 339980228990672, Int.negSucc 365864758870390,
    Int.ofNat 360306972379040, Int.negSucc 312157900153864, Int.ofNat 219986598041977, Int.negSucc 93023439398481, Int.negSucc 43773866244768, Int.ofNat 157883444551415, Int.negSucc 216134774333867, Int.ofNat 201737531840810,
    Int.negSucc 121805368830643, Int.ofNat 9955236094301, Int.ofNat 87464541513706, Int.negSucc 131966558516830, Int.ofNat 111042784466718, Int.negSucc 45291527422343, Int.negSucc 26052427380217, Int.ofNat 65627783112118,
    Int.negSucc 60569686972214, Int.ofNat 25124820604257, Int.ofNat 11665079444810, Int.negSucc 26387491920001, Int.ofNat 16501605027259, Int.ofNat 3688755013581, Int.negSucc 15275559817906, Int.ofNat 10133853133242,
    Int.ofNat 4493863276440, Int.negSucc 15934465209343, Int.ofNat 14708816388281, Int.negSucc 3245898233706, Int.negSucc 8643270196389, Int.ofNat 13517603223551, Int.negSucc 8813128024367, Int.ofNat 388808290057,
    Int.ofNat 5445274330914, Int.negSucc 6773018612714, Int.ofNat 3920793575890, Int.negSucc 653229752597, Int.negSucc 1033853733602, Int.ofNat 2089440929286, Int.negSucc 2615553643524, Int.ofNat 2300894872501,
    Int.negSucc 1215178654825, Int.negSucc 974566811776, Int.ofNat 3570086355652, Int.negSucc 3534595628147, Int.ofNat 497862002402, Int.ofNat 2441997373747, Int.negSucc 3743950850361, Int.ofNat 2540310120346,
    Int.ofNat 1159524018749, Int.negSucc 4122105469889, Int.ofNat 3256430438636, Int.ofNat 645363652551, Int.negSucc 3604924098842, Int.ofNat 2663079770488, Int.ofNat 474800859572, Int.negSucc 2283133211094,
    Int.ofNat 1881010424427, Int.negSucc 621412691677, Int.negSucc 484763203419, Int.ofNat 901024698992, Int.negSucc 693774543895, Int.ofNat 437366117523, Int.negSucc 200044525520, Int.ofNat 76535700644,
    Int.negSucc 26129858436, Int.ofNat 6236279276, Int.negSucc 1724126860, Int.ofNat 235441137, Int.negSucc 55236186, Int.ofNat 3278490, Int.negSucc 674257, Int.ofNat 0
],
  [
    Int.negSucc 141032992490130, Int.ofNat 281420522694222, Int.negSucc 278810942555316, Int.ofNat 272222669883656, Int.negSucc 258585920421287, Int.ofNat 234028387109280, Int.negSucc 195047610035379, Int.ofNat 139297220019516,
    Int.negSucc 68015862692971, Int.negSucc 13390751521336, Int.ofNat 93352294484470, Int.negSucc 156879458503211, Int.ofNat 187419394524492, Int.negSucc 174683923160879, Int.ofNat 118527653294557, Int.negSucc 34210509721786,
    Int.negSucc 52102424891202, Int.ofNat 110806427657088, Int.negSucc 122194688866342, Int.ofNat 86142276585474, Int.negSucc 22501896062813, Int.negSucc 36771619003339, Int.ofNat 66102995104634, Int.negSucc 56807450554740,
    Int.ofNat 22810606171171, Int.ofNat 11665079444810, Int.negSucc 26720463563692, Int.ofNat 18087151622158, Int.ofNat 1203838721708, Int.negSucc 15006283465298, Int.ofNat 12829971034459, Int.ofNat 900615180875,
    Int.negSucc 14040609711443, Int.ofNat 16924804097169, Int.negSucc 7586243862116, Int.negSucc 5311165070503, Int.ofNat 13103869523800, Int.negSucc 11809223624047, Int.ofNat 3814311892409, Int.ofNat 3795358025423,
    Int.negSucc 6970680959697, Int.ofNat 5747688615277, Int.negSucc 2163188660216, Int.negSucc 692479835397, Int.ofNat 1785421965322, Int.negSucc 2601391339807, Int.ofNat 2667220135952, Int.negSucc 1574242768916,
    Int.ofNat 134952774849, Int.ofNat 2238207404636, Int.negSucc 3832452411766, Int.ofNat 2293930721610, Int.ofNat 821354403134, Int.negSucc 3179720945308, Int.ofNat 3528388108358, Int.negSucc 1312733382838,
    Int.negSucc 2449006884847, Int.ofNat 4520832756296, Int.negSucc 2109233353066, Int.negSucc 2345839256545, Int.ofNat 3744610757299, Int.negSucc 1469543968726, Int.negSucc 1312201746314, Int.ofNat 2364948588421,
    Int.negSucc 1607422436669, Int.ofNat 106174616561, Int.ofNat 774756930722, Int.negSucc 838968750899, Int.ofNat 642398041032, Int.negSucc 328400449447, Int.ofNat 142952190685, Int.negSucc 52003395842,
    Int.ofNat 13911903174, Int.negSucc 4001945202, Int.ofNat 610029688, Int.negSucc 146620197, Int.ofNat 9709376, Int.negSucc 2022772, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27069361638945, Int.negSucc 50526554520711, Int.ofNat 39559561260050, Int.negSucc 21319202936003, Int.negSucc 3965430381228, Int.ofNat 35316045790290, Int.negSucc 70521495064970, Int.ofNat 105967445544267,
    Int.negSucc 135928935128732, Int.ofNat 154016776136524, Int.negSucc 153084040110896, Int.ofNat 129316978877933, Int.negSucc 82350206336383, Int.ofNat 20099962091545, Int.ofNat 44744422053019, Int.negSucc 94021270347840,
    Int.ofNat 113847154410029, Int.negSucc 97244697044148, Int.ofNat 51838545521374, Int.ofNat 4455157951156, Int.negSucc 48745279798738, Int.ofNat 64409766404020, Int.negSucc 49731137395509, Int.ofNat 16688560839507,
    Int.ofNat 13608887193965, Int.negSucc 26387491920001, Int.ofNat 18087151622158, Int.ofNat 502576947422, Int.negSucc 14228013268236, Int.ofNat 14112183983634, Int.negSucc 1489580991221, Int.negSucc 12402762976224,
    Int.ofNat 17513516770928, Int.negSucc 10849207267450, Int.negSucc 2295160034055, Int.ofNat 12123900281546, Int.negSucc 13336312485060, Int.ofNat 6989805969060, Int.ofNat 1863690998955, Int.negSucc 6801186944680,
    Int.ofNat 6714289214319, Int.negSucc 3724364959385, Int.negSucc 65977369765, Int.ofNat 1734302253542, Int.negSucc 2161846895299, Int.ofNat 2598924316761, Int.negSucc 2034991407803, Int.ofNat 900066119551,
    Int.ofNat 849898522516, Int.negSucc 3079720584267, Int.ofNat 3599062480478, Int.negSucc 1162066663688, Int.negSucc 2238963831056, Int.ofNat 3769976172536, Int.negSucc 2845030912875, Int.negSucc 285367512805,
    Int.ofNat 3867965440490, Int.negSucc 3967121051884, Int.ofNat 178267122535, Int.ofNat 3225023768984, Int.negSucc 3225196140788, Int.ofNat 507717064030, Int.ofNat 2082813867409, Int.negSucc 2404970321399,
    Int.ofNat 963383498358, Int.ofNat 331459055279, Int.negSucc 857092408783, Int.ofNat 849661547769, Int.negSucc 498557252163, Int.ofNat 249169130436, Int.negSucc 97382762753, Int.ofNat 29281510851,
    Int.negSucc 8796001260, Int.ofNat 1498625706, Int.negSucc 369553210, Int.ofNat 27330095, Int.negSucc 5768646, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55658436108700, Int.negSucc 112216851787458, Int.ofNat 115488303838238, Int.negSucc 119502254887857, Int.ofNat 123702008481202, Int.negSucc 125374362182925, Int.ofNat 122883688857516, Int.negSucc 112988620226424,
    Int.ofNat 94150628055893, Int.negSucc 64856066467826, Int.ofNat 26662841886275, Int.ofNat 16739951670593, Int.negSucc 58318893244881, Int.ofNat 89281843494032, Int.negSucc 101563294981399, Int.ofNat 90174408520830,
    Int.negSucc 57541957441222, Int.ofNat 12322166480990, Int.ofNat 30355093626614, Int.negSucc 56792633079949, Int.ofNat 58436825348553, Int.negSucc 38039150199187, Int.ofNat 7536061002732, Int.ofNat 17548230485077,
    Int.negSucc 25649953183276, Int.ofNat 16501605027259, Int.ofNat 1203838721708, Int.negSucc 14228013268236, Int.ofNat 14327388363770, Int.negSucc 3146363759112, Int.negSucc 11033481229413, Int.ofNat 17451700328555,
    Int.negSucc 12729797082164, Int.ofNat 717704893090, Int.ofNat 10657106250321, Int.negSucc 13828625532706, Int.ofNat 9253298789436, Int.negSucc 717329189766, Int.negSucc 5984551493669, Int.ofNat 7153464482214,
    Int.negSucc 4893826119622, Int.ofNat 1282635011124, Int.ofNat 1345954548093, Int.negSucc 2008490932825, Int.ofNat 2315985504115, Int.negSucc 2525278047310, Int.ofNat 1670064237589, Int.ofNat 83034425097,
    Int.negSucc 2103677246048, Int.ofNat 3753052850860, Int.negSucc 2796919294653, Int.negSucc 796789090378, Int.ofNat 3382222798866, Int.negSucc 3488472100197, Int.ofNat 1500716265687, Int.ofNat 1982737554268,
    Int.negSucc 4224138055475, Int.ofNat 2773080921475, Int.ofNat 1238834063544, Int.negSucc 3903356343151, Int.ofNat 2521822740070, Int.ofNat 879903084081, Int.negSucc 2580630123840, Int.ofNat 1885192715971,
    Int.negSucc 452991293383, Int.negSucc 650023067943, Int.ofNat 986748859468, Int.negSucc 694484434052, Int.ofNat 403967228267, Int.negSucc 171419127504, Int.ofNat 58138394559, Int.negSucc 18315472458,
    Int.ofNat 3493321244, Int.negSucc 885313731, Int.ofNat 73205614, Int.negSucc 15657754, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33842664836648, Int.ofNat 66273530862712, Int.negSucc 62436082145529, Int.ofNat 55342040398331, Int.negSucc 45070181446707, Int.ofNat 30733455897650, Int.negSucc 12721365934630, Int.negSucc 8964797662227,
    Int.ofNat 32535003026357, Int.negSucc 55945225280063, Int.ofNat 75384810676681, Int.negSucc 87000165092284, Int.ofNat 86914207918307, Int.negSucc 73041826264032, Int.ofNat 46529552106614, Int.negSucc 11848106939509,
    Int.negSucc 22394269159691, Int.ofNat 47526916479348, Int.negSucc 55673364906754, Int.ofNat 45838762594014, Int.negSucc 22490403765671, Int.negSucc 3457919390406, Int.ofNat 21016438020827, Int.negSucc 23711804256503,
    Int.ofNat 12387824159843, Int.ofNat 3688755013581, Int.negSucc 15006283465298, Int.ofNat 14112183983634, Int.negSucc 3146363759112, Int.negSucc 10374172864957, Int.ofNat 17735278823934, Int.negSucc 13934919230322,
    Int.ofNat 2871270764897, Int.ofNat 8994225863144, Int.negSucc 14274490972948, Int.ofNat 11000854312837, Int.negSucc 3138637551661, Int.negSucc 4541540191127, Int.ofNat 7663223178309, Int.negSucc 6018102060750,
    Int.ofNat 2604708584556, Int.ofNat 536948667348, Int.negSucc 2260061332398, Int.ofNat 2365950317928, Int.negSucc 2490711422698, Int.ofNat 2197017750922, Int.negSucc 447322946338, Int.negSucc 1348120296233,
    Int.ofNat 2990742604211, Int.negSucc 3475858897755, Int.ofNat 1051150993384, Int.ofNat 2230403505303, Int.negSucc 3688331605574, Int.ofNat 2775972721045, Int.negSucc 8107388337, Int.negSucc 3199838803579,
    Int.ofNat 4263137124094, Int.negSucc 1283555800436, Int.negSucc 3044840522456, Int.ofNat 3833899751064, Int.negSucc 993008408079, Int.negSucc 1834392447273, Int.ofNat 2536815636649, Int.negSucc 1459353063418,
    Int.negSucc 145773407104, Int.ofNat 951654813430, Int.negSucc 875954806526, Int.ofNat 606111015327, Int.negSucc 283177420055, Int.ofNat 108832792120, Int.negSucc 36141300734, Int.ofNat 7731341093,
    Int.negSucc 2017606200, Int.ofNat 186800532, Int.negSucc 40494191, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19344719939708, Int.ofNat 40011326517776, Int.negSucc 43018307895295, Int.ofNat 48368118534089, Int.negSucc 54710229148730, Int.ofNat 62248767787122, Int.negSucc 68991203348560, Int.ofNat 74502051183381,
    Int.negSucc 76153422058762, Int.ofNat 73215535960997, Int.negSucc 63396483569166, Int.ofNat 47135635307608, Int.negSucc 24586241076606, Int.negSucc 807004085898, Int.ofNat 25195123619398, Int.negSucc 43078312594027,
    Int.ofNat 50075272505457, Int.negSucc 44448055675764, Int.ofNat 27635290144686, Int.negSucc 6144955548823, Int.negSucc 13043363528856, Int.ofNat 22041726553597, Int.negSucc 19162241775303, Int.ofNat 6668673877749,
    Int.ofNat 7459055934742, Int.negSucc 15275559817906, Int.ofNat 12829971034459, Int.negSucc 1489580991221, Int.negSucc 11033481229413, Int.ofNat 17735278823934, Int.negSucc 14475536049266, Int.ofNat 3546660531391,
    Int.ofNat 8049740658789, Int.negSucc 14349782694712, Int.ofNat 12368642280942, Int.negSucc 4601775555069, Int.negSucc 3266963449869, Int.ofNat 7748994085076, Int.negSucc 7111401341538, Int.ofNat 3392004912500,
    Int.negSucc 141414341751, Int.negSucc 2158299808185, Int.ofNat 2608836640161, Int.negSucc 2164045644888, Int.ofNat 2204643584952, Int.negSucc 1208427695878, Int.negSucc 564914096486, Int.ofNat 2204394020117,
    Int.negSucc 3389185984468, Int.ofNat 2605131285269, Int.ofNat 512712899120, Int.negSucc 3491788999590, Int.ofNat 3686482553799, Int.negSucc 1474764509634, Int.negSucc 1708515849389, Int.ofNat 4234848297187,
    Int.negSucc 3231777214561, Int.negSucc 945012968875, Int.ofNat 3797561839294, Int.negSucc 2894828693711, Int.negSucc 217851822459, Int.ofNat 2558016154526, Int.negSucc 2405208476553, Int.ofNat 650350140275,
    Int.ofNat 639496650814, Int.negSucc 975796307685, Int.ofNat 834919008786, Int.negSucc 437909147371, Int.ofNat 191892691899, Int.negSucc 67592352717, Int.ofNat 16253507705, Int.negSucc 4377625395,
    Int.ofNat 454547962, Int.negSucc 99885673, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31879497747102, Int.negSucc 63592509613662, Int.ofNat 62915798099171, Int.negSucc 61577172136017, Int.ofNat 59034687951043, Int.negSucc 54952389301328, Int.ofNat 48545051046661, Int.negSucc 39660020705951,
    Int.ofNat 27710570942416, Int.negSucc 13422096981407, Int.negSucc 2854891283485, Int.ofNat 18845950796515, Int.negSucc 32942390565458, Int.ofNat 41838246111361, Int.negSucc 44051823267946, Int.ofNat 37912190832608,
    Int.negSucc 24962537437949, Int.ofNat 7926947607400, Int.ofNat 8165135304815, Int.negSucc 18390690574739, Int.ofNat 19789619387958, Int.negSucc 12199174028187, Int.ofNat 53184371945, Int.ofNat 11011627539209,
    Int.negSucc 15042467959726, Int.ofNat 10133853133242, Int.ofNat 900615180875, Int.negSucc 12402762976224, Int.ofNat 17451700328555, Int.negSucc 13934919230322, Int.ofNat 3546660531391, Int.ofNat 7863735648441,
    Int.negSucc 13906644759575, Int.ofNat 12920500065101, Int.negSucc 5673308202674, Int.negSucc 2401093456429, Int.ofNat 7153670481792, Int.negSucc 7658651995184, Int.ofNat 4223494884170, Int.negSucc 656573599375,
    Int.negSucc 1558019955958, Int.ofNat 2549327434601, Int.negSucc 2264165501472, Int.ofNat 2083955163132, Int.negSucc 1839153730191, Int.ofNat 350645963296, Int.ofNat 1778430346701, Int.negSucc 3150847033242,
    Int.ofNat 3241203394931, Int.negSucc 1086941213925, Int.negSucc 2607001177531, Int.ofNat 4097326831585, Int.negSucc 2524663630599, Int.negSucc 277799960004, Int.ofNat 3163899726562, Int.negSucc 4030708639127,
    Int.ofNat 1488211445846, Int.ofNat 2416096333172, Int.negSucc 4053365897372, Int.ofNat 1792163990850, Int.ofNat 1733414016039, Int.negSucc 2910141621417, Int.ofNat 1613751436205, Int.negSucc 9493478957,
    Int.negSucc 908029554586, Int.ofNat 1041849747879, Int.negSucc 631460642746, Int.ofNat 318188783885, Int.negSucc 119802363590, Int.ofNat 32467929427, Int.negSucc 9049274739, Int.ofNat 1055724301,
    Int.negSucc 235214649, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 7293225221137, Int.ofNat 13872207271757, Int.negSucc 11780576991802, Int.ofNat 8263313670103, Int.negSucc 3368162179888, Int.negSucc 2786981020045, Int.ofNat 10019367727553, Int.negSucc 17764932135418,
    Int.ofNat 25518532373845, Int.negSucc 32065500594886, Int.ofNat 36634464542393, Int.negSucc 37656408123406, Int.ofNat 34810521820081, Int.negSucc 27298728222601, Int.ofNat 16501715502157, Int.negSucc 3627121878698,
    Int.negSucc 8021136243381, Int.ofNat 15961229913981, Int.negSucc 17689531168998, Int.ofNat 12821307955253, Int.negSucc 3446512881701, Int.negSucc 7093010850994, Int.ofNat 13543887706028, Int.negSucc 13677640134503,
    Int.ofNat 6325263993702, Int.ofNat 4493863276440, Int.negSucc 14040609711443, Int.ofNat 17513516770928, Int.negSucc 12729797082164, Int.ofNat 2871270764897, Int.ofNat 8049740658789, Int.negSucc 13906644759575,
    Int.ofNat 12948481187428, Int.negSucc 6615436232169, Int.negSucc 1601045929864, Int.ofNat 6759262708315, Int.negSucc 7794305524908, Int.ofNat 5293982097878, Int.negSucc 1399179492326, Int.negSucc 1203558165550,
    Int.ofNat 2343158959580, Int.negSucc 2692214732842, Int.ofNat 2265347582648, Int.negSucc 1857641809779, Int.ofNat 983448466886, Int.ofNat 1283685779314, Int.negSucc 2924615898502, Int.ofNat 3169201775332,
    Int.negSucc 2056246809492, Int.negSucc 1094753240166, Int.ofNat 3726959087337, Int.negSucc 3441740686750, Int.ofNat 1078233889582, Int.ofNat 1852508397385, Int.negSucc 3862963424441, Int.ofNat 3290369448056,
    Int.ofNat 336989823675, Int.negSucc 3958853278344, Int.ofNat 3464080759777, Int.ofNat 145682786216, Int.negSucc 2647376388798, Int.ofNat 2497204023791, Int.negSucc 954884405323, Int.negSucc 590526220272,
    Int.ofNat 1148741026313, Int.negSucc 843894211270, Int.ofNat 495017646910, Int.negSucc 201171734627, Int.ofNat 61637596484, Int.negSucc 17833718595, Int.ofNat 2342388292, Int.negSucc 529232961,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12879403236285, Int.ofNat 26195440801426, Int.negSucc 26826499527301, Int.ofNat 28155252524406, Int.negSucc 29367669570144, Int.ofNat 30727802106295, Int.negSucc 31337354901994, Int.ofNat 31193303391385,
    Int.negSucc 29491702895456, Int.ofNat 26101217395653, Int.negSucc 20745795374750, Int.ofNat 13539935604333, Int.negSucc 5321910829978, Int.negSucc 3229584825065, Int.ofNat 10054705518117, Int.negSucc 14403226224542,
    Int.ofNat 14214166147412, Int.negSucc 10272384017290, Int.ofNat 2583051822631, Int.ofNat 5597550751235, Int.negSucc 12073290702037, Int.ofNat 13690960200734, Int.negSucc 9524458222249, Int.ofNat 968324982928,
    Int.ofNat 9186203254864, Int.negSucc 15934465209343, Int.ofNat 16924804097169, Int.negSucc 10849207267450, Int.ofNat 717704893090, Int.ofNat 8994225863144, Int.negSucc 14349782694712, Int.ofNat 12920500065101,
    Int.negSucc 6615436232169, Int.negSucc 1188132291062, Int.ofNat 6914643741312, Int.negSucc 8063502229040, Int.ofNat 5851198828071, Int.negSucc 2127732183221, Int.negSucc 1248117969243, Int.ofNat 2414063079112,
    Int.negSucc 2748945209791, Int.ofNat 2488596603825, Int.negSucc 1628300417233, Int.ofNat 1129983728146, Int.ofNat 445448152786, Int.negSucc 2428422029868, Int.ofNat 3090093648279, Int.negSucc 2559617015193,
    Int.ofNat 398566717932, Int.ofNat 2689846310534, Int.negSucc 4109073143344, Int.ofNat 2435381609464, Int.ofNat 733335805791, Int.negSucc 3261164376019, Int.ofNat 4015965534367, Int.negSucc 1587099476586,
    Int.negSucc 2654201540668, Int.ofNat 4171656156948, Int.negSucc 1788794275544, Int.negSucc 1522524632105, Int.ofNat 2987558676079, Int.negSucc 2022276974349, Int.ofNat 20084213462, Int.ofNat 1059014676794,
    Int.negSucc 1034713550084, Int.ofNat 720016699558, Int.negSucc 319837623768, Int.ofNat 111201297115, Int.negSucc 33525650163, Int.ofNat 4968702439, Int.negSucc 1138652735, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10676868273156, Int.negSucc 21361663534380, Int.ofNat 20556316437363, Int.negSucc 19689556801170, Int.ofNat 17855371870699, Int.negSucc 15786904210256, Int.ofNat 12579624795544, Int.negSucc 9064001247452,
    Int.ofNat 4513677641454, Int.ofNat 2826981036, Int.negSucc 4817765368964, Int.ofNat 8615245510908, Int.negSucc 11305659360764, Int.ofNat 11734220968717, Int.negSucc 9836153510896, Int.ofNat 5523691505750,
    Int.ofNat 498725809076, Int.negSucc 6616815540004, Int.ofNat 11405349239964, Int.negSucc 12634444850750, Int.ofNat 9907612709971, Int.negSucc 3087702668469, Int.negSucc 5540065120679, Int.ofNat 13168091550052,
    Int.negSucc 16916072520673, Int.ofNat 14708816388281, Int.negSucc 7586243862116, Int.negSucc 2295160034055, Int.ofNat 10657106250321, Int.negSucc 14274490972948, Int.ofNat 12368642280942, Int.negSucc 5673308202674,
    Int.negSucc 1601045929864, Int.ofNat 6914643741312, Int.negSucc 8274199104961, Int.ofNat 5756586075831, Int.negSucc 2353182982907, Int.negSucc 1037840991618, Int.ofNat 2545011130226, Int.negSucc 2473488907552,
    Int.ofNat 2404649117468, Int.negSucc 1790232338832, Int.ofNat 1197866037472, Int.negSucc 266160349066, Int.negSucc 1685355851625, Int.ofNat 3223092476009, Int.negSucc 3018734040148, Int.ofNat 1279406271046,
    Int.ofNat 1552759226945, Int.negSucc 4130510697761, Int.ofNat 3559012384631, Int.negSucc 308417249073, Int.negSucc 2536881831974, Int.ofNat 3896409926498, Int.negSucc 2839923763677, Int.negSucc 711730796965,
    Int.ofNat 3730542250580, Int.negSucc 3457828019589, Int.ofNat 224288241867, Int.ofNat 2817202233735, Int.negSucc 2922240177031, Int.ofNat 891848986638, Int.ofNat 685157925123, Int.negSucc 1143039334511,
    Int.ofNat 973945194300, Int.negSucc 480957202524, Int.ofNat 190609945689, Int.negSucc 60152404344, Int.ofNat 10083543186, Int.negSucc 2344285042, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 402762438990, Int.negSucc 916842902838, Int.ofNat 1599314937282, Int.negSucc 2455452564456, Int.ofNat 3804877452624, Int.negSucc 5147278004756, Int.ofNat 6759095220560, Int.negSucc 7984154214196,
    Int.ofNat 9042317075622, Int.negSucc 9150900643708, Int.ofNat 8536427626815, Int.negSucc 6513554915774, Int.ofNat 3515186300478, Int.ofNat 613738166897, Int.negSucc 5028008891945, Int.ofNat 9022500234062,
    Int.negSucc 11584411324816, Int.ofNat 11540862844485, Int.negSucc 8783581319889, Int.ofNat 2917390644932, Int.ofNat 4156171007839, Int.negSucc 11319565810796, Int.ofNat 15598132842739, Int.negSucc 15848381608366,
    Int.ofNat 11368896775690, Int.negSucc 3245898233706, Int.negSucc 5311165070503, Int.ofNat 12123900281546, Int.negSucc 13828625532706, Int.ofNat 11000854312837, Int.negSucc 4601775555069, Int.negSucc 2401093456429,
    Int.ofNat 6759262708315, Int.negSucc 8063502229040, Int.ofNat 5756586075831, Int.negSucc 2311657996188, Int.negSucc 565760068964, Int.ofNat 2373311055874, Int.negSucc 2532645051921, Int.ofNat 2291696196194,
    Int.negSucc 2168177126379, Int.ofNat 1487849659438, Int.negSucc 394527854089, Int.negSucc 1149773114395, Int.ofNat 3141688972163, Int.negSucc 3435863327863, Int.ofNat 1653456018523, Int.ofNat 747420667384,
    Int.negSucc 3433457801639, Int.ofNat 4081940338316, Int.negSucc 1510049598237, Int.negSucc 1628547868272, Int.ofNat 3482645882127, Int.negSucc 3455568634092, Int.ofNat 1114543597371, Int.ofNat 2474643150408,
    Int.negSucc 4321474854404, Int.ofNat 2080206397365, Int.ofNat 1889671735024, Int.negSucc 3335778297234, Int.ofNat 1896525169390, Int.negSucc 11596064950, Int.negSucc 1095822285232, Int.ofNat 1214868123651,
    Int.negSucc 682982417466, Int.ofNat 310272107976, Int.negSucc 103059394402, Int.ofNat 19590883904, Int.negSucc 4621590513, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3262548860444, Int.ofNat 6420988541128, Int.negSucc 6369352640948, Int.ofNat 6042005877819, Int.negSucc 5698100731923, Int.ofNat 4892620165299, Int.negSucc 3968819759523, Int.ofNat 2352108027855,
    Int.negSucc 590837987659, Int.negSucc 1964520875433, Int.ofNat 4412944678801, Int.negSucc 7361431436526, Int.ofNat 9482278797030, Int.negSucc 11266689164730, Int.ofNat 11185751657016, Int.negSucc 9774580837615,
    Int.ofNat 6007644019375, Int.negSucc 850400823978, Int.negSucc 5362513370276, Int.ofNat 11201941016118, Int.negSucc 15007061087554, Int.ofNat 15982233723030, Int.negSucc 12744999344085, Int.ofNat 6732297534977,
    Int.ofNat 1462549067371, Int.negSucc 8643270196389, Int.ofNat 13103869523800, Int.negSucc 13336312485060, Int.ofNat 9253298789436, Int.negSucc 3138637551661, Int.negSucc 3266963449869, Int.ofNat 7153670481792,
    Int.negSucc 7794305524908, Int.ofNat 5851198828071, Int.negSucc 2353182982907, Int.negSucc 565760068964, Int.ofNat 2201648039931, Int.negSucc 2898407867388, Int.ofNat 2469839548942, Int.negSucc 2146402307706,
    Int.ofNat 1701283397806, Int.negSucc 276141496633, Int.negSucc 1000152940722, Int.ofNat 2612155672302, Int.negSucc 3503836703247, Int.ofNat 2065577956512, Int.ofNat 164199434497, Int.negSucc 2508721041841,
    Int.ofNat 3984179820333, Int.negSucc 2756647695330, Int.negSucc 438329359981, Int.ofNat 3117942394313, Int.negSucc 3766607347430, Int.ofNat 2332568795056, Int.ofNat 1003732022573, Int.negSucc 4171015266277,
    Int.ofNat 3484019279928, Int.ofNat 356033921288, Int.negSucc 3043978384184, Int.ofNat 2821267830393, Int.negSucc 983133874866, Int.negSucc 825071684047, Int.ofNat 1377516741270, Int.negSucc 913683852419,
    Int.ofNat 479244248228, Int.negSucc 168690959336, Int.ofNat 36460811711, Int.negSucc 8729670969, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2383854001648, Int.ofNat 4689979974979, Int.negSucc 5222373002288, Int.ofNat 5599570343852, Int.negSucc 6539593960056, Int.ofNat 7303544996518, Int.negSucc 8483977604103, Int.ofNat 9388323469678,
    Int.negSucc 10382512989179, Int.ofNat 10864230022136, Int.negSucc 10892450393119, Int.ofNat 10076993107517, Int.negSucc 8200586884132, Int.ofNat 5331047625320, Int.negSucc 1191158907933, Int.negSucc 3404958096273,
    Int.ofNat 8494993705865, Int.negSucc 12537117510072, Int.ofNat 15321102360304, Int.negSucc 15356489240435, Int.ofNat 12760697880280, Int.negSucc 7441745679136, Int.ofNat 461873625926, Int.ofNat 6389520253045,
    Int.negSucc 11694454821360, Int.ofNat 13517603223551, Int.negSucc 11809223624047, Int.ofNat 6989805969060, Int.negSucc 717329189766, Int.negSucc 4541540191127, Int.ofNat 7748994085076, Int.negSucc 7658651995184,
    Int.ofNat 5293982097878, Int.negSucc 2127732183221, Int.negSucc 1037840991618, Int.ofNat 2373311055874, Int.negSucc 2898407867388, Int.ofNat 2634254145723, Int.negSucc 1820218732223, Int.ofNat 1582259748992,
    Int.negSucc 484942396413, Int.negSucc 884143223172, Int.ofNat 2081155433569, Int.negSucc 3245880450463, Int.ofNat 2694489022880, Int.negSucc 501434417667, Int.negSucc 1926430154101, Int.ofNat 3673363090578,
    Int.negSucc 3619402791756, Int.ofNat 832749920126, Int.ofNat 2719655266306, Int.negSucc 3977920565295, Int.ofNat 2938925698025, Int.negSucc 215338118618, Int.negSucc 3221179110184, Int.ofNat 4098103900677,
    Int.negSucc 1411228948111, Int.negSucc 2042739495758, Int.ofNat 3419816919986, Int.negSucc 2078313850870, Int.negSucc 291278539273, Int.ofNat 1381574790474, Int.negSucc 1147274512029, Int.ofNat 701569556199,
    Int.negSucc 263923915107, Int.ofNat 65038204675, Int.negSucc 15807782565, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5268461381820, Int.negSucc 10401616421582, Int.ofNat 10458069183209, Int.negSucc 10203719267985, Int.ofNat 10063664805235, Int.negSucc 9495818800648, Int.ofNat 8887314158298, Int.negSucc 7683007578971,
    Int.ofNat 6235229817457, Int.negSucc 4060930202744, Int.ofNat 1500168094710, Int.ofNat 1693018548245, Int.negSucc 5151053106409, Int.ofNat 8683221229066, Int.negSucc 11902263464339, Int.ofNat 14117928943090,
    Int.negSucc 15110474625034, Int.ofNat 14006423894506, Int.negSucc 11157888593800, Int.ofNat 6215890186596, Int.negSucc 364785499149, Int.negSucc 5687123296546, Int.ofNat 10516675178219, Int.negSucc 12823535184569,
    Int.ofNat 12451676980234, Int.negSucc 8813128024367, Int.ofNat 3814311892409, Int.ofNat 1863690998955, Int.negSucc 5984551493669, Int.ofNat 7663223178309, Int.negSucc 7111401341538, Int.ofNat 4223494884170,
    Int.negSucc 1399179492326, Int.negSucc 1248117969243, Int.ofNat 2545011130226, Int.negSucc 2532645051921, Int.ofNat 2469839548942, Int.negSucc 1820218732223, Int.ofNat 1445529215283, Int.negSucc 879601681425,
    Int.negSucc 580139351446, Int.ofNat 2039605325546, Int.negSucc 3080730974288, Int.ofNat 3139907830546, Int.negSucc 1196007084760, Int.negSucc 1733844477894, Int.ofNat 3522188734608, Int.negSucc 3841486735315,
    Int.ofNat 1794540501443, Int.ofNat 2029987981166, Int.negSucc 3998225519193, Int.ofNat 3277020942816, Int.negSucc 1089385221909, Int.negSucc 1967881731429, Int.ofNat 3959238591350, Int.negSucc 2953412429974,
    Int.negSucc 573323678430, Int.ofNat 3491975976019, Int.negSucc 3066672369342, Int.ofNat 493970677976, Int.ofNat 1150464120629, Int.negSucc 1344282356046, Int.ofNat 971707165977, Int.negSucc 394890644703,
    Int.ofNat 111249560628, Int.negSucc 27455622351, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 999071550119, Int.ofNat 1693543918563, Int.negSucc 1462327083953, Int.ofNat 603781556184, Int.ofNat 185460479647, Int.negSucc 1636719920202, Int.ofNat 2997160133185, Int.negSucc 5008705809174,
    Int.ofNat 6822354547897, Int.negSucc 9128252807237, Int.ofNat 10972554860644, Int.negSucc 12899952859991, Int.ofNat 13935054938465, Int.negSucc 14403259574782, Int.ofNat 13560190601560, Int.negSucc 11532426370033,
    Int.ofNat 8230169215478, Int.negSucc 3701925204962, Int.negSucc 1125579911948, Int.ofNat 6229716948866, Int.negSucc 9855027737691, Int.ofNat 12248516498960, Int.negSucc 11864655998841, Int.ofNat 9586479752026,
    Int.negSucc 5344643484372, Int.ofNat 388808290057, Int.ofNat 3795358025423, Int.negSucc 6801186944680, Int.ofNat 7153464482214, Int.negSucc 6018102060750, Int.ofNat 3392004912500, Int.negSucc 656573599375,
    Int.negSucc 1203558165550, Int.ofNat 2414063079112, Int.negSucc 2473488907552, Int.ofNat 2291696196194, Int.negSucc 2146402307706, Int.ofNat 1582259748992, Int.negSucc 879601681425, Int.negSucc 391468598077,
    Int.ofNat 2288304260209, Int.negSucc 3201764727270, Int.ofNat 3076667223807, Int.negSucc 1580310501578, Int.negSucc 1514660698045, Int.ofNat 3482819829799, Int.negSucc 3667525931969, Int.ofNat 2276541114828,
    Int.ofNat 1028848025457, Int.negSucc 3659599238734, Int.ofNat 3667400317160, Int.negSucc 1810549363397, Int.negSucc 893887794692, Int.ofNat 3404429898436, Int.negSucc 3914700712863, Int.ofNat 966515423373,
    Int.ofNat 2962427470240, Int.negSucc 3704971956366, Int.ofNat 1455606552303, Int.ofNat 637807956229, Int.negSucc 1455505460821, Int.ofNat 1270217999051, Int.negSucc 565389269593, Int.ofNat 182563381544,
    Int.negSucc 45759370585, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 5213232189917, Int.ofNat 10495208213527, Int.negSucc 10792296883165, Int.ofNat 11217519058828, Int.negSucc 11781224589536, Int.ofNat 12435438496941, Int.negSucc 13030594120019, Int.ofNat 13628789874424,
    Int.negSucc 13847561798100, Int.ofNat 13923271152493, Int.negSucc 13209462111028, Int.ofNat 12196427915066, Int.negSucc 10036799929480, Int.ofNat 7558628218350, Int.negSucc 3904942393967, Int.ofNat 259873339277,
    Int.ofNat 3976371964826, Int.negSucc 7456765280179, Int.ofNat 10360669406160, Int.negSucc 11702450087295, Int.ofNat 11371873623534, Int.negSucc 9419290067254, Int.ofNat 5797610035927, Int.negSucc 1767861790469,
    Int.negSucc 2494539145465, Int.ofNat 5445274330914, Int.negSucc 6970680959697, Int.ofNat 6714289214319, Int.negSucc 4893826119622, Int.ofNat 2604708584556, Int.negSucc 141414341751, Int.negSucc 1558019955958,
    Int.ofNat 2343158959580, Int.negSucc 2748945209791, Int.ofNat 2404649117468, Int.negSucc 2168177126379, Int.ofNat 1701283397806, Int.negSucc 484942396413, Int.negSucc 580139351446, Int.ofNat 2288304260209,
    Int.negSucc 3320178077409, Int.ofNat 2789511559212, Int.negSucc 1575094907574, Int.negSucc 1024319819506, Int.ofNat 3291767527142, Int.negSucc 3599661013962, Int.ofNat 2499474171915, Int.ofNat 55504420848,
    Int.negSucc 3028573535826, Int.ofNat 4130060213338, Int.negSucc 2555966616430, Int.negSucc 211022907424, Int.ofNat 2821849224465, Int.negSucc 4190744067442, Int.ofNat 2198522581583, Int.ofNat 1923096645317,
    Int.negSucc 3826680960749, Int.ofNat 2460993242693, Int.negSucc 146527255700, Int.negSucc 1430323703581, Int.ofNat 1561530648464, Int.negSucc 775191676409, Int.ofNat 287537325932, Int.negSucc 73214992937,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6574890939196, Int.negSucc 12939756214694, Int.ofNat 12983889822078, Int.negSucc 12581921195431, Int.ofNat 12364654860770, Int.negSucc 11631676164065, Int.ofNat 10952835983074, Int.negSucc 9677092541063,
    Int.ofNat 8294760938239, Int.negSucc 6292254198030, Int.ofNat 4065181910938, Int.negSucc 1362999472542, Int.negSucc 1524277383920, Int.ofNat 4463994380641, Int.negSucc 7293394767219, Int.ofNat 9484411920085,
    Int.negSucc 11061427333165, Int.ofNat 11319951127588, Int.negSucc 10560435038872, Int.ofNat 8358567932811, Int.negSucc 5288707697608, Int.ofNat 1630871570185, Int.ofNat 2047031777130, Int.negSucc 4834649259090,
    Int.ofNat 6677250051267, Int.negSucc 6773018612714, Int.ofNat 5747688615277, Int.negSucc 3724364959385, Int.ofNat 1282635011124, Int.ofNat 536948667348, Int.negSucc 2158299808185, Int.ofNat 2549327434601,
    Int.negSucc 2692214732842, Int.ofNat 2488596603825, Int.negSucc 1790232338832, Int.ofNat 1487849659438, Int.negSucc 276141496633, Int.negSucc 884143223172, Int.ofNat 2039605325546, Int.negSucc 3201764727270,
    Int.ofNat 2789511559212, Int.negSucc 1499244561577, Int.negSucc 555553136877, Int.ofNat 2947003391181, Int.negSucc 3855879965732, Int.ofNat 2778559069597, Int.negSucc 489121206047, Int.negSucc 2428180338569,
    Int.ofNat 4424311185865, Int.negSucc 3273797671881, Int.ofNat 194533820550, Int.ofNat 2407345413775, Int.negSucc 3955211763937, Int.ofNat 2933994696260, Int.ofNat 614070185477, Int.negSucc 3415450789231,
    Int.ofNat 3346639325508, Int.negSucc 1122407952822, Int.negSucc 1228060307196, Int.ofNat 1795813314984, Int.negSucc 1018750776040, Int.ofNat 434812541654, Int.negSucc 112501086708, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1961568299487, Int.ofNat 3693633904639, Int.negSucc 3456678988274, Int.ofNat 2754641254292, Int.negSucc 2041213018035, Int.ofNat 858523699833, Int.ofNat 325727303826, Int.negSucc 1939935388183,
    Int.ofNat 3499734709944, Int.negSucc 5344811082986, Int.ofNat 7000482263470, Int.negSucc 8637011274863, Int.ofNat 9872095735564, Int.negSucc 10636280452054, Int.ofNat 10797708971547, Int.negSucc 10039415674307,
    Int.ofNat 8679941184053, Int.negSucc 6248489746885, Int.ofNat 3615296573612, Int.negSucc 326617403514, Int.negSucc 2419903919849, Int.ofNat 4902867954855, Int.negSucc 6251769691359, Int.ofNat 6486005567774,
    Int.negSucc 5805920124571, Int.ofNat 3920793575890, Int.negSucc 2163188660216, Int.negSucc 65977369765, Int.ofNat 1345954548093, Int.negSucc 2260061332398, Int.ofNat 2608836640161, Int.negSucc 2264165501472,
    Int.ofNat 2265347582648, Int.negSucc 1628300417233, Int.ofNat 1197866037472, Int.negSucc 394527854089, Int.negSucc 1000152940722, Int.ofNat 2081155433569, Int.negSucc 3080730974288, Int.ofNat 3076667223807,
    Int.negSucc 1575094907574, Int.negSucc 555553136877, Int.ofNat 2765289998690, Int.negSucc 4171143074926, Int.ofNat 3134808045666, Int.negSucc 532169699582, Int.negSucc 2141315300580, Int.ofNat 4341690124432,
    Int.negSucc 3750871674697, Int.ofNat 590858744400, Int.ofNat 2102570713808, Int.negSucc 3547092887110, Int.ofNat 3237091927963, Int.negSucc 656016521669, Int.negSucc 2622352694439, Int.ofNat 3960102731522,
    Int.negSucc 2147846026950, Int.negSucc 829580177322, Int.ofNat 1916353295680, Int.negSucc 1284871317523, Int.ofNat 631513453354, Int.negSucc 166073032759, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3220557392490, Int.ofNat 6651463434758, Int.negSucc 6734955835199, Int.ofNat 7234602387914, Int.negSucc 7544579461055, Int.ofNat 8250622539570, Int.negSucc 8636377633039, Int.ofNat 9366951895644,
    Int.negSucc 9580836459479, Int.ofNat 10044567718426, Int.negSucc 9762058894943, Int.ofNat 9601342875452, Int.negSucc 8521719504088, Int.ofNat 7454437143045, Int.negSucc 5502800433979, Int.ofNat 3554662115103,
    Int.negSucc 1110246773682, Int.negSucc 1192700262912, Int.ofNat 3257267095658, Int.negSucc 4982401579052, Int.ofNat 5693211554969, Int.negSucc 6032859972834, Int.ofNat 5069385401793, Int.negSucc 4020489180609,
    Int.ofNat 2188129065470, Int.negSucc 653229752597, Int.negSucc 692479835397, Int.ofNat 1734302253542, Int.negSucc 2008490932825, Int.ofNat 2365950317928, Int.negSucc 2164045644888, Int.ofNat 2083955163132,
    Int.negSucc 1857641809779, Int.ofNat 1129983728146, Int.negSucc 266160349066, Int.negSucc 1149773114395, Int.ofNat 2612155672302, Int.negSucc 3245880450463, Int.ofNat 3139907830546, Int.negSucc 1580310501578,
    Int.negSucc 1024319819506, Int.ofNat 2947003391181, Int.negSucc 4171143074926, Int.ofNat 3307927995204, Int.negSucc 382314471086, Int.negSucc 2145822720233, Int.ofNat 3960924720226, Int.negSucc 3866507311183,
    Int.ofNat 1142333728338, Int.ofNat 1743438661123, Int.negSucc 3281345549919, Int.ofNat 3341657001903, Int.negSucc 1620111622618, Int.negSucc 1709338778096, Int.ofNat 4204385160182, Int.negSucc 3053100243149,
    Int.negSucc 245622856125, Int.ofNat 1872265232273, Int.negSucc 1557753891479, Int.ofNat 881181562820, Int.negSucc 235591976705, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4561936548697, Int.negSucc 8941531254743, Int.ofNat 9080808504585, Int.negSucc 8849964049637, Int.ofNat 8881003612266, Int.negSucc 8530940579231, Int.ofNat 8326087689026, Int.negSucc 7741611036316,
    Int.ofNat 7141919757397, Int.negSucc 6210651607981, Int.ofNat 5094615438682, Int.negSucc 3788411837882, Int.ofNat 2179016861105, Int.negSucc 650625066311, Int.negSucc 1180171471416, Int.ofNat 2552571485212,
    Int.negSucc 4078595206865, Int.ofNat 4798751216740, Int.negSucc 5437878792720, Int.ofNat 5186309530716, Int.negSucc 4678389466480, Int.ofNat 3625509641209, Int.negSucc 2318499506556, Int.ofNat 1099308938996,
    Int.ofNat 227086350615, Int.negSucc 1033853733602, Int.ofNat 1785421965322, Int.negSucc 2161846895299, Int.ofNat 2315985504115, Int.negSucc 2490711422698, Int.ofNat 2204643584952, Int.negSucc 1839153730191,
    Int.ofNat 983448466886, Int.ofNat 445448152786, Int.negSucc 1685355851625, Int.ofNat 3141688972163, Int.negSucc 3503836703247, Int.ofNat 2694489022880, Int.negSucc 1196007084760, Int.negSucc 1514660698045,
    Int.ofNat 3291767527142, Int.negSucc 3855879965732, Int.ofNat 3134808045666, Int.negSucc 382314471086, Int.negSucc 2194993789875, Int.ofNat 3618036638783, Int.negSucc 3749781331251, Int.ofNat 1762979216959,
    Int.ofNat 1274704925494, Int.negSucc 3291145520192, Int.ofNat 3477038486879, Int.negSucc 2146444673896, Int.negSucc 939693043959, Int.ofNat 4069518604000, Int.negSucc 3692384972166, Int.ofNat 481005555136,
    Int.ofNat 1634131034535, Int.negSucc 1819433414519, Int.ofNat 1181584368327, Int.negSucc 321261786416, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2471133198411, Int.ofNat 4756621351108, Int.negSucc 4720477322879, Int.ofNat 4304130633904, Int.negSucc 4035321286588, Int.ofNat 3367362415055, Int.negSucc 2847960984996, Int.ofNat 1923610611120,
    Int.negSucc 1160559603635, Int.ofNat 35524382486, Int.ofNat 895796093490, Int.negSucc 2061051434855, Int.ofNat 2983498658341, Int.negSucc 3915123367027, Int.ofNat 4564388727951, Int.negSucc 4947380842212,
    Int.ofNat 5066747488019, Int.negSucc 4710846014538, Int.ofNat 4204631863156, Int.negSucc 3223584191969, Int.ofNat 2259451798053, Int.negSucc 1088328628231, Int.ofNat 16983997368, Int.ofNat 849327241806,
    Int.negSucc 1722669167628, Int.ofNat 2089440929286, Int.negSucc 2601391339807, Int.ofNat 2598924316761, Int.negSucc 2525278047310, Int.ofNat 2197017750922, Int.negSucc 1208427695878, Int.ofNat 350645963296,
    Int.ofNat 1283685779314, Int.negSucc 2428422029868, Int.ofNat 3223092476009, Int.negSucc 3435863327863, Int.ofNat 2065577956512, Int.negSucc 501434417667, Int.negSucc 1733844477894, Int.ofNat 3482819829799,
    Int.negSucc 3599661013962, Int.ofNat 2778559069597, Int.negSucc 532169699582, Int.negSucc 2145822720233, Int.ofNat 3618036638783, Int.negSucc 3666059427357, Int.ofNat 2186521968917, Int.ofNat 837267056834,
    Int.negSucc 3490613947384, Int.ofNat 3721044308081, Int.negSucc 2274008805178, Int.negSucc 468856475682, Int.ofNat 3639549612524, Int.negSucc 3994592454343, Int.ofNat 1280411564812, Int.ofNat 1208112562212,
    Int.negSucc 2053110617998, Int.ofNat 1522930963621, Int.negSucc 421209897746, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 453485241886, Int.ofNat 1038977072734, Int.negSucc 1100232632492, Int.ofNat 1427376494725, Int.negSucc 1657638849786, Int.ofNat 2155302135095, Int.negSucc 2502050840487, Int.ofNat 3105969272435,
    Int.negSucc 3478565278666, Int.ofNat 4071126877647, Int.negSucc 4339975739359, Int.ofNat 4752189563781, Int.negSucc 4773752884538, Int.ofNat 4821686713107, Int.negSucc 4498141927369, Int.ofNat 4059647765415,
    Int.negSucc 3413341004031, Int.ofNat 2516680445044, Int.negSucc 1719724236296, Int.ofNat 579304113367, Int.ofNat 125935551929, Int.negSucc 1179778503114, Int.ofNat 1644887500340, Int.negSucc 2304360296867,
    Int.ofNat 2552299514639, Int.negSucc 2615553643524, Int.ofNat 2667220135952, Int.negSucc 2034991407803, Int.ofNat 1670064237589, Int.negSucc 447322946338, Int.negSucc 564914096486, Int.ofNat 1778430346701,
    Int.negSucc 2924615898502, Int.ofNat 3090093648279, Int.negSucc 3018734040148, Int.ofNat 1653456018523, Int.ofNat 164199434497, Int.negSucc 1926430154101, Int.ofNat 3522188734608, Int.negSucc 3667525931969,
    Int.ofNat 2499474171915, Int.negSucc 489121206047, Int.negSucc 2141315300580, Int.ofNat 3960924720226, Int.negSucc 3749781331251, Int.ofNat 2186521968917, Int.ofNat 655646751109, Int.negSucc 3672576447584,
    Int.ofNat 3978246098538, Int.negSucc 2173855083472, Int.negSucc 293872218507, Int.ofNat 3071400988782, Int.negSucc 3990810717800, Int.ofNat 2066476865376, Int.ofNat 643202541630, Int.negSucc 2246421685344,
    Int.ofNat 1887110107096, Int.negSucc 531090740636, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2080685521044, Int.negSucc 4133437489975, Int.ofNat 4212709382914, Int.negSucc 4242764697931, Int.ofNat 4335823577662, Int.negSucc 4401227899392, Int.ofNat 4440487067941, Int.negSucc 4493484268339,
    Int.ofNat 4389096626335, Int.negSucc 4367240194392, Int.ofNat 4028684449704, Int.negSucc 3875028587421, Int.ofNat 3249904397426, Int.negSucc 2939884595507, Int.ofNat 2060546471249, Int.negSucc 1620658010643,
    Int.ofNat 630716441952, Int.negSucc 128118290079, Int.negSucc 746440984464, Int.ofNat 1244855295314, Int.negSucc 1786438219854, Int.ofNat 2238899449240, Int.negSucc 2334414298660, Int.ofNat 2664151270405,
    Int.negSucc 2319123082054, Int.ofNat 2300894872501, Int.negSucc 1574242768916, Int.ofNat 900066119551, Int.ofNat 83034425097, Int.negSucc 1348120296233, Int.ofNat 2204394020117, Int.negSucc 3150847033242,
    Int.ofNat 3169201775332, Int.negSucc 2559617015193, Int.ofNat 1279406271046, Int.ofNat 747420667384, Int.negSucc 2508721041841, Int.ofNat 3673363090578, Int.negSucc 3841486735315, Int.ofNat 2276541114828,
    Int.ofNat 55504420848, Int.negSucc 2428180338569, Int.ofNat 4341690124432, Int.negSucc 3866507311183, Int.ofNat 1762979216959, Int.ofNat 837267056834, Int.negSucc 3672576447584, Int.ofNat 4089172801126,
    Int.negSucc 2054339306777, Int.negSucc 289515744656, Int.ofNat 2551626781296, Int.negSucc 3803350024064, Int.ofNat 2750578272588, Int.ofNat 27381317992, Int.negSucc 2393539052468, Int.ofNat 2248471616966,
    Int.negSucc 644088770559, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 1857147445253, Int.ofNat 3451879091588, Int.negSucc 3669422019444, Int.ofNat 3356165545774, Int.negSucc 3519581466960, Int.ofNat 3139138943720, Int.negSucc 3224725730572, Int.ofNat 2760919164508,
    Int.negSucc 2736881344223, Int.ofNat 2188974399684, Int.negSucc 2026581186598, Int.ofNat 1424674794958, Int.negSucc 1111105582875, Int.ofNat 521700364619, Int.negSucc 69309821039, Int.negSucc 420486326380,
    Int.ofNat 970994425123, Int.negSucc 1290754792696, Int.ofNat 1865262347788, Int.negSucc 1993320626807, Int.ofNat 2461939313654, Int.negSucc 2406201155681, Int.ofNat 2553380027373, Int.negSucc 2273113028150,
    Int.ofNat 1840922402077, Int.negSucc 1215178654825, Int.ofNat 134952774849, Int.ofNat 849898522516, Int.negSucc 2103677246048, Int.ofNat 2990742604211, Int.negSucc 3389185984468, Int.ofNat 3241203394931,
    Int.negSucc 2056246809492, Int.ofNat 398566717932, Int.ofNat 1552759226945, Int.negSucc 3433457801639, Int.ofNat 3984179820333, Int.negSucc 3619402791756, Int.ofNat 1794540501443, Int.ofNat 1028848025457,
    Int.negSucc 3028573535826, Int.ofNat 4424311185865, Int.negSucc 3750871674697, Int.ofNat 1142333728338, Int.ofNat 1274704925494, Int.negSucc 3490613947384, Int.ofNat 3978246098538, Int.negSucc 2054339306777,
    Int.negSucc 309219769207, Int.ofNat 2244112388760, Int.negSucc 3596876441151, Int.ofNat 3254748441542, Int.negSucc 528418927864, Int.negSucc 2495287554956, Int.ofNat 2576373727773, Int.negSucc 751436898986,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 987858741205, Int.negSucc 1979539678936, Int.ofNat 1915584283375, Int.negSucc 1845315858186, Int.ofNat 1731504353016, Int.negSucc 1570612830067, Int.ofNat 1414728834246, Int.negSucc 1148265619088,
    Int.ofNat 957428037390, Int.negSucc 578972687059, Int.ofNat 360046347018, Int.ofNat 119774047003, Int.negSucc 361993323926, Int.ofNat 906745909735, Int.negSucc 1169807897895, Int.ofNat 1708315577075,
    Int.negSucc 1980088956994, Int.ofNat 2396873491564, Int.negSucc 2619949875427, Int.ofNat 2752249735397, Int.negSucc 2777351489150, Int.ofNat 2447906794883, Int.negSucc 2044040202230, Int.ofNat 1177283182831,
    Int.negSucc 203254335403, Int.negSucc 974566811776, Int.ofNat 2238207404636, Int.negSucc 3079720584267, Int.ofNat 3753052850860, Int.negSucc 3475858897755, Int.ofNat 2605131285269, Int.negSucc 1086941213925,
    Int.negSucc 1094753240166, Int.ofNat 2689846310534, Int.negSucc 4130510697761, Int.ofNat 4081940338316, Int.negSucc 2756647695330, Int.ofNat 832749920126, Int.ofNat 2029987981166, Int.negSucc 3659599238734,
    Int.ofNat 4130060213338, Int.negSucc 3273797671881, Int.ofNat 590858744400, Int.ofNat 1743438661123, Int.negSucc 3291145520192, Int.ofNat 3721044308081, Int.negSucc 2173855083472, Int.negSucc 289515744656,
    Int.ofNat 2244112388760, Int.negSucc 3510077382479, Int.ofNat 3521837391966, Int.negSucc 915390011559, Int.negSucc 2557147262641, Int.ofNat 2839269006118, Int.negSucc 843449580494, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 228030750415, Int.ofNat 505352338851, Int.negSucc 380938411064, Int.ofNat 349526683243, Int.negSucc 154469372511, Int.ofNat 34738859772, Int.ofNat 224443159092, Int.negSucc 440186413480,
    Int.ofNat 750037864453, Int.negSucc 1063437025678, Int.ofNat 1397277810314, Int.negSucc 1791683739249, Int.ofNat 2102362856611, Int.negSucc 2523139183418, Int.ofNat 2736184014651, Int.negSucc 3067404452769,
    Int.ofNat 3079703038245, Int.negSucc 3135059792885, Int.ofNat 2832675456000, Int.negSucc 2399251104305, Int.ofNat 1716299109395, Int.negSucc 695141486201, Int.negSucc 276645290378, Int.ofNat 1648561209873,
    Int.negSucc 2552438003581, Int.ofNat 3570086355652, Int.negSucc 3832452411766, Int.ofNat 3599062480478, Int.negSucc 2796919294653, Int.ofNat 1051150993384, Int.ofNat 512712899120, Int.negSucc 2607001177531,
    Int.ofNat 3726959087337, Int.negSucc 4109073143344, Int.ofNat 3559012384631, Int.negSucc 1510049598237, Int.negSucc 438329359981, Int.ofNat 2719655266306, Int.negSucc 3998225519193, Int.ofNat 3667400317160,
    Int.negSucc 2555966616430, Int.ofNat 194533820550, Int.ofNat 2102570713808, Int.negSucc 3281345549919, Int.ofNat 3477038486879, Int.negSucc 2274008805178, Int.negSucc 293872218507, Int.ofNat 2551626781296,
    Int.negSucc 3596876441151, Int.ofNat 3521837391966, Int.negSucc 1054082817649, Int.negSucc 2585844657983, Int.ofNat 3009625146485, Int.negSucc 910925546934, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 951374580871, Int.ofNat 1776614809368, Int.negSucc 1980057106814, Int.ofNat 1929168117701, Int.negSucc 2203343440372, Int.ofNat 2218512485970, Int.negSucc 2542981776195, Int.ofNat 2605982276347,
    Int.negSucc 2937888288849, Int.ofNat 3016804789943, Int.negSucc 3281187220834, Int.ofNat 3324706075630, Int.negSucc 3409724341299, Int.ofNat 3344519594503, Int.negSucc 3113612431289, Int.ofNat 2853378989055,
    Int.negSucc 2191511894857, Int.ofNat 1670321779079, Int.negSucc 576036851594, Int.negSucc 185582755668, Int.ofNat 1482922556110, Int.negSucc 2297198918863, Int.ofNat 3282556834303, Int.negSucc 3770092280652,
    Int.ofNat 3799923051634, Int.negSucc 3534595628147, Int.ofNat 2293930721610, Int.negSucc 1162066663688, Int.negSucc 796789090378, Int.ofNat 2230403505303, Int.negSucc 3491788999590, Int.ofNat 4097326831585,
    Int.negSucc 3441740686750, Int.ofNat 2435381609464, Int.negSucc 308417249073, Int.negSucc 1628547868272, Int.ofNat 3117942394313, Int.negSucc 3977920565295, Int.ofNat 3277020942816, Int.negSucc 1810549363397,
    Int.negSucc 211022907424, Int.ofNat 2407345413775, Int.negSucc 3547092887110, Int.ofNat 3341657001903, Int.negSucc 2146444673896, Int.negSucc 468856475682, Int.ofNat 3071400988782, Int.negSucc 3803350024064,
    Int.ofNat 3254748441542, Int.negSucc 915390011559, Int.negSucc 2585844657983, Int.ofNat 3068637404259, Int.negSucc 946648117402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1747418370362, Int.negSucc 3437352859799, Int.ofNat 3509170951403, Int.negSucc 3446340987248, Int.ofNat 3534671322924, Int.negSucc 3429572165615, Int.ofNat 3517936377295, Int.negSucc 3317362434246,
    Int.ofNat 3369031388629, Int.negSucc 3008797640260, Int.ofNat 2967574367317, Int.negSucc 2387628570497, Int.ofNat 2186570311819, Int.negSucc 1361469382611, Int.ofNat 947028951950, Int.ofNat 67737371102,
    Int.negSucc 691291818555, Int.ofNat 1711365336900, Int.negSucc 2425720725784, Int.ofNat 3127429411113, Int.negSucc 3668322106751, Int.ofNat 3675398903696, Int.negSucc 3691079901799, Int.ofNat 2795764561348,
    Int.negSucc 2052007617007, Int.ofNat 497862002402, Int.ofNat 821354403134, Int.negSucc 2238963831056, Int.ofNat 3382222798866, Int.negSucc 3688331605574, Int.ofNat 3686482553799, Int.negSucc 2524663630599,
    Int.ofNat 1078233889582, Int.ofNat 733335805791, Int.negSucc 2536881831974, Int.ofNat 3482645882127, Int.negSucc 3766607347430, Int.ofNat 2938925698025, Int.negSucc 1089385221909, Int.negSucc 893887794692,
    Int.ofNat 2821849224465, Int.negSucc 3955211763937, Int.ofNat 3237091927963, Int.negSucc 1620111622618, Int.negSucc 939693043959, Int.ofNat 3639549612524, Int.negSucc 3990810717800, Int.ofNat 2750578272588,
    Int.negSucc 528418927864, Int.negSucc 2557147262641, Int.ofNat 3009625146485, Int.negSucc 946648117402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1143045511871, Int.ofNat 2521993764638, Int.negSucc 2213748420498, Int.ofNat 2371174557405, Int.negSucc 1985348759139, Int.ofNat 2044469051424, Int.negSucc 1570497437662, Int.ofNat 1499830931972,
    Int.negSucc 932217127941, Int.ofNat 697275333475, Int.negSucc 51108058067, Int.negSucc 367313095814, Int.ofNat 1036965472872, Int.negSucc 1613645844973, Int.ofNat 2194869796791, Int.negSucc 2826133015365,
    Int.ofNat 3150278993986, Int.negSucc 3634990172443, Int.ofNat 3514814918352, Int.negSucc 3586386535157, Int.ofNat 2907643236825, Int.negSucc 2353551554220, Int.ofNat 1203421116026, Int.negSucc 64363636774,
    Int.negSucc 1178865826080, Int.ofNat 2441997373747, Int.negSucc 3179720945308, Int.ofNat 3769976172536, Int.negSucc 3488472100197, Int.ofNat 2775972721045, Int.negSucc 1474764509634, Int.negSucc 277799960004,
    Int.ofNat 1852508397385, Int.negSucc 3261164376019, Int.ofNat 3896409926498, Int.negSucc 3455568634092, Int.ofNat 2332568795056, Int.negSucc 215338118618, Int.negSucc 1967881731429, Int.ofNat 3404429898436,
    Int.negSucc 4190744067442, Int.ofNat 2933994696260, Int.negSucc 656016521669, Int.negSucc 1709338778096, Int.ofNat 4069518604000, Int.negSucc 3994592454343, Int.ofNat 2066476865376, Int.ofNat 27381317992,
    Int.negSucc 2495287554956, Int.ofNat 2839269006118, Int.negSucc 910925546934, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 192313205273, Int.ofNat 396805112121, Int.negSucc 487538040265, Int.ofNat 588719696759, Int.negSucc 794176631322, Int.ofNat 967851842040, Int.negSucc 1293033677863, Int.ofNat 1515331339357,
    Int.negSucc 1947899451413, Int.ofNat 2179955771221, Int.negSucc 2674744307922, Int.ofNat 2854907533119, Int.negSucc 3318065996965, Int.ofNat 3359217476443, Int.negSucc 3643101050245, Int.ofNat 3443516534526,
    Int.negSucc 3370631151378, Int.ofNat 2847859689335, Int.negSucc 2282610015997, Int.ofNat 1433739983695, Int.negSucc 401309407268, Int.negSucc 625733115463, Int.ofNat 1823781899321, Int.negSucc 2693853174810,
    Int.ofNat 3482872947896, Int.negSucc 3743950850361, Int.ofNat 3528388108358, Int.negSucc 2845030912875, Int.ofNat 1500716265687, Int.negSucc 8107388337, Int.negSucc 1708515849389, Int.ofNat 3163899726562,
    Int.negSucc 3862963424441, Int.ofNat 4015965534367, Int.negSucc 2839923763677, Int.ofNat 1114543597371, Int.ofNat 1003732022573, Int.negSucc 3221179110184, Int.ofNat 3959238591350, Int.negSucc 3914700712863,
    Int.ofNat 2198522581583, Int.ofNat 614070185477, Int.negSucc 2622352694439, Int.ofNat 4204385160182, Int.negSucc 3692384972166, Int.ofNat 1280411564812, Int.ofNat 643202541630, Int.negSucc 2393539052468,
    Int.ofNat 2576373727773, Int.negSucc 843449580494, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1454071980917, Int.negSucc 3035234240130, Int.ofNat 2967945364727, Int.negSucc 3148320081607, Int.ofNat 3132935202157, Int.negSucc 3343187051218, Int.ofNat 3356818038189, Int.negSucc 3551990749699,
    Int.ofNat 3553997787141, Int.negSucc 3663793805578, Int.ofNat 3593631456178, Int.negSucc 3525437751118, Int.ofNat 3306360217831, Int.negSucc 2963791450905, Int.ofNat 2520023306541, Int.negSucc 1845241379444,
    Int.ofNat 1139937141464, Int.negSucc 178923036526, Int.negSucc 727544198566, Int.ofNat 1760467826493, Int.negSucc 2652934130903, Int.ofNat 3368111805580, Int.negSucc 3872873575097, Int.ofNat 3830893607705,
    Int.negSucc 3541585596070, Int.ofNat 2540310120346, Int.negSucc 1312733382838, Int.negSucc 285367512805, Int.ofNat 1982737554268, Int.negSucc 3199838803579, Int.ofNat 4234848297187, Int.negSucc 4030708639127,
    Int.ofNat 3290369448056, Int.negSucc 1587099476586, Int.negSucc 711730796965, Int.ofNat 2474643150408, Int.negSucc 4171015266277, Int.ofNat 4098103900677, Int.negSucc 2953412429974, Int.ofNat 966515423373,
    Int.ofNat 1923096645317, Int.negSucc 3415450789231, Int.ofNat 3960102731522, Int.negSucc 3053100243149, Int.ofNat 481005555136, Int.ofNat 1208112562212, Int.negSucc 2246421685344, Int.ofNat 2248471616966,
    Int.negSucc 751436898986, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r0_e0_M : List (List Int) := bx_HH_4_r0_e0_p0 ++ bx_HH_4_r0_e0_p1 ++ bx_HH_4_r0_e0_p2 ++ bx_HH_4_r0_e0_p3 ++ bx_HH_4_r0_e0_p4 ++ bx_HH_4_r0_e0_p5 ++ bx_HH_4_r0_e0_p6
private def bx_HH_4_r0_e0 : List (List Int) × Nat := (bx_HH_4_r0_e0_M, 8779621903947115)
private def bx_HH_4_r0 : List (List (List Int) × Nat) := [bx_HH_4_r0_e0]

private def bx_HH_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 27818038787526473249, Int.negSucc 50720123979175185661, Int.ofNat 37685662120756955373, Int.negSucc 20906345043622945748, Int.ofNat 5515522890844739561, Int.ofNat 4662792610345248273, Int.negSucc 8368153134071170245, Int.ofNat 6867512788664936271,
    Int.negSucc 2855585570058255534, Int.negSucc 996058129398701782, Int.ofNat 3096072469911910108, Int.negSucc 3211425294412757314, Int.ofNat 2060275657560781350, Int.negSucc 624333880428985177, Int.negSucc 399300269823021198, Int.ofNat 795230108223271976,
    Int.negSucc 716264398428043163, Int.ofNat 442987784396514238, Int.negSucc 192002310454703737, Int.ofNat 48481761746759812, Int.ofNat 1409094386868738, Int.negSucc 5460979850706958, Int.ofNat 26260432177, Int.ofNat 1706634552500037,
    Int.negSucc 415145388525226, Int.negSucc 579734710655869, Int.ofNat 395591163536435, Int.ofNat 103791337584607, Int.negSucc 221647130199066, Int.ofNat 39685653609628, Int.ofNat 91038466483679, Int.negSucc 54117687420885,
    Int.negSucc 29340275322106, Int.ofNat 45998529120803, Int.negSucc 7277249305581, Int.negSucc 21600395823585, Int.ofNat 15368507654488, Int.ofNat 1631794453210, Int.negSucc 5110726977617, Int.negSucc 1432458645009,
    Int.ofNat 3706774037552, Int.ofNat 2026308090677, Int.negSucc 6993521977720, Int.ofNat 4155314455681, Int.ofNat 2593405993451, Int.negSucc 5788768180755, Int.ofNat 3401264102497, Int.ofNat 1068683147514,
    Int.negSucc 3180124205602, Int.ofNat 1909975853982, Int.ofNat 58556436522, Int.negSucc 764427270923, Int.ofNat 782146126345, Int.negSucc 568984794395, Int.ofNat 187708083568, Int.ofNat 71896131833,
    Int.negSucc 330878611151, Int.ofNat 663749272054, Int.negSucc 555786519688, Int.negSucc 252695646545, Int.ofNat 1009199367688, Int.negSucc 655717414948, Int.negSucc 427211268594, Int.ofNat 881171296613,
    Int.negSucc 335921111210, Int.negSucc 303151600226, Int.ofNat 445613512989, Int.negSucc 278042998278, Int.ofNat 27779763746, Int.ofNat 248774379379, Int.negSucc 148461323831, Int.ofNat 66061036271,
    Int.negSucc 52917033731, Int.negSucc 56999849889, Int.negSucc 5210568187, Int.negSucc 31126348912, Int.ofNat 533179541, Int.negSucc 6784547962, Int.ofNat 180187936, Int.negSucc 833055493
],
  [
    Int.negSucc 50720123979175185661, Int.ofNat 92178908882291274715, Int.negSucc 67668602063747227870, Int.ofNat 36254285372969572897, Int.negSucc 7696097425319273634, Int.negSucc 10799342962142270401, Int.ofNat 16963356441114205733, Int.negSucc 13356613494671129676,
    Int.ofNat 5220099082237319650, Int.ofNat 2327706702572131198, Int.negSucc 6307729517480604033, Int.ofNat 6378440419063826146, Int.negSucc 4013385538134899423, Int.ofNat 1153575669700942584, Int.ofNat 850046483898967548, Int.negSucc 1601556995369587255,
    Int.ofNat 1421740710886184826, Int.negSucc 870564542833182170, Int.ofNat 372976730163441805, Int.negSucc 91809816547210800, Int.negSucc 4199874782977100, Int.ofNat 10898021534643202, Int.ofNat 162931714381240, Int.negSucc 3423483374820157,
    Int.ofNat 782825633780999, Int.ofNat 1176135704875435, Int.negSucc 778369956277158, Int.negSucc 218832711966998, Int.ofNat 442032758167861, Int.negSucc 73913190182898, Int.negSucc 183635827832835, Int.ofNat 106097340117642,
    Int.ofNat 60457802688092, Int.negSucc 91894994634958, Int.ofNat 13594901515307, Int.ofNat 43626532737794, Int.negSucc 30637990544197, Int.negSucc 3305992212469, Int.ofNat 10133592123062, Int.ofNat 2905542585311,
    Int.negSucc 7098975625169, Int.negSucc 4347116839013, Int.ofNat 14029293801852, Int.negSucc 8016464364709, Int.negSucc 5559413062097, Int.ofNat 11613030800113, Int.negSucc 6596012988833, Int.negSucc 2465609615298,
    Int.ofNat 6434076599512, Int.negSucc 3564740010586, Int.negSucc 318482558378, Int.ofNat 1562094875584, Int.negSucc 1297580510797, Int.ofNat 984026788350, Int.negSucc 575130194654, Int.ofNat 31255073936,
    Int.ofNat 717492920913, Int.negSucc 1567957190436, Int.ofNat 1147967755076, Int.ofNat 842412843014, Int.negSucc 2003895434099, Int.ofNat 1002670521786, Int.ofNat 782657243710, Int.negSucc 1520537212313,
    Int.ofNat 827541616157, Int.ofNat 480200955227, Int.negSucc 1093186384630, Int.ofNat 567743389544, Int.ofNat 182151796857, Int.negSucc 253185025063, Int.ofNat 386765235677, Int.negSucc 207167704103,
    Int.negSucc 52850174957, Int.negSucc 39954192363, Int.negSucc 99110235835, Int.negSucc 673956761, Int.negSucc 31410468391, Int.ofNat 783714286, Int.negSucc 5026556046, Int.ofNat 129109129
],
  [
    Int.ofNat 37685662120756955373, Int.negSucc 67668602063747227870, Int.ofNat 47409012486853059838, Int.negSucc 21821855207769906751, Int.negSucc 732361302088481701, Int.ofNat 14257475993977192420, Int.negSucc 17162518023563817037, Int.ofNat 12057417383204603102,
    Int.negSucc 3750631115461103459, Int.negSucc 3272986103210506197, Int.ofNat 6597218311472989711, Int.negSucc 6214273863430450573, Int.ofNat 3685145919341322404, Int.negSucc 874557605316903664, Int.negSucc 995395730008223099, Int.ofNat 1628573164912358438,
    Int.negSucc 1386841768572561009, Int.ofNat 824283569926984769, Int.negSucc 340740469449075732, Int.ofNat 77112123233181788, Int.ofNat 7953580677830177, Int.negSucc 10714207011063518, Int.negSucc 650924975020342, Int.ofNat 3440221014539195,
    Int.negSucc 638639982063136, Int.negSucc 1221917244914065, Int.ofNat 737529695655855, Int.ofNat 252782775704215, Int.negSucc 438118563191557, Int.ofNat 57796528391646, Int.ofNat 188077283977376, Int.negSucc 100361386760450,
    Int.negSucc 64867811105231, Int.ofNat 90576970327280, Int.negSucc 10568571335494, Int.negSucc 44464588563157, Int.ofNat 29433334060359, Int.ofNat 4365523573102, Int.negSucc 10057992513188, Int.negSucc 3306778001512,
    Int.ofNat 7232231589497, Int.ofNat 4567939825915, Int.negSucc 14074409372718, Int.ofNat 7855077588946, Int.ofNat 5632936877013, Int.negSucc 11600571915439, Int.ofNat 6496470804659, Int.ofNat 2414602243717,
    Int.negSucc 6383146961107, Int.ofNat 3682144378211, Int.ofNat 219649570767, Int.negSucc 1548052540913, Int.ofNat 1553175558705, Int.negSucc 1124338450749, Int.ofNat 357772246499, Int.ofNat 167294502131,
    Int.negSucc 690314584167, Int.ofNat 1335050734182, Int.negSucc 1070014935352, Int.negSucc 558812703077, Int.ofNat 2021069696688, Int.negSucc 1265753638456, Int.negSucc 895119436125, Int.ofNat 1763055043582,
    Int.negSucc 640580688553, Int.negSucc 635852862004, Int.ofNat 892553426497, Int.negSucc 537051098325, Int.ofNat 43487050806, Int.ofNat 500514170915, Int.negSucc 296265257362, Int.ofNat 125930306197,
    Int.negSucc 103511657577, Int.negSucc 114633399242, Int.negSucc 9890322380, Int.negSucc 61350034260, Int.ofNat 1085538964, Int.negSucc 13226447713, Int.ofNat 351983500, Int.negSucc 1608595530
],
  [
    Int.negSucc 20906345043622945748, Int.ofNat 36254285372969572897, Int.negSucc 21821855207769906751, Int.ofNat 4160036180341878537, Int.ofNat 10343568175554275951, Int.negSucc 17371405650732404535, Int.ofNat 16230003570856675961, Int.negSucc 9524645806641782940,
    Int.ofNat 1387498210633542325, Int.ofNat 4627228797446374125, Int.negSucc 6895987069524592908, Int.ofNat 5848972711403522999, Int.negSucc 3123432828449308271, Int.ofNat 433492339031781737, Int.ofNat 1207636593931719277, Int.negSucc 1653749800511498976,
    Int.ofNat 1321204511513013117, Int.negSucc 747493801759830961, Int.ofNat 289957680530797029, Int.negSucc 55105179691747020, Int.negSucc 12982507807401630, Int.ofNat 10078544805800296, Int.ofNat 1449697898526941, Int.negSucc 3422415114563008,
    Int.ofNat 394314112159894, Int.ofNat 1286229279092954, Int.negSucc 664931493152675, Int.negSucc 305917768177918, Int.ofNat 428105169074106, Int.negSucc 30727269688489, Int.negSucc 194179688842974, Int.ofNat 89778301725215,
    Int.ofNat 72391450006075, Int.negSucc 88604131618610, Int.ofNat 5651280404104, Int.ofNat 45912355903271, Int.negSucc 27925206536627, Int.negSucc 5440658513742, Int.ofNat 9729786777029, Int.ofNat 3792220744423,
    Int.negSucc 6705239733798, Int.negSucc 5386465178633, Int.ofNat 14185824171520, Int.negSucc 7099843608907, Int.negSucc 6443760766842, Int.ofNat 11651410085786, Int.negSucc 5986657590609, Int.negSucc 3013678456395,
    Int.ofNat 6486890855116, Int.negSucc 3295238111326, Int.negSucc 527690435143, Int.ofNat 1614390012366, Int.negSucc 1281283815022, Int.ofNat 938917229399, Int.negSucc 527291937140, Int.negSucc 6857174451,
    Int.ofNat 759198500629, Int.negSucc 1581280009776, Int.ofNat 1082662119308, Int.ofNat 947195372914, Int.negSucc 2027460131945, Int.ofNat 907057763333, Int.ofNat 880360749582, Int.negSucc 1512456617152,
    Int.ofNat 752575744107, Int.ofNat 527374312614, Int.negSucc 1090192391791, Int.ofNat 542398124598, Int.ofNat 212668422423, Int.negSucc 263032918054, Int.ofNat 376062839542, Int.negSucc 201738025236,
    Int.negSucc 59532500108, Int.negSucc 37389224275, Int.negSucc 97670144890, Int.negSucc 381267125, Int.negSucc 30144058219, Int.ofNat 764660898, Int.negSucc 4728662400, Int.ofNat 121162947
],
  [
    Int.ofNat 5515522890844739561, Int.negSucc 7696097425319273634, Int.negSucc 732361302088481701, Int.ofNat 10343568175554275951, Int.negSucc 16880942675394194006, Int.ofNat 17789337231158632426, Int.negSucc 13239138101518506239, Int.ofNat 5696343657394688687,
    Int.ofNat 1556321861071955440, Int.negSucc 6034147863263217941, Int.ofNat 6963741485660134373, Int.negSucc 5185395434046282036, Int.ofNat 2331275826248387088, Int.ofNat 124919953694102693, Int.negSucc 1442661902767497538, Int.ofNat 1651286748428617207,
    Int.negSucc 1216918768806623256, Int.ofNat 642298835047770166, Int.negSucc 225342365771061742, Int.ofNat 29279461916624105, Int.ofNat 17731139352462274, Int.negSucc 8652463338788008, Int.negSucc 2491964964160793, Int.ofNat 3302562259795667,
    Int.negSucc 50059432856141, Int.negSucc 1349026717551573, Int.ofNat 553820420970754, Int.ofNat 374231293729414, Int.negSucc 408633866924832, Int.negSucc 6577767254947, Int.ofNat 200127841118746, Int.negSucc 74564179775058,
    Int.negSucc 81591164231215, Int.ofNat 84509682181646, Int.ofNat 1300530504671, Int.negSucc 47342573158077, Int.ofNat 25153916192274, Int.ofNat 7418631139075, Int.negSucc 9329080992807, Int.negSucc 4571010810037,
    Int.ofNat 6543830145268, Int.ofNat 6096554258012, Int.negSucc 14196793546309, Int.ofNat 6415804221153, Int.ofNat 6911431447105, Int.negSucc 11570098370356, Int.ofNat 5540051986691, Int.ofNat 3210786187062,
    Int.negSucc 6400744439540, Int.ofNat 3252680217583, Int.ofNat 514227258189, Int.negSucc 1592381563259, Int.ofNat 1514205975072, Int.negSucc 1081659665209, Int.ofNat 305229224063, Int.ofNat 237466707827,
    Int.negSucc 774658664631, Int.ofNat 1352075135165, Int.negSucc 939231725903, Int.negSucc 716954512463, Int.ofNat 2019062816209, Int.negSucc 1122746054119, Int.negSucc 1012192712600, Int.ofNat 1756970043321,
    Int.negSucc 544963613720, Int.negSucc 720903699045, Int.ofNat 893236327042, Int.negSucc 478714046942, Int.ofNat 7953328336, Int.ofNat 507618276007, Int.negSucc 293638333385, Int.ofNat 107524869310,
    Int.negSucc 96663790870, Int.negSucc 116200699712, Int.negSucc 8389999793, Int.negSucc 58648990793, Int.ofNat 1130772965, Int.negSucc 12236237486, Int.ofNat 327233578, Int.negSucc 1445950473
],
  [
    Int.ofNat 4662792610345248273, Int.negSucc 10799342962142270401, Int.ofNat 14257475993977192420, Int.negSucc 17371405650732404535, Int.ofNat 17789337231158632426, Int.negSucc 14457961991631854322, Int.ofNat 8168007855014046802, Int.negSucc 1070097256590090551,
    Int.negSucc 4477747549695410989, Int.ofNat 7030526408374453650, Int.negSucc 6556486097837818546, Int.ofNat 4164439744344705805, Int.negSucc 1353327699202513361, Int.negSucc 727719269896182762, Int.ofNat 1643741392427294852, Int.negSucc 1593551631455265834,
    Int.ofNat 1068957533167801357, Int.negSucc 514181706927934134, Int.ofNat 153731153168320126, Int.negSucc 3931810192057753, Int.negSucc 20568892858484053, Int.ofNat 6226524935967330, Int.ofNat 3623338916451246, Int.negSucc 2997735891727416,
    Int.negSucc 380950717397978, Int.ofNat 1382850055705258, Int.negSucc 399814876032523, Int.negSucc 448503588606894, Int.ofNat 373703874647769, Int.ofNat 53239862455452, Int.negSucc 203244543845656, Int.ofNat 53427462325220,
    Int.ofNat 92275682750663, Int.negSucc 78556653468806, Int.negSucc 9860749635862, Int.ofNat 48638457124711, Int.negSucc 21840628281388, Int.negSucc 9168550101318, Int.ofNat 8467719203438, Int.ofNat 5420211630380,
    Int.negSucc 5638483226993, Int.negSucc 7409940660738, Int.ofNat 14216228929915, Int.negSucc 5136287795566, Int.negSucc 8078842820615, Int.ofNat 11529509689304, Int.negSucc 4701363281268, Int.negSucc 4029916450117,
    Int.ofNat 6490382024326, Int.negSucc 2730750625797, Int.negSucc 915295377611, Int.ofNat 1692819715651, Int.negSucc 1241997515172, Int.ofNat 847673701021, Int.negSucc 429578872471, Int.negSucc 85394475447,
    Int.ofNat 838813388296, Int.negSucc 1592828996532, Int.ofNat 939970419472, Int.ofNat 1147757714752, Int.negSucc 2054512901388, Int.ofNat 708286908984, Int.ofNat 1066148884901, Int.negSucc 1482791277541,
    Int.ofNat 597708635209, Int.ofNat 615878924353, Int.negSucc 1075514231058, Int.ofNat 489545408257, Int.ofNat 270687970832, Int.negSucc 280516492646, Int.ofNat 353200359159, Int.negSucc 190640867911,
    Int.negSucc 71961698387, Int.negSucc 32552304216, Int.negSucc 94559241705, Int.ofNat 126507421, Int.negSucc 27701281729, Int.ofNat 722918592, Int.negSucc 4175314349, Int.ofNat 106311644
],
  [
    Int.negSucc 8368153134071170245, Int.ofNat 16963356441114205733, Int.negSucc 17162518023563817037, Int.ofNat 16230003570856675961, Int.negSucc 13239138101518506239, Int.ofNat 8168007855014046802, Int.negSucc 2082584155650369764, Int.negSucc 3336338774540638306,
    Int.ofNat 6619211651674795566, Int.negSucc 7189002612231222140, Int.ofNat 5530698153645260450, Int.negSucc 2820323434666597861, Int.ofNat 292876236981350185, Int.ofNat 1277638835090182775, Int.negSucc 1751887746181455778, Int.ofNat 1459692128675452708,
    Int.negSucc 879615667391832100, Int.ofNat 373114605636158039, Int.negSucc 83606283344429414, Int.negSucc 16588971248324363, Int.ofNat 20270723134468545, Int.negSucc 2892408154279603, Int.negSucc 4588387879545963, Int.ofNat 2432064513306705,
    Int.ofNat 862562639525666, Int.negSucc 1352799549278482, Int.ofNat 201637027833801, Int.ofNat 517475506818357, Int.negSucc 319036822092270, Int.negSucc 106051632512435, Int.ofNat 200159107763708, Int.negSucc 26899627098232,
    Int.negSucc 102213682324031, Int.ofNat 69034465153385, Int.ofNat 20005693827247, Int.negSucc 49053984393152, Int.ofNat 17125165188659, Int.ofNat 11514353772159, Int.negSucc 7409507080741, Int.negSucc 6379498301118,
    Int.ofNat 4940061108878, Int.ofNat 8517860618610, Int.negSucc 13926120586170, Int.ofNat 3823354017603, Int.ofNat 8805272070386, Int.negSucc 11194822865985, Int.ofNat 3848810015015, Int.ofNat 4401397389785,
    Int.negSucc 6265414666173, Int.ofNat 2496998850038, Int.ofNat 956584292334, Int.negSucc 1624411184589, Int.ofNat 1432941935204, Int.negSucc 1005016397030, Int.ofNat 218834022538, Int.ofNat 352775095170,
    Int.negSucc 909251032585, Int.ofNat 1360948558953, Int.negSucc 702974250792, Int.negSucc 970724285417, Int.ofNat 1982440249062, Int.negSucc 866954104423, Int.negSucc 1188892566352, Int.ofNat 1719792245727,
    Int.negSucc 381005004197, Int.negSucc 849613150297, Int.ofNat 883665606126, Int.negSucc 378251196055, Int.negSucc 48668870259, Int.ofNat 513597434582, Int.negSucc 287218645903, Int.ofNat 77583879342,
    Int.negSucc 85685418391, Int.negSucc 117748476652, Int.negSucc 6181971979, Int.negSucc 54191793461, Int.ofNat 1170010542, Int.negSucc 10708577267, Int.ofNat 287707492, Int.negSucc 1205659357
],
  [
    Int.ofNat 6867512788664936271, Int.negSucc 13356613494671129676, Int.ofNat 12057417383204603102, Int.negSucc 9524645806641782940, Int.ofNat 5696343657394688687, Int.negSucc 1070097256590090551, Int.negSucc 3336338774540638306, Int.ofNat 6388584863974336874,
    Int.negSucc 7367245427963348864, Int.ofNat 6304850743021430239, Int.negSucc 3935278591299043979, Int.ofNat 1307445971618936569, Int.ofNat 695653435675876956, Int.negSucc 1671456492894400900, Int.ofNat 1721764232535267681, Int.negSucc 1244642799939416363,
    Int.ofNat 661490962028065856, Int.negSucc 233237218440615539, Int.ofNat 23829960873492659, Int.ofNat 28871455011804759, Int.negSucc 16459923930270625, Int.negSucc 876078210893957, Int.ofNat 5075467825792966, Int.negSucc 1575748799795687,
    Int.negSucc 1327166733044275, Int.ofNat 1224227908899210, Int.ofNat 31787059989824, Int.negSucc 564208888590466, Int.ofNat 240090916219742, Int.ofNat 160659710011862, Int.negSucc 187414142762815, Int.negSucc 5096303498212,
    Int.ofNat 110263325047841, Int.negSucc 56334948714028, Int.negSucc 30699887791134, Int.ofNat 48144652215239, Int.negSucc 11745905253836, Int.negSucc 13147145604465, Int.ofNat 5642374139236, Int.ofNat 7320145198014,
    Int.negSucc 3403879389033, Int.negSucc 10170845299038, Int.ofNat 13545585129771, Int.negSucc 1964465564419, Int.negSucc 10126776032014, Int.ofNat 10868648081922, Int.negSucc 2667073682689, Int.negSucc 5321094068992,
    Int.ofNat 6252332206857, Int.negSucc 1846424222714, Int.negSucc 1409864581766, Int.ofNat 1748861791282, Int.negSucc 1170528885838, Int.ofNat 710227522229, Int.negSucc 278713151115, Int.negSucc 208458299642,
    Int.ofNat 946831973701, Int.negSucc 1571115651080, Int.ofNat 698762883847, Int.ofNat 1420850714737, Int.negSucc 2044135883289, Int.ofNat 396352533698, Int.ofNat 1316479176851, Int.negSucc 1405849604954,
    Int.ofNat 356826879332, Int.ofNat 732617749921, Int.negSucc 1032663144308, Int.ofNat 406052768581, Int.ofNat 349380497065, Int.negSucc 301259951398, Int.ofNat 315827768710, Int.negSucc 173609890938,
    Int.negSucc 88239394720, Int.negSucc 26017774374, Int.negSucc 89405997122, Int.ofNat 714666023, Int.negSucc 24268396240, Int.ofNat 654167705, Int.negSucc 3444320663, Int.ofNat 86569430
]
]

private def bx_HH_4_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 2855585570058255534, Int.ofNat 5220099082237319650, Int.negSucc 3750631115461103459, Int.ofNat 1387498210633542325, Int.ofNat 1556321861071955440, Int.negSucc 4477747549695410989, Int.ofNat 6619211651674795566, Int.negSucc 7367245427963348864,
    Int.ofNat 6545944295841002261, Int.negSucc 4519695072603429451, Int.ofNat 2032514813663514881, Int.ofNat 126633309771988188, Int.negSucc 1444816867318096672, Int.ofNat 1830160033399085473, Int.negSucc 1538480899703963510, Int.ofNat 964897935772091857,
    Int.negSucc 437125725486106739, Int.ofNat 110548311043098487, Int.ofNat 18324867442622924, Int.negSucc 31432613018131889, Int.ofNat 9859086506523994, Int.ofNat 4286055764408260, Int.negSucc 4811010339651059, Int.ofNat 483436604095370,
    Int.ofNat 1679222512895011, Int.negSucc 972292487228934, Int.negSucc 279865186874957, Int.ofNat 571480210285372, Int.negSucc 137819672441688, Int.negSucc 209242508818569, Int.ofNat 161482704611357, Int.ofNat 40317865633206,
    Int.negSucc 113422135964991, Int.ofNat 39133177581481, Int.ofNat 41516199900920, Int.negSucc 45263187885692, Int.ofNat 5207315612605, Int.ofNat 14804028251930, Int.negSucc 3639216669758, Int.negSucc 8003184831834,
    Int.ofNat 1879137771894, Int.ofNat 11411671634016, Int.negSucc 12558390630400, Int.negSucc 30286171524, Int.ofNat 10846903786850, Int.negSucc 10034424722756, Int.ofNat 1385153600745, Int.ofNat 5729819543547,
    Int.negSucc 5758691980258, Int.ofNat 1402399308806, Int.ofNat 1459924334293, Int.negSucc 1591561187108, Int.ofNat 1293125783600, Int.negSucc 887229413198, Int.ofNat 99745119703, Int.ofNat 508753565601,
    Int.negSucc 1079583201515, Int.ofNat 1330483933883, Int.negSucc 341874861814, Int.negSucc 1296152952705, Int.ofNat 1862915461274, Int.negSucc 481309753259, Int.negSucc 1392367001361, Int.ofNat 1613164212669,
    Int.negSucc 147110137258, Int.negSucc 999250537458, Int.ofNat 849029926287, Int.negSucc 233858576807, Int.negSucc 121480473786, Int.ofNat 510193534604, Int.negSucc 274453639857, Int.ofNat 37746271679,
    Int.negSucc 71336184837, Int.negSucc 117860342635, Int.negSucc 3653227617, Int.negSucc 48112284045, Int.ofNat 1164438328, Int.negSucc 8815479487, Int.ofNat 236769185, Int.negSucc 926574016
],
  [
    Int.negSucc 996058129398701782, Int.ofNat 2327706702572131198, Int.negSucc 3272986103210506197, Int.ofNat 4627228797446374125, Int.negSucc 6034147863263217941, Int.ofNat 7030526408374453650, Int.negSucc 7189002612231222140, Int.ofNat 6304850743021430239,
    Int.negSucc 4519695072603429451, Int.ofNat 2292913425530330346, Int.negSucc 218215885398709867, Int.negSucc 1221522523640417287, Int.ofNat 1831337918093941813, Int.negSucc 1729095897439549723, Int.ofNat 1227328748176985614, Int.negSucc 657253373689892752,
    Int.ofNat 234316149663569171, Int.negSucc 18907527650625109, Int.negSucc 39272672042609730, Int.ofNat 25306915670289420, Int.negSucc 2172456417254565, Int.negSucc 6464686533246358, Int.ofNat 3692697222042825, Int.ofNat 681723496742076,
    Int.negSucc 1812409763485711, Int.ofNat 597319844972820, Int.ofNat 506794043840380, Int.negSucc 522121328758386, Int.ofNat 17027282190044, Int.ofNat 243225882992012, Int.negSucc 120864709575675, Int.negSucc 76039488163077,
    Int.ofNat 109967153034910, Int.negSucc 18774140019261, Int.negSucc 50557856136351, Int.ofNat 39845478663624, Int.ofNat 1602364998968, Int.negSucc 15059909341192, Int.ofNat 840855595286, Int.ofNat 8452115339891,
    Int.ofNat 479091904136, Int.negSucc 12987924011681, Int.ofNat 11366164595382, Int.ofNat 2390007815534, Int.negSucc 11945710314056, Int.ofNat 9186559159947, Int.ofNat 74534015797, Int.negSucc 6537067784907,
    Int.ofNat 5531095501067, Int.negSucc 667874620338, Int.negSucc 1888898261112, Int.ofNat 1722697312742, Int.negSucc 1062170151390, Int.ofNat 530094591829, Int.negSucc 71900857960, Int.negSucc 379996964547,
    Int.ofNat 1064222026313, Int.negSucc 1467577638491, Int.ofNat 336468140869, Int.ofNat 1719805334817, Int.negSucc 1935490123363, Int.negSucc 30569756483, Int.ofNat 1586733882132, Int.negSucc 1247721749195,
    Int.ofNat 30275035566, Int.ofNat 855219603896, Int.negSucc 939888361199, Int.ofNat 290170929766, Int.ofNat 436916039584, Int.negSucc 318995970653, Int.ofNat 261833795804, Int.negSucc 150723417133,
    Int.negSucc 105529018533, Int.negSucc 18600463994, Int.negSucc 81865666463, Int.ofNat 1228550391, Int.negSucc 20131890497, Int.ofNat 557786495, Int.negSucc 2635202153, Int.ofNat 64690312
],
  [
    Int.ofNat 3096072469911910108, Int.negSucc 6307729517480604033, Int.ofNat 6597218311472989711, Int.negSucc 6895987069524592908, Int.ofNat 6963741485660134373, Int.negSucc 6556486097837818546, Int.ofNat 5530698153645260450, Int.negSucc 3935278591299043979,
    Int.ofNat 2032514813663514881, Int.negSucc 218215885398709867, Int.negSucc 1130477540590157989, Int.ofNat 1803540967175066836, Int.negSucc 1825496897667445999, Int.ofNat 1411999838841192720, Int.negSucc 849439277293469743, Int.ofNat 369090376664041991,
    Int.negSucc 78056187089018690, Int.negSucc 34292829860172695, Int.ofNat 40432089103080189, Int.negSucc 13858826669279442, Int.negSucc 4438134485067106, Int.ofNat 6799693038392856, Int.negSucc 1887478963746699, Int.negSucc 1670735694589708,
    Int.ofNat 1647571143481540, Int.negSucc 137379116591541, Int.negSucc 667364054704990, Int.ofNat 408224623068594, Int.ofNat 108184788478082, Int.negSucc 252036575228620, Int.ofNat 65703093264830, Int.ofNat 107333567681440,
    Int.negSucc 97316256799543, Int.negSucc 4646370374317, Int.ofNat 57033157787566, Int.negSucc 31850559593753, Int.negSucc 8519031388598, Int.ofNat 14618796234818, Int.ofNat 1929420754708, Int.negSucc 8086668760561,
    Int.negSucc 2944871082209, Int.ofNat 13801516858924, Int.negSucc 9263119524568, Int.negSucc 4909515803732, Int.ofNat 12237107470934, Int.negSucc 7630375856786, Int.negSucc 1691208192813, Int.ofNat 6774693019450,
    Int.negSucc 4658218261901, Int.ofNat 39543311671, Int.ofNat 1890227282248, Int.negSucc 1445667991275, Int.ofNat 1086713774212, Int.negSucc 719070476578, Int.negSucc 51936806359, Int.ofNat 694664583028,
    Int.negSucc 1254372952684, Int.ofNat 1215575425655, Int.ofNat 152719047836, Int.negSucc 1642722857418, Int.ofNat 1600359197579, Int.ofNat 38362640993, Int.negSucc 1569050355142, Int.ofNat 1390812948874,
    Int.ofNat 148615990520, Int.negSucc 1133580853933, Int.ofNat 771977834360, Int.negSucc 48914702075, Int.negSucc 202105504724, Int.ofNat 487356720198, Int.negSucc 252818597262, Int.negSucc 8820845630,
    Int.negSucc 54820815694, Int.negSucc 114942943065, Int.negSucc 1241590733, Int.negSucc 40704230929, Int.ofNat 1085005762, Int.negSucc 6770412018, Int.ofNat 179873472, Int.negSucc 650062900
],
  [
    Int.negSucc 3211425294412757314, Int.ofNat 6378440419063826146, Int.negSucc 6214273863430450573, Int.ofNat 5848972711403522999, Int.negSucc 5185395434046282036, Int.ofNat 4164439744344705805, Int.negSucc 2820323434666597861, Int.ofNat 1307445971618936569,
    Int.ofNat 126633309771988188, Int.negSucc 1221522523640417287, Int.ofNat 1803540967175066836, Int.negSucc 1853358302801588205, Int.ofNat 1505053644482380050, Int.negSucc 978282343305721834, Int.ofNat 482393418050449379, Int.negSucc 142997980220258717,
    Int.negSucc 17798354414065007, Int.ofNat 50791458344727173, Int.negSucc 27920448047669034, Int.ofNat 1691008518632949, Int.ofNat 8156803436581583, Int.negSucc 5250088665950926, Int.negSucc 157497656585613, Int.ofNat 2218701804232615,
    Int.negSucc 1173511189319808, Int.negSucc 328654234301791, Int.ofNat 716641636017355, Int.negSucc 234881016468359, Int.negSucc 218780288630389, Int.ofNat 228577022573650, Int.negSucc 1074661938988, Int.negSucc 128626375280617,
    Int.ofNat 74973422392486, Int.ofNat 27998409855620, Int.negSucc 58559088259714, Int.ofNat 21116281756148, Int.ofNat 14510519395794, Int.negSucc 12236003356515, Int.negSucc 5134266771918, Int.ofNat 7202296920169,
    Int.ofNat 5951138309007, Int.negSucc 14528960217134, Int.ofNat 6911156818559, Int.ofNat 7390060605186, Int.negSucc 12564087598841, Int.ofNat 6091377901337, Int.ofNat 3206070728022, Int.negSucc 7168346523011,
    Int.ofNat 4127939311947, Int.ofNat 668542837651, Int.negSucc 2185940521702, Int.ofNat 1565145644500, Int.negSucc 922439860102, Int.ofNat 315254859646, Int.ofNat 189901930855, Int.negSucc 598621718424,
    Int.ofNat 1157241819639, Int.negSucc 1220719392785, Int.negSucc 156341907935, Int.ofNat 1965168072062, Int.negSucc 1655309206961, Int.negSucc 550145092995, Int.ofNat 1804871028565, Int.negSucc 975076297503,
    Int.negSucc 364161496122, Int.ofNat 951121426025, Int.negSucc 775545004857, Int.ofNat 144785356768, Int.ofNat 515779484036, Int.negSucc 326345694209, Int.ofNat 190951286400, Int.negSucc 122836405644,
    Int.negSucc 120268198732, Int.negSucc 11260844136, Int.negSucc 71833408067, Int.ofNat 1538763257, Int.negSucc 15666914324, Int.ofNat 440236847, Int.negSucc 1850542010, Int.ofNat 43679039
],
  [
    Int.ofNat 2060275657560781350, Int.negSucc 4013385538134899423, Int.ofNat 3685145919341322404, Int.negSucc 3123432828449308271, Int.ofNat 2331275826248387088, Int.negSucc 1353327699202513361, Int.ofNat 292876236981350185, Int.ofNat 695653435675876956,
    Int.negSucc 1444816867318096672, Int.ofNat 1831337918093941813, Int.negSucc 1825496897667445999, Int.ofNat 1505053644482380050, Int.negSucc 1023343934796235159, Int.ofNat 546671954937251383, Int.negSucc 193144420583463008, Int.ofNat 2283076856731440,
    Int.ofNat 55174051924409109, Int.negSucc 40842419858387066, Int.ofNat 10426258653800386, Int.ofNat 7028003137391967, Int.negSucc 8255737936588238, Int.ofNat 2444582941971943, Int.ofNat 1846916271345071, Int.negSucc 2156655210245193,
    Int.ofNat 480032959153270, Int.ofNat 694288126556810, Int.negSucc 627690770236999, Int.ofNat 27126801915809, Int.ofNat 290257589530300, Int.negSucc 169458578897399, Int.negSucc 65271485948401, Int.ofNat 134318371799060,
    Int.negSucc 43476486908962, Int.negSucc 49157207258384, Int.ofNat 54806586931855, Int.negSucc 8885825759164, Int.negSucc 18710007395245, Int.ofNat 8778454401174, Int.ofNat 7556297150590, Int.negSucc 4960016045427,
    Int.negSucc 8920966794968, Int.ofNat 14059082800511, Int.negSucc 3522423594912, Int.negSucc 9891555073300, Int.ofNat 11912436794972, Int.negSucc 3775448265774, Int.negSucc 4862011859505, Int.ofNat 6990449496538,
    Int.negSucc 2862264450082, Int.negSucc 1377858283637, Int.ofNat 2087479899755, Int.negSucc 1173148240734, Int.ofNat 822313800493, Int.negSucc 488207086002, Int.negSucc 238096850040, Int.ofNat 888132560784,
    Int.negSucc 1376570710148, Int.ofNat 962076811561, Int.ofNat 756939084273, Int.negSucc 1922191336898, Int.ofNat 1139218450652, Int.ofNat 662329568711, Int.negSucc 1644441375297, Int.ofNat 1012092984246,
    Int.ofNat 479681224251, Int.negSucc 1203199601565, Int.ofNat 637588489484, Int.ofNat 163093796101, Int.negSucc 278317880617, Int.ofNat 435572514778, Int.negSucc 220838566202, Int.negSucc 57037948961,
    Int.negSucc 37774549353, Int.negSucc 107644549951, Int.ofNat 661053609, Int.negSucc 32466478514, Int.ofNat 926008518, Int.negSucc 4796644545, Int.ofNat 123948653, Int.negSucc 410720025
],
  [
    Int.negSucc 624333880428985177, Int.ofNat 1153575669700942584, Int.negSucc 874557605316903664, Int.ofNat 433492339031781737, Int.ofNat 124919953694102693, Int.negSucc 727719269896182762, Int.ofNat 1277638835090182775, Int.negSucc 1671456492894400900,
    Int.ofNat 1830160033399085473, Int.negSucc 1729095897439549723, Int.ofNat 1411999838841192720, Int.negSucc 978282343305721834, Int.ofNat 546671954937251383, Int.negSucc 211944330186239849, Int.ofNat 15774379695717999, Int.ofNat 55656797786038976,
    Int.negSucc 50142476950403887, Int.ofNat 19204780741944545, Int.ofNat 3993167282850321, Int.negSucc 10108147222665129, Int.ofNat 5406751319329569, Int.ofNat 522856595725250, Int.negSucc 2667263921431324, Int.ofNat 1505545293523849,
    Int.ofNat 251960479081193, Int.negSucc 860361624409121, Int.ofNat 408721024644585, Int.ofNat 173096032317107, Int.negSucc 303031166121764, Int.ofNat 81461543065221, Int.ofNat 120436118339595, Int.negSucc 120189601458898,
    Int.ofNat 6170080245944, Int.ofNat 63737709434099, Int.negSucc 44345659495284, Int.negSucc 4089407727428, Int.ofNat 20398612782573, Int.negSucc 3717201882189, Int.negSucc 9472731123477, Int.ofNat 2132369552304,
    Int.ofNat 11656867962789, Int.negSucc 12948898792728, Int.ofNat 68117426041, Int.ofNat 11697463504689, Int.negSucc 10896058469516, Int.ofNat 1618191593476, Int.ofNat 6014565796452, Int.negSucc 6657772716350,
    Int.ofNat 2035862366902, Int.ofNat 1880725127407, Int.negSucc 2136810111405, Int.ofNat 1267459503497, Int.negSucc 764376516703, Int.ofNat 75161882167, Int.ofNat 495755185697, Int.negSucc 847016015175,
    Int.ofNat 1173087016234, Int.negSucc 771559436065, Int.negSucc 753087042100, Int.ofNat 2042919807596, Int.negSucc 1138405025839, Int.negSucc 1097750304657, Int.ofNat 1872567173507, Int.negSucc 570481516636,
    Int.negSucc 779528855962, Int.ofNat 980273536530, Int.negSucc 527128023463, Int.negSucc 19257575189, Int.ofNat 563863963802, Int.negSucc 316349291702, Int.ofNat 106503778331, Int.negSucc 91896008430,
    Int.negSucc 128702632231, Int.negSucc 4942662827, Int.negSucc 59642369455, Int.ofNat 1581156042, Int.negSucc 11297993171, Int.ofNat 315240504, Int.negSucc 1175784391, Int.ofNat 26097319
],
  [
    Int.negSucc 399300269823021198, Int.ofNat 850046483898967548, Int.negSucc 995395730008223099, Int.ofNat 1207636593931719277, Int.negSucc 1442661902767497538, Int.ofNat 1643741392427294852, Int.negSucc 1751887746181455778, Int.ofNat 1721764232535267681,
    Int.negSucc 1538480899703963510, Int.ofNat 1227328748176985614, Int.negSucc 849439277293469743, Int.ofNat 482393418050449379, Int.negSucc 193144420583463008, Int.ofNat 15774379695717999, Int.ofNat 55342341105081615, Int.negSucc 54844865569907528,
    Int.ofNat 25556788076082383, Int.ofNat 555425731748505, Int.negSucc 10744189320639934, Int.ofNat 7995192214983032, Int.negSucc 1345585454634491, Int.negSucc 2553616968975276, Int.ofNat 2427595956407880, Int.negSucc 506658809955508,
    Int.negSucc 801499954727088, Int.ofNat 775803610249774, Int.negSucc 110961941873885, Int.negSucc 315568697342063, Int.ofNat 247713005234782, Int.ofNat 20371583102520, Int.negSucc 152653648575520, Int.ofNat 86400355824303,
    Int.ofNat 31243983141318, Int.negSucc 69057347156444, Int.ofNat 28872689193624, Int.ofNat 15162046801182, Int.negSucc 18575599728909, Int.negSucc 1716882646897, Int.ofNat 9557466325549, Int.ofNat 2083183649994,
    Int.negSucc 13822379007103, Int.ofNat 10384600923005, Int.ofNat 4106212354287, Int.negSucc 13206305925445, Int.ofNat 8934470093932, Int.ofNat 1109843188838, Int.negSucc 7200871338369, Int.ofNat 5889957058578,
    Int.negSucc 549754617398, Int.negSucc 2484893839107, Int.ofNat 1928030837538, Int.negSucc 823312226398, Int.ofNat 524239395160, Int.negSucc 179118177866, Int.negSucc 460102640141, Int.ofNat 1048229175275,
    Int.negSucc 1359054004283, Int.ofNat 522773956152, Int.ofNat 1387770638887, Int.negSucc 2007091909586, Int.ofNat 458739926330, Int.ofNat 1304012168572, Int.negSucc 1533885016518, Int.ofNat 464835073403,
    Int.ofNat 794678344426, Int.negSucc 1152719435066, Int.ofNat 440711149297, Int.ofNat 374778808556, Int.negSucc 335114826421, Int.ofNat 349403204471, Int.negSucc 179154385023, Int.negSucc 100103911458,
    Int.negSucc 22074639730, Int.negSucc 95346146991, Int.ofNat 1807129897, Int.negSucc 24086786625, Int.ofNat 709470334, Int.negSucc 3087700205, Int.ofNat 75758122, Int.negSucc 229291263
],
  [
    Int.ofNat 795230108223271976, Int.negSucc 1601556995369587255, Int.ofNat 1628573164912358438, Int.negSucc 1653749800511498976, Int.ofNat 1651286748428617207, Int.negSucc 1593551631455265834, Int.ofNat 1459692128675452708, Int.negSucc 1244642799939416363,
    Int.ofNat 964897935772091857, Int.negSucc 657253373689892752, Int.ofNat 369090376664041991, Int.negSucc 142997980220258717, Int.ofNat 2283076856731440, Int.ofNat 55656797786038976, Int.negSucc 54844865569907528, Int.ofNat 27856948292306360,
    Int.negSucc 1667222061454857, Int.negSucc 10690141820062069, Int.ofNat 9779652325366064, Int.negSucc 3182860163503224, Int.negSucc 1977415109441246, Int.ofNat 3038310869753498, Int.negSucc 1364654183873290, Int.negSucc 459991348036566,
    Int.ofNat 1000063557534275, Int.negSucc 473660337211327, Int.negSucc 178940987135634, Int.ofNat 359075634521601, Int.negSucc 135061025899472, Int.negSucc 111818910498372, Int.ofNat 151249545609761, Int.negSucc 37139058102907,
    Int.negSucc 61842664808132, Int.ofNat 62731705941138, Int.negSucc 9667085512731, Int.negSucc 23068723296442, Int.ofNat 13834584663875, Int.ofNat 6927742030308, Int.negSucc 8072706698306, Int.negSucc 6260395438904,
    Int.ofNat 14562364008343, Int.negSucc 6826940766887, Int.negSucc 7795518190108, Int.ofNat 13269454396666, Int.negSucc 6340920114971, Int.negSucc 3401692407683, Int.ofNat 7469383061156, Int.negSucc 4676589012231,
    Int.negSucc 406802478255, Int.ofNat 2588663828818, Int.negSucc 1671567259847, Int.ofNat 882104989903, Int.negSucc 590939657482, Int.negSucc 184852995082, Int.ofNat 813956351326, Int.negSucc 1075839998775,
    Int.ofNat 1041723211454, Int.negSucc 96900751777, Int.negSucc 1363744320036, Int.ofNat 1822471841905, Int.negSucc 365814074269, Int.negSucc 1555074062032, Int.ofNat 1683075571372, Int.negSucc 53022991982,
    Int.negSucc 1133368904690, Int.ofNat 904034448348, Int.negSucc 203113244513, Int.negSucc 181370465638, Int.ofNat 558639574726, Int.negSucc 284705144172, Int.ofNat 16602355145, Int.negSucc 60922537528,
    Int.negSucc 127777511362, Int.negSucc 362597419, Int.negSucc 46160868845, Int.ofNat 1376259590, Int.negSucc 7429740410, Int.ofNat 200020102, Int.negSucc 662736633, Int.ofNat 13408017
]
]

private def bx_HH_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 716264398428043163, Int.ofNat 1421740710886184826, Int.negSucc 1386841768572561009, Int.ofNat 1321204511513013117, Int.negSucc 1216918768806623256, Int.ofNat 1068957533167801357, Int.negSucc 879615667391832100, Int.ofNat 661490962028065856,
    Int.negSucc 437125725486106739, Int.ofNat 234316149663569171, Int.negSucc 78056187089018690, Int.negSucc 17798354414065007, Int.ofNat 55174051924409109, Int.negSucc 50142476950403887, Int.ofNat 25556788076082383, Int.negSucc 1667222061454857,
    Int.negSucc 10581108904263019, Int.ofNat 10655609014237554, Int.negSucc 4488121273507563, Int.negSucc 1286703128285897, Int.ofNat 3320292820308050, Int.negSucc 2115930593569593, Int.ofNat 42389898823745, Int.ofNat 1035548412701599,
    Int.negSucc 810043072961314, Int.ofNat 68400883447828, Int.ofNat 369462657202804, Int.negSucc 291190941099751, Int.negSucc 4551929597346, Int.ofNat 168463258021090, Int.negSucc 115313722377787, Int.negSucc 16708778248870,
    Int.ofNat 78058403786964, Int.negSucc 45341174749443, Int.negSucc 8980441352366, Int.ofNat 25234191162586, Int.negSucc 6077072509430, Int.negSucc 10598216982917, Int.ofNat 4351622587702, Int.ofNat 10788980075628,
    Int.negSucc 14034833505097, Int.ofNat 2204887923572, Int.ofNat 11283496341271, Int.negSucc 12698887992258, Int.ofNat 3251124592449, Int.ofNat 5713277580880, Int.negSucc 7616598492026, Int.ofNat 3376280822595,
    Int.ofNat 1720636895429, Int.negSucc 2872066731431, Int.ofNat 1416063185864, Int.negSucc 505480578644, Int.ofNat 216463053337, Int.ofNat 218493900098, Int.negSucc 707599030055, Int.ofNat 1110347409855,
    Int.negSucc 1096838134552, Int.negSucc 110243815292, Int.ofNat 1884160102770, Int.negSucc 1753380830153, Int.negSucc 385646549653, Int.ofNat 1807837491271, Int.negSucc 1170485564086, Int.negSucc 205746944706,
    Int.ofNat 1018988682003, Int.negSucc 938045051948, Int.ofNat 194028214300, Int.ofNat 545320484505, Int.negSucc 357909240804, Int.ofNat 231569026302, Int.negSucc 131200969314, Int.negSucc 130606700157,
    Int.negSucc 9457985541, Int.negSucc 78575604008, Int.ofNat 2159600912, Int.negSucc 16340560938, Int.ofNat 477317804, Int.negSucc 1769452716, Int.ofNat 39871183, Int.negSucc 110087411
],
  [
    Int.ofNat 442987784396514238, Int.negSucc 870564542833182170, Int.ofNat 824283569926984769, Int.negSucc 747493801759830961, Int.ofNat 642298835047770166, Int.negSucc 514181706927934134, Int.ofNat 373114605636158039, Int.negSucc 233237218440615539,
    Int.ofNat 110548311043098487, Int.negSucc 18907527650625109, Int.negSucc 34292829860172695, Int.ofNat 50791458344727173, Int.negSucc 40842419858387066, Int.ofNat 19204780741944545, Int.ofNat 555425731748505, Int.negSucc 10690141820062069,
    Int.ofNat 10655609014237554, Int.negSucc 4955565226409875, Int.negSucc 835736245765893, Int.ofNat 3392646441815187, Int.negSucc 2640797081668203, Int.ofNat 540861024813075, Int.ofNat 927330547960304, Int.negSucc 1052988197973999,
    Int.ofNat 355298538031761, Int.ofNat 281223330093708, Int.negSucc 400228263780298, Int.ofNat 137437360862252, Int.ofNat 127598516455293, Int.negSucc 172928865135856, Int.ofNat 52491126265782, Int.ofNat 62665910240190,
    Int.negSucc 76158863058419, Int.ofNat 20531053752371, Int.ofNat 23544851387046, Int.negSucc 21741468968242, Int.negSucc 2090930067459, Int.ofNat 11437448018257, Int.ofNat 932428905292, Int.negSucc 13803556912873,
    Int.ofNat 11128727147520, Int.ofNat 3053383075598, Int.negSucc 13473147110425, Int.ofNat 10280664908732, Int.ofNat 354412820715, Int.negSucc 7265771726608, Int.ofNat 6656514623491, Int.negSucc 1497955688842,
    Int.negSucc 2489584996264, Int.ofNat 2489211188960, Int.negSucc 914259690955, Int.ofNat 505759850287, Int.negSucc 368178279407, Int.negSucc 463815133465, Int.ofNat 1078209243106, Int.negSucc 1189073192810,
    Int.ofNat 692982861411, Int.ofNat 739870683260, Int.negSucc 1817023496550, Int.ofNat 1206931054806, Int.ofNat 583844144777, Int.negSucc 1760933475654, Int.ofNat 1163440878217, Int.ofNat 503033959405,
    Int.negSucc 1316443431500, Int.ofNat 700967256298, Int.ofNat 156490521899, Int.negSucc 313176425066, Int.ofNat 484815702208, Int.negSucc 232135110203, Int.negSucc 66180668045, Int.negSucc 33487498931,
    Int.negSucc 116215045551, Int.ofNat 2183722898, Int.negSucc 32704643317, Int.ofNat 1017372527, Int.negSucc 4362138679, Int.ofNat 109122103, Int.negSucc 322354006, Int.ofNat 5683640
],
  [
    Int.negSucc 192002310454703737, Int.ofNat 372976730163441805, Int.negSucc 340740469449075732, Int.ofNat 289957680530797029, Int.negSucc 225342365771061742, Int.ofNat 153731153168320126, Int.negSucc 83606283344429414, Int.ofNat 23829960873492659,
    Int.ofNat 18324867442622924, Int.negSucc 39272672042609730, Int.ofNat 40432089103080189, Int.negSucc 27920448047669034, Int.ofNat 10426258653800386, Int.ofNat 3993167282850321, Int.negSucc 10744189320639934, Int.ofNat 9779652325366064,
    Int.negSucc 4488121273507563, Int.negSucc 835736245765893, Int.ofNat 3396300857593885, Int.negSucc 2901757560409017, Int.ofNat 896275215856255, Int.ofNat 772553678034436, Int.negSucc 1189220864238994, Int.ofNat 612742144493546,
    Int.ofNat 135023426086645, Int.negSucc 445357341784372, Int.ofNat 275448754243775, Int.ofNat 41144439048584, Int.negSucc 192988566810484, Int.ofNat 124434787909997, Int.ofNat 18189983668639, Int.negSucc 87258772394400,
    Int.ofNat 55674261277810, Int.ofNat 6021344813372, Int.negSucc 30116702712673, Int.ofNat 12782525884683, Int.ofNat 9590749400861, Int.negSucc 9209106103545, Int.negSucc 6940405934119, Int.ofNat 15233520335061,
    Int.negSucc 6870634009997, Int.negSucc 7995889207771, Int.ofNat 14208824702301, Int.negSucc 7232178252039, Int.negSucc 3528180471205, Int.ofNat 8094071595262, Int.negSucc 5485014304156, Int.ofNat 68117130343,
    Int.ofNat 3132758497984, Int.negSucc 2325525298977, Int.ofNat 741689730715, Int.negSucc 323453441462, Int.negSucc 100513383658, Int.ofNat 682429520528, Int.negSucc 935921011701, Int.ofNat 991277437331,
    Int.negSucc 511265886459, Int.negSucc 858842202755, Int.ofNat 2021057108224, Int.negSucc 1061605408076, Int.negSucc 1226541499951, Int.ofNat 1969364449770, Int.negSucc 549720299634, Int.negSucc 874922075900,
    Int.ofNat 1071564713991, Int.negSucc 552816171828, Int.negSucc 67190612718, Int.ofNat 628626873538, Int.negSucc 337648912088, Int.ofNat 95816297398, Int.negSucc 82957978005, Int.negSucc 142586762377,
    Int.negSucc 1035613720, Int.negSucc 59127976091, Int.ofNat 1891655557, Int.negSucc 9916259887, Int.ofNat 274156524, Int.negSucc 877552204, Int.ofNat 17326902, Int.negSucc 43671672
],
  [
    Int.ofNat 48481761746759812, Int.negSucc 91809816547210800, Int.ofNat 77112123233181788, Int.negSucc 55105179691747020, Int.ofNat 29279461916624105, Int.negSucc 3931810192057753, Int.negSucc 16588971248324363, Int.ofNat 28871455011804759,
    Int.negSucc 31432613018131889, Int.ofNat 25306915670289420, Int.negSucc 13858826669279442, Int.ofNat 1691008518632949, Int.ofNat 7028003137391967, Int.negSucc 10108147222665129, Int.ofNat 7995192214983032, Int.negSucc 3182860163503224,
    Int.negSucc 1286703128285897, Int.ofNat 3392646441815187, Int.negSucc 2901757560409017, Int.ofNat 1024201097011117, Int.ofNat 666083032930904, Int.negSucc 1246707043839995, Int.ofNat 796575656881393, Int.negSucc 16623101197412,
    Int.negSucc 438276076676677, Int.ofNat 382329566366842, Int.negSucc 63419338588251, Int.negSucc 174854186507254, Int.ofNat 181142312151915, Int.negSucc 41852523459159, Int.negSucc 74525009916856, Int.ofNat 84430974658418,
    Int.negSucc 23688797129047, Int.negSucc 26264017515165, Int.ofNat 27124300189505, Int.negSucc 1320493595567, Int.negSucc 13086746061573, Int.ofNat 3395264341780, Int.ofNat 12510515113053, Int.negSucc 13771354486355,
    Int.ofNat 675492853245, Int.ofNat 12307779583436, Int.negSucc 13145842415111, Int.ofNat 2855872045404, Int.ofNat 6624242303703, Int.negSucc 8048505259789, Int.ofNat 3515923745914, Int.ofNat 1802467937509,
    Int.negSucc 3387200907259, Int.ofNat 1610859396902, Int.negSucc 193513822249, Int.ofNat 208511692272, Int.negSucc 19988023334, Int.negSucc 747538478838, Int.ofNat 1181158548707, Int.negSucc 1050095151822,
    Int.ofNat 98301548526, Int.ofNat 1539551628950, Int.negSucc 1879950008546, Int.ofNat 216138259092, Int.ofNat 1493135102131, Int.negSucc 1561215744413, Int.ofNat 337680273990, Int.ofNat 966258249013,
    Int.negSucc 1225851145980, Int.ofNat 385619627363, Int.ofNat 478702261545, Int.negSucc 385836863703, Int.ofNat 343777608524, Int.negSucc 165693996964, Int.negSucc 127484311988, Int.negSucc 12718448830,
    Int.negSucc 95350348980, Int.ofNat 2905515323, Int.negSucc 20734225861, Int.ofNat 629172759, Int.negSucc 2221392123, Int.ofNat 49084010, Int.negSucc 129920037, Int.ofNat 1862746
],
  [
    Int.ofNat 1409094386868738, Int.negSucc 4199874782977100, Int.ofNat 7953580677830177, Int.negSucc 12982507807401630, Int.ofNat 17731139352462274, Int.negSucc 20568892858484053, Int.ofNat 20270723134468545, Int.negSucc 16459923930270625,
    Int.ofNat 9859086506523994, Int.negSucc 2172456417254565, Int.negSucc 4438134485067106, Int.ofNat 8156803436581583, Int.negSucc 8255737936588238, Int.ofNat 5406751319329569, Int.negSucc 1345585454634491, Int.negSucc 1977415109441246,
    Int.ofNat 3320292820308050, Int.negSucc 2640797081668203, Int.ofNat 896275215856255, Int.ofNat 666083032930904, Int.negSucc 1261087517952301, Int.ofNat 890618433037260, Int.negSucc 126875641047672, Int.negSucc 407352765837034,
    Int.ofNat 450860954575013, Int.negSucc 160466220837168, Int.negSucc 131723988241141, Int.ofNat 213243378458332, Int.negSucc 102737438313562, Int.negSucc 43071388617819, Int.ofNat 98169532476439, Int.negSucc 56101093588969,
    Int.negSucc 10050890325255, Int.ofNat 35277370542235, Int.negSucc 16177674639957, Int.negSucc 9046327794474, Int.ofNat 12079621645572, Int.ofNat 3935433418560, Int.negSucc 15523715348187, Int.ofNat 9467740259770,
    Int.ofNat 5516954673154, Int.negSucc 14400898234571, Int.ofNat 9932961768430, Int.ofNat 1503440577204, Int.negSucc 8236888852993, Int.ofNat 6781670426418, Int.negSucc 1416134070489, Int.negSucc 2722507729450,
    Int.ofNat 3056913450660, Int.negSucc 1087156837442, Int.ofNat 208797602956, Int.negSucc 258806575199, Int.negSucc 449839407718, Int.ofNat 1113029235033, Int.negSucc 1042376137381, Int.ofNat 617199564541,
    Int.ofNat 367364271302, Int.negSucc 1518259388446, Int.ofNat 1587525142236, Int.ofNat 24642339430, Int.negSucc 1789370267728, Int.ofNat 1609468683628, Int.ofNat 224828182221, Int.negSucc 1346463297796,
    Int.ofNat 899187623188, Int.negSucc 54562098859, Int.negSucc 289276572267, Int.ofNat 590364658502, Int.negSucc 276138405205, Int.negSucc 33951477814, Int.negSucc 41436043511, Int.negSucc 133987532839,
    Int.ofNat 3087376820, Int.negSucc 39707341306, Int.ofNat 1307189223, Int.negSucc 5226342006, Int.ofNat 129134337, Int.negSucc 361474676, Int.ofNat 5824287, Int.negSucc 13426151
],
  [
    Int.negSucc 5460979850706958, Int.ofNat 10898021534643202, Int.negSucc 10714207011063518, Int.ofNat 10078544805800296, Int.negSucc 8652463338788008, Int.ofNat 6226524935967330, Int.negSucc 2892408154279603, Int.negSucc 876078210893957,
    Int.ofNat 4286055764408260, Int.negSucc 6464686533246358, Int.ofNat 6799693038392856, Int.negSucc 5250088665950926, Int.ofNat 2444582941971943, Int.ofNat 522856595725250, Int.negSucc 2553616968975276, Int.ofNat 3038310869753498,
    Int.negSucc 2115930593569593, Int.ofNat 540861024813075, Int.ofNat 772553678034436, Int.negSucc 1246707043839995, Int.ofNat 890618433037260, Int.negSucc 166505256311777, Int.negSucc 383398160277055, Int.ofNat 485756547170140,
    Int.negSucc 232537289176789, Int.negSucc 83738387886081, Int.ofNat 224049583946749, Int.negSucc 153382668042381, Int.negSucc 1939664331049, Int.ofNat 96704008120152, Int.negSucc 83211479897623, Int.ofNat 14611347044422,
    Int.ofNat 33422742952956, Int.negSucc 29977220130136, Int.ofNat 1051536462029, Int.ofNat 14826532853307, Int.negSucc 5874656498776, Int.negSucc 11525458357549, Int.ofNat 15422255555795, Int.negSucc 2981267295923,
    Int.negSucc 11258826393925, Int.ofNat 14461929386010, Int.negSucc 5572347742837, Int.negSucc 5595221266885, Int.ofNat 9023437689709, Int.negSucc 5017058689787, Int.negSucc 616327626202, Int.ofNat 3705892414594,
    Int.negSucc 2705804702256, Int.ofNat 448363132532, Int.ofNat 137826282647, Int.negSucc 49777331521, Int.ofNat 507641134447, Int.negSucc 971137244749, Int.ofNat 997517930007, Int.negSucc 537462275936,
    Int.negSucc 664362363254, Int.ofNat 1967678250330, Int.negSucc 1347914929968, Int.negSucc 928572049370, Int.ofNat 2021410550197, Int.negSucc 900822810003, Int.negSucc 615846171630, Int.ofNat 1180340611225,
    Int.negSucc 822132021312, Int.ofNat 19938336453, Int.ofNat 674134612261, Int.negSucc 381915022788, Int.ofNat 160155215489, Int.negSucc 97664326908, Int.negSucc 156066041995, Int.negSucc 176640286,
    Int.negSucc 69161406887, Int.ofNat 2417792694, Int.negSucc 11415036861, Int.ofNat 315024790, Int.negSucc 941163878, Int.ofNat 17055425, Int.negSucc 40676825, Int.ofNat 419402
],
  [
    Int.ofNat 26260432177, Int.ofNat 162931714381240, Int.negSucc 650924975020342, Int.ofNat 1449697898526941, Int.negSucc 2491964964160793, Int.ofNat 3623338916451246, Int.negSucc 4588387879545963, Int.ofNat 5075467825792966,
    Int.negSucc 4811010339651059, Int.ofNat 3692697222042825, Int.negSucc 1887478963746699, Int.negSucc 157497656585613, Int.ofNat 1846916271345071, Int.negSucc 2667263921431324, Int.ofNat 2427595956407880, Int.negSucc 1364654183873290,
    Int.ofNat 42389898823745, Int.ofNat 927330547960304, Int.negSucc 1189220864238994, Int.ofNat 796575656881393, Int.negSucc 126875641047672, Int.negSucc 383398160277055, Int.ofNat 495737898639612, Int.negSucc 269610231354182,
    Int.negSucc 47447113599180, Int.ofNat 223066752586603, Int.negSucc 187975137598153, Int.ofNat 37473963131155, Int.ofNat 84827568808337, Int.negSucc 101923392993614, Int.ofNat 40704669723428, Int.ofNat 22909186406584,
    Int.negSucc 39312137533559, Int.ofNat 14677511866191, Int.ofNat 11495231614522, Int.negSucc 13202043570957, Int.negSucc 3292373227426, Int.ofNat 16022869990074, Int.negSucc 10801925550973, Int.negSucc 4898996174694,
    Int.ofNat 14674632931169, Int.negSucc 11488311608404, Int.negSucc 95613558018, Int.ofNat 8631614858215, Int.negSucc 7960947623014, Int.ofNat 2283113278993, Int.ofNat 2566082738032, Int.negSucc 3656103869815,
    Int.ofNat 1631744389758, Int.ofNat 131542156087, Int.negSucc 421391946, Int.negSucc 106529871517, Int.negSucc 821927064983, Int.ofNat 1307131361576, Int.negSucc 873724760620, Int.negSucc 17336547430,
    Int.ofNat 1306791968653, Int.negSucc 1770094544603, Int.ofNat 538882792344, Int.ofNat 1223893781523, Int.negSucc 1779658033950, Int.ofNat 701560631851, Int.ofNat 929738373283, Int.negSucc 1415225247689,
    Int.ofNat 518430626779, Int.ofNat 428847121218, Int.negSucc 417139004753, Int.ofNat 429266638619, Int.negSucc 188355102065, Int.negSucc 130192730092, Int.negSucc 12189737525, Int.negSucc 108283344991,
    Int.ofNat 3844086440, Int.negSucc 23095371847, Int.ofNat 710457791, Int.negSucc 2293657571, Int.ofNat 46800697, Int.negSucc 115887298, Int.ofNat 1345357, Int.negSucc 2844125
],
  [
    Int.ofNat 1706634552500037, Int.negSucc 3423483374820157, Int.ofNat 3440221014539195, Int.negSucc 3422415114563008, Int.ofNat 3302562259795667, Int.negSucc 2997735891727416, Int.ofNat 2432064513306705, Int.negSucc 1575748799795687,
    Int.ofNat 483436604095370, Int.ofNat 681723496742076, Int.negSucc 1670735694589708, Int.ofNat 2218701804232615, Int.negSucc 2156655210245193, Int.ofNat 1505545293523849, Int.negSucc 506658809955508, Int.negSucc 459991348036566,
    Int.ofNat 1035548412701599, Int.negSucc 1052988197973999, Int.ofNat 612742144493546, Int.negSucc 16623101197412, Int.negSucc 407352765837034, Int.ofNat 485756547170140, Int.negSucc 269610231354182, Int.negSucc 33811725406096,
    Int.ofNat 219083279435597, Int.negSucc 207403049005177, Int.ofNat 67009531330600, Int.ofNat 68901018659203, Int.negSucc 111466158429082, Int.ofNat 63231463986772, Int.ofNat 8332411662522, Int.negSucc 42174774234729,
    Int.ofNat 27763466706435, Int.ofNat 3894359301918, Int.negSucc 16988175879655, Int.ofNat 5531466952653, Int.ofNat 11985012899631, Int.negSucc 15990597576955, Int.ofNat 3309596197245, Int.ofNat 11390124668361,
    Int.negSucc 14882949882465, Int.ofNat 6536431269860, Int.ofNat 4966661358725, Int.negSucc 9619345672232, Int.ofNat 5849186900098, Int.ofNat 129489486724, Int.negSucc 3456822784327, Int.ofNat 3268542549445,
    Int.negSucc 969800273717, Int.negSucc 284445993946, Int.ofNat 33074590501, Int.negSucc 404152327733, Int.ofNat 1105728579217, Int.negSucc 992638175013, Int.ofNat 457919893004, Int.ofNat 334744415772,
    Int.negSucc 1352945862144, Int.ofNat 1671292252456, Int.negSucc 212264185575, Int.negSucc 1793112696463, Int.ofNat 1829888395317, Int.ofNat 76336549981, Int.negSucc 1366963741790, Int.ofNat 1036709334668,
    Int.negSucc 188232144500, Int.negSucc 296716000372, Int.ofNat 674274451394, Int.negSucc 306791950264, Int.negSucc 20846344975, Int.negSucc 41495659953, Int.negSucc 149180235249, Int.ofNat 4791586857,
    Int.negSucc 43131748427, Int.ofNat 1473411457, Int.negSucc 5230743428, Int.ofNat 120352042, Int.negSucc 310756694, Int.ofNat 4068185, Int.negSucc 8792854, Int.ofNat 48640
]
]

private def bx_HH_4_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 415145388525226, Int.ofNat 782825633780999, Int.negSucc 638639982063136, Int.ofNat 394314112159894, Int.negSucc 50059432856141, Int.negSucc 380950717397978, Int.ofNat 862562639525666, Int.negSucc 1327166733044275,
    Int.ofNat 1679222512895011, Int.negSucc 1812409763485711, Int.ofNat 1647571143481540, Int.negSucc 1173511189319808, Int.ofNat 480032959153270, Int.ofNat 251960479081193, Int.negSucc 801499954727088, Int.ofNat 1000063557534275,
    Int.negSucc 810043072961314, Int.ofNat 355298538031761, Int.ofNat 135023426086645, Int.negSucc 438276076676677, Int.ofNat 450860954575013, Int.negSucc 232537289176789, Int.negSucc 47447113599180, Int.ofNat 219083279435597,
    Int.negSucc 213805465381632, Int.ofNat 83158904330006, Int.ofNat 56447691489568, Int.negSucc 114560883701167, Int.ofNat 80170434613126, Int.negSucc 6910733955444, Int.negSucc 40106779579723, Int.ofNat 37325775632713,
    Int.negSucc 6199947804093, Int.negSucc 16513026905932, Int.ofNat 12602686790019, Int.ofNat 5837480484002, Int.negSucc 17042581121343, Int.ofNat 10630043391293, Int.ofNat 5770616860666, Int.negSucc 15627933606318,
    Int.ofNat 11883759227031, Int.negSucc 353163838955, Int.negSucc 8942824740593, Int.ofNat 9103663403601, Int.negSucc 2864965608104, Int.negSucc 2473291670825, Int.ofNat 4135609269392, Int.negSucc 2439050300793,
    Int.negSucc 70729287283, Int.ofNat 602279337251, Int.negSucc 55486305487, Int.ofNat 377216044962, Int.negSucc 1082218882049, Int.ofNat 1026006837370, Int.negSucc 308358101582, Int.negSucc 774607681402,
    Int.ofNat 1855731258719, Int.negSucc 1309819482128, Int.negSucc 834932963261, Int.ofNat 2019987160515, Int.negSucc 1063035822812, Int.negSucc 503809846074, Int.ofNat 1286005696634, Int.negSucc 984894664552,
    Int.ofNat 39230896999, Int.ofNat 734041762842, Int.negSucc 420650320625, Int.ofNat 190643081656, Int.negSucc 98622533284, Int.negSucc 172970693516, Int.ofNat 3018929284, Int.negSucc 73929609823,
    Int.ofNat 2784113742, Int.negSucc 11153959313, Int.ofNat 289912297, Int.negSucc 784861639, Int.ofNat 11609529, Int.negSucc 25690307, Int.ofNat 160107, Int.negSucc 311377
],
  [
    Int.negSucc 579734710655869, Int.ofNat 1176135704875435, Int.negSucc 1221917244914065, Int.ofNat 1286229279092954, Int.negSucc 1349026717551573, Int.ofNat 1382850055705258, Int.negSucc 1352799549278482, Int.ofNat 1224227908899210,
    Int.negSucc 972292487228934, Int.ofNat 597319844972820, Int.negSucc 137379116591541, Int.negSucc 328654234301791, Int.ofNat 694288126556810, Int.negSucc 860361624409121, Int.ofNat 775803610249774, Int.negSucc 473660337211327,
    Int.ofNat 68400883447828, Int.ofNat 281223330093708, Int.negSucc 445357341784372, Int.ofNat 382329566366842, Int.negSucc 160466220837168, Int.negSucc 83738387886081, Int.ofNat 223066752586603, Int.negSucc 207403049005177,
    Int.ofNat 83158904330006, Int.ofNat 52039981591175, Int.negSucc 115501042236636, Int.ofNat 89987901435700, Int.negSucc 19194601504177, Int.negSucc 36308299483172, Int.ofNat 43721619333049, Int.negSucc 15924323827790,
    Int.negSucc 12615635197549, Int.ofNat 17569002643091, Int.negSucc 1211347133818, Int.negSucc 14796716757995, Int.ofNat 15180054837825, Int.negSucc 1192847534570, Int.negSucc 13274389274930, Int.ofNat 15152058432279,
    Int.negSucc 5718088022047, Int.negSucc 5654739833139, Int.ofNat 10370562640186, Int.negSucc 6227052202937, Int.negSucc 465515867770, Int.ofNat 3863129421390, Int.negSucc 3438957721702, Int.ofNat 1120624988589,
    Int.ofNat 550864545304, Int.negSucc 276980043679, Int.negSucc 74955789797, Int.negSucc 887320599056, Int.ofNat 1405170483405, Int.negSucc 642210651783, Int.negSucc 342353226450, Int.ofNat 1279074318449,
    Int.negSucc 1582322348169, Int.ofNat 538381001096, Int.ofNat 1165586838966, Int.negSucc 1885900300348, Int.ofNat 820369592681, Int.ofNat 1000549606813, Int.negSucc 1553190123136, Int.ofNat 561747506235,
    Int.ofNat 456369015772, Int.negSucc 466518296111, Int.ofNat 476674930963, Int.negSucc 191438713008, Int.negSucc 149180618566, Int.negSucc 6142107755, Int.negSucc 115223292268, Int.ofNat 4712212590,
    Int.negSucc 22206531590, Int.ofNat 653400023, Int.negSucc 1867792831, Int.ofNat 31295157, Int.negSucc 71018379, Int.ofNat 499534, Int.negSucc 983952, Int.ofNat 0
],
  [
    Int.ofNat 395591163536435, Int.negSucc 778369956277158, Int.ofNat 737529695655855, Int.negSucc 664931493152675, Int.ofNat 553820420970754, Int.negSucc 399814876032523, Int.ofNat 201637027833801, Int.ofNat 31787059989824,
    Int.negSucc 279865186874957, Int.ofNat 506794043840380, Int.negSucc 667364054704990, Int.ofNat 716641636017355, Int.negSucc 627690770236999, Int.ofNat 408721024644585, Int.negSucc 110961941873885, Int.negSucc 178940987135634,
    Int.ofNat 369462657202804, Int.negSucc 400228263780298, Int.ofNat 275448754243775, Int.negSucc 63419338588251, Int.negSucc 131723988241141, Int.ofNat 224049583946749, Int.negSucc 187975137598153, Int.ofNat 67009531330600,
    Int.ofNat 56447691489568, Int.negSucc 115501042236636, Int.ofNat 92936075955457, Int.negSucc 25388253393334, Int.negSucc 32594030493009, Int.ofNat 47327387455957, Int.negSucc 23120133200238, Int.negSucc 8107494150026,
    Int.ofNat 19966713501283, Int.negSucc 7873414736440, Int.negSucc 11195636299015, Int.ofNat 17545624749463, Int.negSucc 7595449716187, Int.negSucc 8595932360568, Int.ofNat 16523844470435, Int.negSucc 10784150751906,
    Int.negSucc 1120489688854, Int.ofNat 9456989003869, Int.negSucc 9283486865472, Int.ofNat 2803617759440, Int.ofNat 2868092132990, Int.negSucc 4125203811898, Int.ofNat 2645117729827, Int.negSucc 316804414087,
    Int.negSucc 798648574923, Int.ofNat 282983247914, Int.negSucc 360656583176, Int.ofNat 1102768139670, Int.negSucc 964377561245, Int.ofNat 201703200645, Int.ofNat 581125680933, Int.negSucc 1338230009456,
    Int.ofNat 1525064599186, Int.negSucc 104596154437, Int.negSucc 1879881800091, Int.ofNat 1873708666326, Int.ofNat 139651638504, Int.negSucc 1476580221410, Int.ofNat 1109069365756, Int.negSucc 187450561810,
    Int.negSucc 362435432042, Int.ofNat 741851730223, Int.negSucc 316453508843, Int.negSucc 42885108466, Int.negSucc 30498781353, Int.negSucc 160667314423, Int.ofNat 6895472264, Int.negSucc 41177229303,
    Int.ofNat 1374803823, Int.negSucc 4188637820, Int.ofNat 79741734, Int.negSucc 185936821, Int.ofNat 1479390, Int.negSucc 2951857, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 103791337584607, Int.negSucc 218832711966998, Int.ofNat 252782775704215, Int.negSucc 305917768177918, Int.ofNat 374231293729414, Int.negSucc 448503588606894, Int.ofNat 517475506818357, Int.negSucc 564208888590466,
    Int.ofNat 571480210285372, Int.negSucc 522121328758386, Int.ofNat 408224623068594, Int.negSucc 234881016468359, Int.ofNat 27126801915809, Int.ofNat 173096032317107, Int.negSucc 315568697342063, Int.ofNat 359075634521601,
    Int.negSucc 291190941099751, Int.ofNat 137437360862252, Int.ofNat 41144439048584, Int.negSucc 174854186507254, Int.ofNat 213243378458332, Int.negSucc 153382668042381, Int.ofNat 37473963131155, Int.ofNat 68901018659203,
    Int.negSucc 114560883701167, Int.ofNat 89987901435700, Int.negSucc 25388253393334, Int.negSucc 30892941810971, Int.ofNat 48327064998737, Int.negSucc 27814460531033, Int.negSucc 4321944725470, Int.ofNat 20213031470260,
    Int.negSucc 12425445674009, Int.negSucc 6983151745022, Int.ofNat 18226741884813, Int.negSucc 12122292439323, Int.negSucc 3699958630530, Int.ofNat 15755845677650, Int.negSucc 14771591332162, Int.ofNat 3389168992752,
    Int.ofNat 7438652819206, Int.negSucc 10831274628067, Int.ofNat 6251809012682, Int.ofNat 1120414168226, Int.negSucc 4559819523561, Int.ofNat 3734299766229, Int.negSucc 1286384149026, Int.negSucc 784437222549,
    Int.ofNat 875749528888, Int.negSucc 44576129691, Int.ofNat 351332353915, Int.negSucc 1195099921209, Int.ofNat 954638013893, Int.ofNat 115960750040, Int.negSucc 1083802549832, Int.ofNat 1725299988897,
    Int.negSucc 1009563772625, Int.negSucc 1014752444188, Int.ofNat 2052413137930, Int.negSucc 995936412153, Int.negSucc 631422258671, Int.ofNat 1413744047937, Int.negSucc 1012587362659, Int.negSucc 45540188094,
    Int.ofNat 833898071911, Int.negSucc 448125526831, Int.ofNat 167536176327, Int.negSucc 80471206817, Int.negSucc 194214991432, Int.ofNat 7948480564, Int.negSucc 70841260652, Int.ofNat 2690559358,
    Int.negSucc 8849540221, Int.ofNat 192145032, Int.negSucc 461438426, Int.ofNat 4164211, Int.negSucc 8418259, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 221647130199066, Int.ofNat 442032758167861, Int.negSucc 438118563191557, Int.ofNat 428105169074106, Int.negSucc 408633866924832, Int.ofNat 373703874647769, Int.negSucc 319036822092270, Int.ofNat 240090916219742,
    Int.negSucc 137819672441688, Int.ofNat 17027282190044, Int.ofNat 108184788478082, Int.negSucc 218780288630389, Int.ofNat 290257589530300, Int.negSucc 303031166121764, Int.ofNat 247713005234782, Int.negSucc 135061025899472,
    Int.negSucc 4551929597346, Int.ofNat 127598516455293, Int.negSucc 192988566810484, Int.ofNat 181142312151915, Int.negSucc 102737438313562, Int.negSucc 1939664331049, Int.ofNat 84827568808337, Int.negSucc 111466158429082,
    Int.ofNat 80170434613126, Int.negSucc 19194601504177, Int.negSucc 32594030493009, Int.ofNat 48327064998737, Int.negSucc 29625494973069, Int.negSucc 1690656080373, Int.ofNat 20104609600925, Int.negSucc 15165382072948,
    Int.negSucc 2980066086611, Int.ofNat 17205647811687, Int.negSucc 15276718615078, Int.ofNat 630741494769, Int.ofNat 13313153871543, Int.negSucc 16675231899597, Int.ofNat 7736995246955, Int.ofNat 4592172122117,
    Int.negSucc 10719289132908, Int.ofNat 8675408936158, Int.negSucc 1600258353569, Int.negSucc 3985079228433, Int.ofNat 4472067386309, Int.negSucc 2161142587177, Int.negSucc 7184415760, Int.ofNat 925272379608,
    Int.negSucc 382476710190, Int.negSucc 5981317887, Int.negSucc 981939430595, Int.ofNat 1422165253776, Int.negSucc 283634520404, Int.negSucc 836747652573, Int.ofNat 1385795300361, Int.negSucc 1301785518827,
    Int.ofNat 203967890377, Int.ofNat 1345813961089, Int.negSucc 1871122612764, Int.ofNat 645512806865, Int.ofNat 1224007845545, Int.negSucc 1645292644486, Int.ofNat 473574617807, Int.ofNat 603900338719,
    Int.negSucc 532276121822, Int.ofNat 465055250519, Int.negSucc 166049468838, Int.negSucc 188665429802, Int.ofNat 4609035695, Int.negSucc 112390637161, Int.ofNat 4867416942, Int.negSucc 17602913083,
    Int.ofNat 437898451, Int.negSucc 1086189211, Int.ofNat 11154137, Int.negSucc 22849561, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39685653609628, Int.negSucc 73913190182898, Int.ofNat 57796528391646, Int.negSucc 30727269688489, Int.negSucc 6577767254947, Int.ofNat 53239862455452, Int.negSucc 106051632512435, Int.ofNat 160659710011862,
    Int.negSucc 209242508818569, Int.ofNat 243225882992012, Int.negSucc 252036575228620, Int.ofNat 228577022573650, Int.negSucc 169458578897399, Int.ofNat 81461543065221, Int.ofNat 20371583102520, Int.negSucc 111818910498372,
    Int.ofNat 168463258021090, Int.negSucc 172928865135856, Int.ofNat 124434787909997, Int.negSucc 41852523459159, Int.negSucc 43071388617819, Int.ofNat 96704008120152, Int.negSucc 101923392993614, Int.ofNat 63231463986772,
    Int.negSucc 6910733955444, Int.negSucc 36308299483172, Int.ofNat 47327387455957, Int.negSucc 27814460531033, Int.negSucc 1690656080373, Int.ofNat 20200812850754, Int.negSucc 16898355651873, Int.negSucc 637643344289,
    Int.ofNat 15899205475046, Int.negSucc 17416675102509, Int.ofNat 4576819035586, Int.ofNat 10749605549973, Int.negSucc 17160160159482, Int.ofNat 11536049961745, Int.ofNat 899127420680, Int.negSucc 9861496715867,
    Int.ofNat 10296918589035, Int.negSucc 4603643851934, Int.negSucc 2188516430379, Int.ofNat 5074486743031, Int.negSucc 3399132570034, Int.ofNat 947209756052, Int.ofNat 592303222060, Int.negSucc 1008015610720,
    Int.ofNat 332518205349, Int.negSucc 387126255637, Int.ofNat 1151094434047, Int.negSucc 811716833260, Int.negSucc 261699704910, Int.ofNat 997923674218, Int.negSucc 1324933295297, Int.ofNat 1123642398360,
    Int.ofNat 314235967333, Int.negSucc 2034095147486, Int.ofNat 1714336718649, Int.ofNat 472939059586, Int.negSucc 1700464802635, Int.ofNat 1069282894221, Int.ofNat 3177210401, Int.negSucc 492584961262,
    Int.ofNat 773153345824, Int.negSucc 290366353238, Int.negSucc 109799869869, Int.negSucc 9151234773, Int.negSucc 162807723874, Int.ofNat 8053330925, Int.negSucc 32926171020, Int.ofNat 943706995,
    Int.negSucc 2426369827, Int.ofNat 28462282, Int.negSucc 59093694, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 91038466483679, Int.negSucc 183635827832835, Int.ofNat 188077283977376, Int.negSucc 194179688842974, Int.ofNat 200127841118746, Int.negSucc 203244543845656, Int.ofNat 200159107763708, Int.negSucc 187414142762815,
    Int.ofNat 161482704611357, Int.negSucc 120864709575675, Int.ofNat 65703093264830, Int.negSucc 1074661938988, Int.negSucc 65271485948401, Int.ofNat 120436118339595, Int.negSucc 152653648575520, Int.ofNat 151249545609761,
    Int.negSucc 115313722377787, Int.ofNat 52491126265782, Int.ofNat 18189983668639, Int.negSucc 74525009916856, Int.ofNat 98169532476439, Int.negSucc 83211479897623, Int.ofNat 40704669723428, Int.ofNat 8332411662522,
    Int.negSucc 40106779579723, Int.ofNat 43721619333049, Int.negSucc 23120133200238, Int.negSucc 4321944725470, Int.ofNat 20104609600925, Int.negSucc 16898355651873, Int.negSucc 39231387616, Int.ofNat 15516207368363,
    Int.negSucc 18186063617498, Int.ofNat 7255671849737, Int.ofNat 8747461941451, Int.negSucc 17379898409715, Int.ofNat 13946678536582, Int.negSucc 2520655147577, Int.negSucc 8592711428065, Int.ofNat 11580273247304,
    Int.negSucc 6907345806556, Int.negSucc 155752419036, Int.ofNat 5082260390573, Int.negSucc 4801541276108, Int.ofNat 1751816644891, Int.ofNat 411116034395, Int.negSucc 1239826494812, Int.ofNat 764979496957,
    Int.negSucc 7356058161, Int.ofNat 478482164403, Int.negSucc 1228201965617, Int.ofNat 618811723780, Int.ofNat 725588070305, Int.negSucc 1418516975615, Int.ofNat 1453310911474, Int.negSucc 437496271258,
    Int.negSucc 1431289053006, Int.ofNat 2058145922285, Int.negSucc 617605509227, Int.negSucc 1032948957834, Int.ofNat 1512240698952, Int.negSucc 835364474354, Int.negSucc 256976475886, Int.ofNat 958333797882,
    Int.negSucc 440645815061, Int.ofNat 71122277363, Int.negSucc 42485250118, Int.negSucc 211609127804, Int.ofNat 11946276949, Int.negSucc 57802738136, Int.ofNat 1922001314, Int.negSucc 5145247806,
    Int.ofNat 69258219, Int.negSucc 145764446, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 54117687420885, Int.ofNat 106097340117642, Int.negSucc 100361386760450, Int.ofNat 89778301725215, Int.negSucc 74564179775058, Int.ofNat 53427462325220, Int.negSucc 26899627098232, Int.negSucc 5096303498212,
    Int.ofNat 40317865633206, Int.negSucc 76039488163077, Int.ofNat 107333567681440, Int.negSucc 128626375280617, Int.ofNat 134318371799060, Int.negSucc 120189601458898, Int.ofNat 86400355824303, Int.negSucc 37139058102907,
    Int.negSucc 16708778248870, Int.ofNat 62665910240190, Int.negSucc 87258772394400, Int.ofNat 84430974658418, Int.negSucc 56101093588969, Int.ofNat 14611347044422, Int.ofNat 22909186406584, Int.negSucc 42174774234729,
    Int.ofNat 37325775632713, Int.negSucc 15924323827790, Int.negSucc 8107494150026, Int.ofNat 20213031470260, Int.negSucc 15165382072948, Int.negSucc 637643344289, Int.ofNat 15516207368363, Int.negSucc 18199093889335,
    Int.ofNat 8154953426334, Int.ofNat 7068348132899, Int.negSucc 17160448840402, Int.ofNat 15206076917228, Int.negSucc 4777457441033, Int.negSucc 6739131090671, Int.ofNat 12031439311377, Int.negSucc 8565061622398,
    Int.ofNat 1494899339279, Int.ofNat 4169238731331, Int.negSucc 5506937042573, Int.ofNat 2750921339067, Int.ofNat 154951959853, Int.negSucc 1047219003750, Int.ofNat 823083741122, Int.negSucc 221332353283,
    Int.ofNat 153457372503, Int.negSucc 1134582933671, Int.ofNat 1235292169673, Int.ofNat 337571423164, Int.negSucc 1437081646869, Int.ofNat 1409842263559, Int.negSucc 779921792876, Int.negSucc 449775764084,
    Int.ofNat 1651187142445, Int.negSucc 1605840650760, Int.ofNat 115494539277, Int.ofNat 1555911707814, Int.negSucc 1601672560895, Int.ofNat 199176086923, Int.ofNat 871095729226, Int.negSucc 580046551345,
    Int.ofNat 357272945580, Int.negSucc 106599938649, Int.negSucc 238314144946, Int.ofNat 15221090779, Int.negSucc 94951963726, Int.ofNat 3694950214, Int.negSucc 10358675165, Int.ofNat 160857800,
    Int.negSucc 343251760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 29340275322106, Int.ofNat 60457802688092, Int.negSucc 64867811105231, Int.ofNat 72391450006075, Int.negSucc 81591164231215, Int.ofNat 92275682750663, Int.negSucc 102213682324031, Int.ofNat 110263325047841,
    Int.negSucc 113422135964991, Int.ofNat 109967153034910, Int.negSucc 97316256799543, Int.ofNat 74973422392486, Int.negSucc 43476486908962, Int.ofNat 6170080245944, Int.ofNat 31243983141318, Int.negSucc 61842664808132,
    Int.ofNat 78058403786964, Int.negSucc 76158863058419, Int.ofNat 55674261277810, Int.negSucc 23688797129047, Int.negSucc 10050890325255, Int.ofNat 33422742952956, Int.negSucc 39312137533559, Int.ofNat 27763466706435,
    Int.negSucc 6199947804093, Int.negSucc 12615635197549, Int.ofNat 19966713501283, Int.negSucc 12425445674009, Int.negSucc 2980066086611, Int.ofNat 15899205475046, Int.negSucc 18186063617498, Int.ofNat 8154953426334,
    Int.ofNat 6291770841542, Int.negSucc 16525463612954, Int.ofNat 16167155833045, Int.negSucc 6412106027417, Int.negSucc 4950583914665, Int.ofNat 11562474563901, Int.negSucc 10082286335527, Int.ofNat 3205074807944,
    Int.ofNat 2961736967584, Int.negSucc 5449823829705, Int.ofNat 4035407077235, Int.negSucc 719714320870, Int.negSucc 924145869366, Int.ofNat 871384594824, Int.negSucc 683250708628, Int.ofNat 323311041059,
    Int.negSucc 597163724661, Int.ofNat 1162908260572, Int.negSucc 315466264379, Int.negSucc 1005572360784, Int.ofNat 1364826455925, Int.negSucc 1034140457242, Int.ofNat 385752414123, Int.ofNat 932765128650,
    Int.negSucc 2071253543845, Int.ofNat 1222944681965, Int.ofNat 1072296613458, Int.negSucc 1935189298603, Int.ofNat 811260628158, Int.ofNat 421288263248, Int.negSucc 646587795021, Int.ofNat 705500364660,
    Int.negSucc 211320112036, Int.negSucc 212926950426, Int.ofNat 14733718249, Int.negSucc 145277372314, Int.ofNat 6691712868, Int.negSucc 19797057768, Int.ofNat 356903245, Int.negSucc 772316460,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45998529120803, Int.negSucc 91894994634958, Int.ofNat 90576970327280, Int.negSucc 88604131618610, Int.ofNat 84509682181646, Int.negSucc 78556653468806, Int.ofNat 69034465153385, Int.negSucc 56334948714028,
    Int.ofNat 39133177581481, Int.negSucc 18774140019261, Int.negSucc 4646370374317, Int.ofNat 27998409855620, Int.negSucc 49157207258384, Int.ofNat 63737709434099, Int.negSucc 69057347156444, Int.ofNat 62731705941138,
    Int.negSucc 45341174749443, Int.ofNat 20531053752371, Int.ofNat 6021344813372, Int.negSucc 26264017515165, Int.ofNat 35277370542235, Int.negSucc 29977220130136, Int.ofNat 14677511866191, Int.ofNat 3894359301918,
    Int.negSucc 16513026905932, Int.ofNat 17569002643091, Int.negSucc 7873414736440, Int.negSucc 6983151745022, Int.ofNat 17205647811687, Int.negSucc 17416675102509, Int.ofNat 7255671849737, Int.ofNat 7068348132899,
    Int.negSucc 16525463612954, Int.ofNat 16644479033751, Int.negSucc 7641994642250, Int.negSucc 4101570852106, Int.ofNat 11199947529028, Int.negSucc 11177360211417, Int.ofNat 4993628990571, Int.ofNat 2137726728873,
    Int.negSucc 5429019570841, Int.ofNat 5007225158376, Int.negSucc 1903044083460, Int.negSucc 939908760729, Int.ofNat 1312114807632, Int.negSucc 875915778336, Int.ofNat 441815181981, Int.negSucc 162719938667,
    Int.ofNat 713188852179, Int.negSucc 950617245323, Int.negSucc 152535427994, Int.ofNat 1391872737865, Int.negSucc 1454662013920, Int.ofNat 818703219452, Int.ofNat 385651887652, Int.negSucc 1879306503266,
    Int.ofNat 1817004030054, Int.ofNat 158959437550, Int.negSucc 1626924208622, Int.ofNat 1414332868329, Int.negSucc 344884527908, Int.negSucc 565596856384, Int.ofNat 1017785846083, Int.negSucc 358958204432,
    Int.negSucc 101940711962, Int.ofNat 4688100875, Int.negSucc 205514349498, Int.ofNat 11380132985, Int.negSucc 35902403939, Int.ofNat 757067490, Int.negSucc 1661650567, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7277249305581, Int.ofNat 13594901515307, Int.negSucc 10568571335494, Int.ofNat 5651280404104, Int.ofNat 1300530504671, Int.negSucc 9860749635862, Int.ofNat 20005693827247, Int.negSucc 30699887791134,
    Int.ofNat 41516199900920, Int.negSucc 50557856136351, Int.ofNat 57033157787566, Int.negSucc 58559088259714, Int.ofNat 54806586931855, Int.negSucc 44345659495284, Int.ofNat 28872689193624, Int.negSucc 9667085512731,
    Int.negSucc 8980441352366, Int.ofNat 23544851387046, Int.negSucc 30116702712673, Int.ofNat 27124300189505, Int.negSucc 16177674639957, Int.ofNat 1051536462029, Int.ofNat 11495231614522, Int.negSucc 16988175879655,
    Int.ofNat 12602686790019, Int.negSucc 1211347133818, Int.negSucc 11195636299015, Int.ofNat 18226741884813, Int.negSucc 15276718615078, Int.ofNat 4576819035586, Int.ofNat 8747461941451, Int.negSucc 17160448840402,
    Int.ofNat 16167155833045, Int.negSucc 7641994642250, Int.negSucc 3968716114993, Int.ofNat 11353153734073, Int.negSucc 11436724160699, Int.ofNat 6027109380953, Int.ofNat 1480815481040, Int.negSucc 5614089359404,
    Int.ofNat 5329073171925, Int.negSucc 2611843559374, Int.negSucc 637341002061, Int.ofNat 1747733200200, Int.negSucc 876151132572, Int.ofNat 233164869347, Int.negSucc 171610214952, Int.ofNat 513850000985,
    Int.negSucc 1138843122987, Int.ofNat 579869459639, Int.ofNat 1230577124525, Int.negSucc 1848124857560, Int.ofNat 1001084261548, Int.ofNat 111715368265, Int.negSucc 1263031305315, Int.ofNat 1791576414091,
    Int.negSucc 870132543006, Int.negSucc 770908508847, Int.ofNat 1786560806832, Int.negSucc 1218116256847, Int.negSucc 277700720433, Int.ofNat 1158470596719, Int.negSucc 536602706079, Int.ofNat 118976929493,
    Int.negSucc 23814985861, Int.negSucc 265510489483, Int.ofNat 18079734304, Int.negSucc 61737160323, Int.ofNat 1536401672, Int.negSucc 3421045286, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21600395823585, Int.ofNat 43626532737794, Int.negSucc 44464588563157, Int.ofNat 45912355903271, Int.negSucc 47342573158077, Int.ofNat 48638457124711, Int.negSucc 49053984393152, Int.ofNat 48144652215239,
    Int.negSucc 45263187885692, Int.ofNat 39845478663624, Int.negSucc 31850559593753, Int.ofNat 21116281756148, Int.negSucc 8885825759164, Int.negSucc 4089407727428, Int.ofNat 15162046801182, Int.negSucc 23068723296442,
    Int.ofNat 25234191162586, Int.negSucc 21741468968242, Int.ofNat 12782525884683, Int.negSucc 1320493595567, Int.negSucc 9046327794474, Int.ofNat 14826532853307, Int.negSucc 13202043570957, Int.ofNat 5531466952653,
    Int.ofNat 5837480484002, Int.negSucc 14796716757995, Int.ofNat 17545624749463, Int.negSucc 12122292439323, Int.ofNat 630741494769, Int.ofNat 10749605549973, Int.negSucc 17379898409715, Int.ofNat 15206076917228,
    Int.negSucc 6412106027417, Int.negSucc 4101570852106, Int.ofNat 11353153734073, Int.negSucc 11356207239364, Int.ofNat 6169794528859, Int.ofNat 692811351262, Int.negSucc 5422180408696, Int.ofNat 5492618049131,
    Int.negSucc 2877110640816, Int.ofNat 59467062875, Int.ofNat 1626137102862, Int.negSucc 1128735375551, Int.ofNat 141766551973, Int.negSucc 343595973913, Int.ofNat 649278105365, Int.negSucc 862420340225,
    Int.ofNat 759952635392, Int.ofNat 693470273358, Int.negSucc 1803571563690, Int.ofNat 1238877495880, Int.negSucc 173228020111, Int.negSucc 633748276271, Int.ofNat 1443342175765, Int.negSucc 1636423632021,
    Int.ofNat 261209612555, Int.ofNat 1743653716402, Int.negSucc 1889080474691, Int.ofNat 224758428887, Int.ofNat 1001848022446, Int.negSucc 709902881170, Int.ofNat 447740931798, Int.negSucc 82215625267,
    Int.negSucc 306199653293, Int.ofNat 26602262193, Int.negSucc 100540210234, Int.ofNat 2985008963, Int.negSucc 6744346421, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15368507654488, Int.negSucc 30637990544197, Int.ofNat 29433334060359, Int.negSucc 27925206536627, Int.ofNat 25153916192274, Int.negSucc 21840628281388, Int.ofNat 17125165188659, Int.negSucc 11745905253836,
    Int.ofNat 5207315612605, Int.ofNat 1602364998968, Int.negSucc 8519031388598, Int.ofNat 14510519395794, Int.negSucc 18710007395245, Int.ofNat 20398612782573, Int.negSucc 18575599728909, Int.ofNat 13834584663875,
    Int.negSucc 6077072509430, Int.negSucc 2090930067459, Int.ofNat 9590749400861, Int.negSucc 13086746061573, Int.ofNat 12079621645572, Int.negSucc 5874656498776, Int.negSucc 3292373227426, Int.ofNat 11985012899631,
    Int.negSucc 17042581121343, Int.ofNat 15180054837825, Int.negSucc 7595449716187, Int.negSucc 3699958630530, Int.ofNat 13313153871543, Int.negSucc 17160160159482, Int.ofNat 13946678536582, Int.negSucc 4777457441033,
    Int.negSucc 4950583914665, Int.ofNat 11199947529028, Int.negSucc 11436724160699, Int.ofNat 6169794528859, Int.ofNat 277599469076, Int.negSucc 4938272316734, Int.ofNat 5901690071182, Int.negSucc 3330052388229,
    Int.ofNat 575066058950, Int.ofNat 1232392319375, Int.negSucc 1627509700750, Int.ofNat 539524612267, Int.negSucc 251608426723, Int.ofNat 627896077541, Int.negSucc 566367884972, Int.ofNat 596267204196,
    Int.negSucc 4339550582, Int.negSucc 1251219253991, Int.ofNat 1612362180290, Int.negSucc 729261641378, Int.negSucc 259336931246, Int.ofNat 1179261724033, Int.negSucc 1912913480338, Int.ofNat 1039310237503,
    Int.ofNat 1242415799757, Int.negSucc 2091262071191, Int.ofNat 869986064367, Int.ofNat 496841326200, Int.negSucc 822919817967, Int.ofNat 840540298806, Int.negSucc 182263126134, Int.negSucc 299878951113,
    Int.ofNat 35694796343, Int.negSucc 154770789374, Int.ofNat 5555433348, Int.negSucc 12739321017, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1631794453210, Int.negSucc 3305992212469, Int.ofNat 4365523573102, Int.negSucc 5440658513742, Int.ofNat 7418631139075, Int.negSucc 9168550101318, Int.ofNat 11514353772159, Int.negSucc 13147145604465,
    Int.ofNat 14804028251930, Int.negSucc 15059909341192, Int.ofNat 14618796234818, Int.negSucc 12236003356515, Int.ofNat 8778454401174, Int.negSucc 3717201882189, Int.negSucc 1716882646897, Int.ofNat 6927742030308,
    Int.negSucc 10598216982917, Int.ofNat 11437448018257, Int.negSucc 9209106103545, Int.ofNat 3395264341780, Int.ofNat 3935433418560, Int.negSucc 11525458357549, Int.ofNat 16022869990074, Int.negSucc 15990597576955,
    Int.ofNat 10630043391293, Int.negSucc 1192847534570, Int.negSucc 8595932360568, Int.ofNat 15755845677650, Int.negSucc 16675231899597, Int.ofNat 11536049961745, Int.negSucc 2520655147577, Int.negSucc 6739131090671,
    Int.ofNat 11562474563901, Int.negSucc 11177360211417, Int.ofNat 6027109380953, Int.ofNat 692811351262, Int.negSucc 4938272316734, Int.ofNat 6164899504663, Int.negSucc 3898603634323, Int.ofNat 575734345532,
    Int.ofNat 1229089596028, Int.negSucc 1874501896862, Int.ofNat 1032250496770, Int.ofNat 23181970145, Int.ofNat 214070478106, Int.negSucc 595403540512, Int.ofNat 624525074051, Int.negSucc 431930552181,
    Int.negSucc 625662208248, Int.ofNat 1881251136857, Int.negSucc 1427762082609, Int.negSucc 82321876969, Int.ofNat 1148057386711, Int.negSucc 1756932347353, Int.ofNat 1350041184745, Int.ofNat 428882805860,
    Int.negSucc 1751301157320, Int.ofNat 1508434936155, Int.negSucc 282671469413, Int.negSucc 808201092537, Int.ofNat 1208067406010, Int.negSucc 331810407301, Int.negSucc 214437987510, Int.ofNat 42331759005,
    Int.negSucc 224576312315, Int.ofNat 9909691919, Int.negSucc 23068500221, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5110726977617, Int.ofNat 10133592123062, Int.negSucc 10057992513188, Int.ofNat 9729786777029, Int.negSucc 9329080992807, Int.ofNat 8467719203438, Int.negSucc 7409507080741, Int.ofNat 5642374139236,
    Int.negSucc 3639216669758, Int.ofNat 840855595286, Int.ofNat 1929420754708, Int.negSucc 5134266771918, Int.ofNat 7556297150590, Int.negSucc 9472731123477, Int.ofNat 9557466325549, Int.negSucc 8072706698306,
    Int.ofNat 4351622587702, Int.ofNat 932428905292, Int.negSucc 6940405934119, Int.ofNat 12510515113053, Int.negSucc 15523715348187, Int.ofNat 15422255555795, Int.negSucc 10801925550973, Int.ofNat 3309596197245,
    Int.ofNat 5770616860666, Int.negSucc 13274389274930, Int.ofNat 16523844470435, Int.negSucc 14771591332162, Int.ofNat 7736995246955, Int.ofNat 899127420680, Int.negSucc 8592711428065, Int.ofNat 12031439311377,
    Int.negSucc 10082286335527, Int.ofNat 4993628990571, Int.ofNat 1480815481040, Int.negSucc 5422180408696, Int.ofNat 5901690071182, Int.negSucc 3898603634323, Int.ofNat 459608205713, Int.ofNat 1534682214924,
    Int.negSucc 1691402465265, Int.ofNat 1054757034678, Int.ofNat 44259420184, Int.negSucc 164490752628, Int.negSucc 771782606140, Int.ofNat 965380967541, Int.negSucc 434878742184, Int.negSucc 387922783997,
    Int.ofNat 1778738001385, Int.negSucc 1856886506059, Int.ofNat 159318150058, Int.ofNat 1139470130481, Int.negSucc 1450886689019, Int.ofNat 1320269281151, Int.negSucc 415225319803, Int.negSucc 1047047338068,
    Int.ofNat 1955691314417, Int.negSucc 1137941045708, Int.negSucc 607867953936, Int.ofNat 1431711468415, Int.negSucc 529145562072, Int.negSucc 22290841525, Int.ofNat 41015263435, Int.negSucc 305833205364,
    Int.ofNat 16950788809, Int.negSucc 40066342490, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1432458645009, Int.ofNat 2905542585311, Int.negSucc 3306778001512, Int.ofNat 3792220744423, Int.negSucc 4571010810037, Int.ofNat 5420211630380, Int.negSucc 6379498301118, Int.ofNat 7320145198014,
    Int.negSucc 8003184831834, Int.ofNat 8452115339891, Int.negSucc 8086668760561, Int.ofNat 7202296920169, Int.negSucc 4960016045427, Int.ofNat 2132369552304, Int.ofNat 2083183649994, Int.negSucc 6260395438904,
    Int.ofNat 10788980075628, Int.negSucc 13803556912873, Int.ofNat 15233520335061, Int.negSucc 13771354486355, Int.ofNat 9467740259770, Int.negSucc 2981267295923, Int.negSucc 4898996174694, Int.ofNat 11390124668361,
    Int.negSucc 15627933606318, Int.ofNat 15152058432279, Int.negSucc 10784150751906, Int.ofNat 3389168992752, Int.ofNat 4592172122117, Int.negSucc 9861496715867, Int.ofNat 11580273247304, Int.negSucc 8565061622398,
    Int.ofNat 3205074807944, Int.ofNat 2137726728873, Int.negSucc 5614089359404, Int.ofNat 5492618049131, Int.negSucc 3330052388229, Int.ofNat 575734345532, Int.ofNat 1534682214924, Int.negSucc 1520122205677,
    Int.ofNat 773160674795, Int.negSucc 265839661567, Int.negSucc 70878453651, Int.negSucc 697971448467, Int.ofNat 1189868781890, Int.negSucc 310906944283, Int.negSucc 493421503306, Int.ofNat 1357802134108,
    Int.negSucc 1788591821547, Int.ofNat 625374517461, Int.ofNat 849468961162, Int.negSucc 1282082345301, Int.ofNat 1280179842970, Int.negSucc 1014382686406, Int.negSucc 315848288038, Int.ofNat 2066970662230,
    Int.negSucc 1812979030362, Int.negSucc 200604576080, Int.ofNat 1400893970874, Int.negSucc 757498535065, Int.ofNat 287199276381, Int.ofNat 23371746293, Int.negSucc 388222016959, Int.ofNat 27816679071,
    Int.negSucc 66777237483, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 3706774037552, Int.negSucc 7098975625169, Int.ofNat 7232231589497, Int.negSucc 6705239733798, Int.ofNat 6543830145268, Int.negSucc 5638483226993, Int.ofNat 4940061108878, Int.negSucc 3403879389033,
    Int.ofNat 1879137771894, Int.ofNat 479091904136, Int.negSucc 2944871082209, Int.ofNat 5951138309007, Int.negSucc 8920966794968, Int.ofNat 11656867962789, Int.negSucc 13822379007103, Int.ofNat 14562364008343,
    Int.negSucc 14034833505097, Int.ofNat 11128727147520, Int.negSucc 6870634009997, Int.ofNat 675492853245, Int.ofNat 5516954673154, Int.negSucc 11258826393925, Int.ofNat 14674632931169, Int.negSucc 14882949882465,
    Int.ofNat 11883759227031, Int.negSucc 5718088022047, Int.negSucc 1120489688854, Int.ofNat 7438652819206, Int.negSucc 10719289132908, Int.ofNat 10296918589035, Int.negSucc 6907345806556, Int.ofNat 1494899339279,
    Int.ofNat 2961736967584, Int.negSucc 5429019570841, Int.ofNat 5329073171925, Int.negSucc 2877110640816, Int.ofNat 575066058950, Int.ofNat 1229089596028, Int.negSucc 1691402465265, Int.ofNat 773160674795,
    Int.negSucc 468476984758, Int.ofNat 251890546644, Int.negSucc 357005810508, Int.ofNat 978977670303, Int.negSucc 428702704704, Int.negSucc 493470612962, Int.ofNat 979896346017, Int.negSucc 1462638579985,
    Int.ofNat 1183640562859, Int.ofNat 242794525076, Int.negSucc 1328498202896, Int.ofNat 1468837275393, Int.negSucc 1250111944847, Int.ofNat 145833486635, Int.ofNat 1810196543100, Int.negSucc 2108649137170,
    Int.ofNat 376487130593, Int.ofNat 1061024691979, Int.negSucc 982331133254, Int.ofNat 695540399173, Int.negSucc 21579879189, Int.negSucc 454117570054, Int.ofNat 43811269538, Int.negSucc 106843579974,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2026308090677, Int.negSucc 4347116839013, Int.ofNat 4567939825915, Int.negSucc 5386465178633, Int.ofNat 6096554258012, Int.negSucc 7409940660738, Int.ofNat 8517860618610, Int.negSucc 10170845299038,
    Int.ofNat 11411671634016, Int.negSucc 12987924011681, Int.ofNat 13801516858924, Int.negSucc 14528960217134, Int.ofNat 14059082800511, Int.negSucc 12948898792728, Int.ofNat 10384600923005, Int.negSucc 6826940766887,
    Int.ofNat 2204887923572, Int.ofNat 3053383075598, Int.negSucc 7995889207771, Int.ofNat 12307779583436, Int.negSucc 14400898234571, Int.ofNat 14461929386010, Int.negSucc 11488311608404, Int.ofNat 6536431269860,
    Int.negSucc 353163838955, Int.negSucc 5654739833139, Int.ofNat 9456989003869, Int.negSucc 10831274628067, Int.ofNat 8675408936158, Int.negSucc 4603643851934, Int.negSucc 155752419036, Int.ofNat 4169238731331,
    Int.negSucc 5449823829705, Int.ofNat 5007225158376, Int.negSucc 2611843559374, Int.ofNat 59467062875, Int.ofNat 1232392319375, Int.negSucc 1874501896862, Int.ofNat 1054757034678, Int.negSucc 265839661567,
    Int.ofNat 251890546644, Int.negSucc 157087296445, Int.ofNat 621585473643, Int.negSucc 764666233766, Int.negSucc 148720566533, Int.ofNat 941181100802, Int.negSucc 1336176257239, Int.ofNat 1531201467591,
    Int.negSucc 367397567329, Int.negSucc 1425351005604, Int.ofNat 1830303161415, Int.negSucc 1220602927223, Int.ofNat 262484620848, Int.ofNat 1295284096951, Int.negSucc 1985835416783, Int.ofNat 1024272907679,
    Int.ofNat 451073704745, Int.negSucc 1154161252464, Int.ofNat 1148835837905, Int.negSucc 106141752648, Int.negSucc 479239369771, Int.ofNat 66251188082, Int.negSucc 164174281424, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6993521977720, Int.ofNat 14029293801852, Int.negSucc 14074409372718, Int.ofNat 14185824171520, Int.negSucc 14196793546309, Int.ofNat 14216228929915, Int.negSucc 13926120586170, Int.ofNat 13545585129771,
    Int.negSucc 12558390630400, Int.ofNat 11366164595382, Int.negSucc 9263119524568, Int.ofNat 6911156818559, Int.negSucc 3522423594912, Int.ofNat 68117426041, Int.ofNat 4106212354287, Int.negSucc 7795518190108,
    Int.ofNat 11283496341271, Int.negSucc 13473147110425, Int.ofNat 14208824702301, Int.negSucc 13145842415111, Int.ofNat 9932961768430, Int.negSucc 5572347742837, Int.negSucc 95613558018, Int.ofNat 4966661358725,
    Int.negSucc 8942824740593, Int.ofNat 10370562640186, Int.negSucc 9283486865472, Int.ofNat 6251809012682, Int.negSucc 1600258353569, Int.negSucc 2188516430379, Int.ofNat 5082260390573, Int.negSucc 5506937042573,
    Int.ofNat 4035407077235, Int.negSucc 1903044083460, Int.negSucc 637341002061, Int.ofNat 1626137102862, Int.negSucc 1627509700750, Int.ofNat 1032250496770, Int.ofNat 44259420184, Int.negSucc 70878453651,
    Int.negSucc 357005810508, Int.ofNat 621585473643, Int.negSucc 950118582654, Int.ofNat 244499818041, Int.ofNat 1160836857053, Int.negSucc 1575374686716, Int.ofNat 1505784064242, Int.negSucc 617533765383,
    Int.negSucc 1341748007995, Int.ofNat 2081686971578, Int.negSucc 1160604778624, Int.ofNat 208434134937, Int.ofNat 733568208828, Int.negSucc 1593432957570, Int.ofNat 1604428788283, Int.negSucc 292044155667,
    Int.negSucc 1218437879512, Int.ofNat 1562923770217, Int.negSucc 241489762694, Int.negSucc 435833897686, Int.ofNat 96221963643, Int.negSucc 242352510673, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4155314455681, Int.negSucc 8016464364709, Int.ofNat 7855077588946, Int.negSucc 7099843608907, Int.ofNat 6415804221153, Int.negSucc 5136287795566, Int.ofNat 3823354017603, Int.negSucc 1964465564419,
    Int.negSucc 30286171524, Int.ofNat 2390007815534, Int.negSucc 4909515803732, Int.ofNat 7390060605186, Int.negSucc 9891555073300, Int.ofNat 11697463504689, Int.negSucc 13206305925445, Int.ofNat 13269454396666,
    Int.negSucc 12698887992258, Int.ofNat 10280664908732, Int.negSucc 7232178252039, Int.ofNat 2855872045404, Int.ofNat 1503440577204, Int.negSucc 5595221266885, Int.ofNat 8631614858215, Int.negSucc 9619345672232,
    Int.ofNat 9103663403601, Int.negSucc 6227052202937, Int.ofNat 2803617759440, Int.ofNat 1120414168226, Int.negSucc 3985079228433, Int.ofNat 5074486743031, Int.negSucc 4801541276108, Int.ofNat 2750921339067,
    Int.negSucc 719714320870, Int.negSucc 939908760729, Int.ofNat 1747733200200, Int.negSucc 1128735375551, Int.ofNat 539524612267, Int.ofNat 23181970145, Int.negSucc 164490752628, Int.negSucc 697971448467,
    Int.ofNat 978977670303, Int.negSucc 764666233766, Int.ofNat 244499818041, Int.ofNat 1297197218971, Int.negSucc 1885873502893, Int.ofNat 1263131827512, Int.negSucc 461625850804, Int.negSucc 1013401660791,
    Int.ofNat 1994420577511, Int.negSucc 1270085380429, Int.ofNat 256770778638, Int.ofNat 339304238914, Int.negSucc 1192869569254, Int.ofNat 1985400027839, Int.negSucc 973644126414, Int.negSucc 1131370729546,
    Int.ofNat 1842299649158, Int.negSucc 434304745335, Int.negSucc 298540404369, Int.ofNat 134263205083, Int.negSucc 343802398862, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2593405993451, Int.negSucc 5559413062097, Int.ofNat 5632936877013, Int.negSucc 6443760766842, Int.ofNat 6911431447105, Int.negSucc 8078842820615, Int.ofNat 8805272070386, Int.negSucc 10126776032014,
    Int.ofNat 10846903786850, Int.negSucc 11945710314056, Int.ofNat 12237107470934, Int.negSucc 12564087598841, Int.ofNat 11912436794972, Int.negSucc 10896058469516, Int.ofNat 8934470093932, Int.negSucc 6340920114971,
    Int.ofNat 3251124592449, Int.ofNat 354412820715, Int.negSucc 3528180471205, Int.ofNat 6624242303703, Int.negSucc 8236888852993, Int.ofNat 9023437689709, Int.negSucc 7960947623014, Int.ofNat 5849186900098,
    Int.negSucc 2864965608104, Int.negSucc 465515867770, Int.ofNat 2868092132990, Int.negSucc 4559819523561, Int.ofNat 4472067386309, Int.negSucc 3399132570034, Int.ofNat 1751816644891, Int.ofNat 154951959853,
    Int.negSucc 924145869366, Int.ofNat 1312114807632, Int.negSucc 876151132572, Int.ofNat 141766551973, Int.negSucc 251608426723, Int.ofNat 214070478106, Int.negSucc 771782606140, Int.ofNat 1189868781890,
    Int.negSucc 428702704704, Int.negSucc 148720566533, Int.ofNat 1160836857053, Int.negSucc 1885873502893, Int.ofNat 1127545679036, Int.negSucc 214426930275, Int.negSucc 622279848737, Int.ofNat 1629487434991,
    Int.negSucc 1571693840171, Int.ofNat 556810617464, Int.ofNat 223470294011, Int.negSucc 1013811648579, Int.ofNat 2094762803517, Int.negSucc 1415570805832, Int.negSucc 877444222227, Int.ofNat 1909511887053,
    Int.negSucc 683190784493, Int.negSucc 52095919286, Int.ofNat 180034752271, Int.negSucc 468821452994, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5788768180755, Int.ofNat 11613030800113, Int.negSucc 11600571915439, Int.ofNat 11651410085786, Int.negSucc 11570098370356, Int.ofNat 11529509689304, Int.negSucc 11194822865985, Int.ofNat 10868648081922,
    Int.negSucc 10034424722756, Int.ofNat 9186559159947, Int.negSucc 7630375856786, Int.ofNat 6091377901337, Int.negSucc 3775448265774, Int.ofNat 1618191593476, Int.ofNat 1109843188838, Int.negSucc 3401692407683,
    Int.ofNat 5713277580880, Int.negSucc 7265771726608, Int.ofNat 8094071595262, Int.negSucc 8048505259789, Int.ofNat 6781670426418, Int.negSucc 5017058689787, Int.ofNat 2283113278993, Int.ofNat 129489486724,
    Int.negSucc 2473291670825, Int.ofNat 3863129421390, Int.negSucc 4125203811898, Int.ofNat 3734299766229, Int.negSucc 2161142587177, Int.ofNat 947209756052, Int.ofNat 411116034395, Int.negSucc 1047219003750,
    Int.ofNat 871384594824, Int.negSucc 875915778336, Int.ofNat 233164869347, Int.negSucc 343595973913, Int.ofNat 627896077541, Int.negSucc 595403540512, Int.ofNat 965380967541, Int.negSucc 310906944283,
    Int.negSucc 493470612962, Int.ofNat 941181100802, Int.negSucc 1575374686716, Int.ofNat 1263131827512, Int.negSucc 214426930275, Int.negSucc 447808688532, Int.ofNat 1302118324667, Int.negSucc 1902214759155,
    Int.ofNat 1011133494778, Int.ofNat 341898740061, Int.negSucc 1125376815480, Int.ofNat 1953752678488, Int.negSucc 1532819625391, Int.negSucc 482092597306, Int.ofNat 1735682512233, Int.negSucc 975967979359,
    Int.ofNat 301036372748, Int.ofNat 232044791816, Int.negSucc 614677016148, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3401264102497, Int.negSucc 6596012988833, Int.ofNat 6496470804659, Int.negSucc 5986657590609, Int.ofNat 5540051986691, Int.negSucc 4701363281268, Int.ofNat 3848810015015, Int.negSucc 2667073682689,
    Int.ofNat 1385153600745, Int.ofNat 74534015797, Int.negSucc 1691208192813, Int.ofNat 3206070728022, Int.negSucc 4862011859505, Int.ofNat 6014565796452, Int.negSucc 7200871338369, Int.ofNat 7469383061156,
    Int.negSucc 7616598492026, Int.ofNat 6656514623491, Int.negSucc 5485014304156, Int.ofNat 3515923745914, Int.negSucc 1416134070489, Int.negSucc 616327626202, Int.ofNat 2566082738032, Int.negSucc 3456822784327,
    Int.ofNat 4135609269392, Int.negSucc 3438957721702, Int.ofNat 2645117729827, Int.negSucc 1286384149026, Int.negSucc 7184415760, Int.ofNat 592303222060, Int.negSucc 1239826494812, Int.ofNat 823083741122,
    Int.negSucc 683250708628, Int.ofNat 441815181981, Int.negSucc 171610214952, Int.ofNat 649278105365, Int.negSucc 566367884972, Int.ofNat 624525074051, Int.negSucc 434878742184, Int.negSucc 493421503306,
    Int.ofNat 979896346017, Int.negSucc 1336176257239, Int.ofNat 1505784064242, Int.negSucc 461625850804, Int.negSucc 622279848737, Int.ofNat 1302118324667, Int.negSucc 2045068396085, Int.ofNat 1350884938289,
    Int.ofNat 532162565343, Int.negSucc 1405290687875, Int.ofNat 1674138838595, Int.negSucc 1373320010265, Int.negSucc 13180223613, Int.ofNat 1359572518566, Int.negSucc 1289007040604, Int.ofNat 735710500202,
    Int.ofNat 287533763772, Int.negSucc 775027542099, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1068683147514, Int.negSucc 2465609615298, Int.ofNat 2414602243717, Int.negSucc 3013678456395, Int.ofNat 3210786187062, Int.negSucc 4029916450117, Int.ofNat 4401397389785, Int.negSucc 5321094068992,
    Int.ofNat 5729819543547, Int.negSucc 6537067784907, Int.ofNat 6774693019450, Int.negSucc 7168346523011, Int.ofNat 6990449496538, Int.negSucc 6657772716350, Int.ofNat 5889957058578, Int.negSucc 4676589012231,
    Int.ofNat 3376280822595, Int.negSucc 1497955688842, Int.ofNat 68117130343, Int.ofNat 1802467937509, Int.negSucc 2722507729450, Int.ofNat 3705892414594, Int.negSucc 3656103869815, Int.ofNat 3268542549445,
    Int.negSucc 2439050300793, Int.ofNat 1120624988589, Int.negSucc 316804414087, Int.negSucc 784437222549, Int.ofNat 925272379608, Int.negSucc 1008015610720, Int.ofNat 764979496957, Int.negSucc 221332353283,
    Int.ofNat 323311041059, Int.negSucc 162719938667, Int.ofNat 513850000985, Int.negSucc 862420340225, Int.ofNat 596267204196, Int.negSucc 431930552181, Int.negSucc 387922783997, Int.ofNat 1357802134108,
    Int.negSucc 1462638579985, Int.ofNat 1531201467591, Int.negSucc 617533765383, Int.negSucc 1013401660791, Int.ofNat 1629487434991, Int.negSucc 1902214759155, Int.ofNat 1350884938289, Int.ofNat 620181500966,
    Int.negSucc 1630201480295, Int.ofNat 1413958098623, Int.negSucc 1095963792079, Int.ofNat 431857053751, Int.ofNat 884739150113, Int.negSucc 1589413985638, Int.ofNat 1204244496590, Int.ofNat 342593420665,
    Int.negSucc 939927019142, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 3180124205602, Int.ofNat 6434076599512, Int.negSucc 6383146961107, Int.ofNat 6486890855116, Int.negSucc 6400744439540, Int.ofNat 6490382024326, Int.negSucc 6265414666173, Int.ofNat 6252332206857,
    Int.negSucc 5758691980258, Int.ofNat 5531095501067, Int.negSucc 4658218261901, Int.ofNat 4127939311947, Int.negSucc 2862264450082, Int.ofNat 2035862366902, Int.negSucc 549754617398, Int.negSucc 406802478255,
    Int.ofNat 1720636895429, Int.negSucc 2489584996264, Int.ofNat 3132758497984, Int.negSucc 3387200907259, Int.ofNat 3056913450660, Int.negSucc 2705804702256, Int.ofNat 1631744389758, Int.negSucc 969800273717,
    Int.negSucc 70729287283, Int.ofNat 550864545304, Int.negSucc 798648574923, Int.ofNat 875749528888, Int.negSucc 382476710190, Int.ofNat 332518205349, Int.negSucc 7356058161, Int.ofNat 153457372503,
    Int.negSucc 597163724661, Int.ofNat 713188852179, Int.negSucc 1138843122987, Int.ofNat 759952635392, Int.negSucc 4339550582, Int.negSucc 625662208248, Int.ofNat 1778738001385, Int.negSucc 1788591821547,
    Int.ofNat 1183640562859, Int.negSucc 367397567329, Int.negSucc 1341748007995, Int.ofNat 1994420577511, Int.negSucc 1571693840171, Int.ofNat 1011133494778, Int.ofNat 532162565343, Int.negSucc 1630201480295,
    Int.ofNat 1309402150549, Int.negSucc 892858619586, Int.ofNat 750963856415, Int.ofNat 452033681559, Int.negSucc 1840098278446, Int.ofNat 1642907448460, Int.ofNat 392554961178, Int.negSucc 1096581522332,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1909975853982, Int.negSucc 3564740010586, Int.ofNat 3682144378211, Int.negSucc 3295238111326, Int.ofNat 3252680217583, Int.negSucc 2730750625797, Int.ofNat 2496998850038, Int.negSucc 1846424222714,
    Int.ofNat 1402399308806, Int.negSucc 667874620338, Int.ofNat 39543311671, Int.ofNat 668542837651, Int.negSucc 1377858283637, Int.ofNat 1880725127407, Int.negSucc 2484893839107, Int.ofNat 2588663828818,
    Int.negSucc 2872066731431, Int.ofNat 2489211188960, Int.negSucc 2325525298977, Int.ofNat 1610859396902, Int.negSucc 1087156837442, Int.ofNat 448363132532, Int.ofNat 131542156087, Int.negSucc 284445993946,
    Int.ofNat 602279337251, Int.negSucc 276980043679, Int.ofNat 282983247914, Int.negSucc 44576129691, Int.negSucc 5981317887, Int.negSucc 387126255637, Int.ofNat 478482164403, Int.negSucc 1134582933671,
    Int.ofNat 1162908260572, Int.negSucc 950617245323, Int.ofNat 579869459639, Int.ofNat 693470273358, Int.negSucc 1251219253991, Int.ofNat 1881251136857, Int.negSucc 1856886506059, Int.ofNat 625374517461,
    Int.ofNat 242794525076, Int.negSucc 1425351005604, Int.ofNat 2081686971578, Int.negSucc 1270085380429, Int.ofNat 556810617464, Int.ofNat 341898740061, Int.negSucc 1405290687875, Int.ofNat 1413958098623,
    Int.negSucc 892858619586, Int.ofNat 866916504369, Int.ofNat 195132817020, Int.negSucc 2006789661412, Int.ofNat 1984007242638, Int.ofNat 432611589870, Int.negSucc 1230856810781, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 58556436522, Int.negSucc 318482558378, Int.ofNat 219649570767, Int.negSucc 527690435143, Int.ofNat 514227258189, Int.negSucc 915295377611, Int.ofNat 956584292334, Int.negSucc 1409864581766,
    Int.ofNat 1459924334293, Int.negSucc 1888898261112, Int.ofNat 1890227282248, Int.negSucc 2185940521702, Int.ofNat 2087479899755, Int.negSucc 2136810111405, Int.ofNat 1928030837538, Int.negSucc 1671567259847,
    Int.ofNat 1416063185864, Int.negSucc 914259690955, Int.ofNat 741689730715, Int.negSucc 193513822249, Int.ofNat 208797602956, Int.ofNat 137826282647, Int.negSucc 421391946, Int.ofNat 33074590501,
    Int.negSucc 55486305487, Int.negSucc 74955789797, Int.negSucc 360656583176, Int.ofNat 351332353915, Int.negSucc 981939430595, Int.ofNat 1151094434047, Int.negSucc 1228201965617, Int.ofNat 1235292169673,
    Int.negSucc 315466264379, Int.negSucc 152535427994, Int.ofNat 1230577124525, Int.negSucc 1803571563690, Int.ofNat 1612362180290, Int.negSucc 1427762082609, Int.ofNat 159318150058, Int.ofNat 849468961162,
    Int.negSucc 1328498202896, Int.ofNat 1830303161415, Int.negSucc 1160604778624, Int.ofNat 256770778638, Int.ofNat 223470294011, Int.negSucc 1125376815480, Int.ofNat 1674138838595, Int.negSucc 1095963792079,
    Int.ofNat 750963856415, Int.ofNat 195132817020, Int.negSucc 2065268186051, Int.ofNat 2170756168917, Int.ofNat 458568285262, Int.negSucc 1329325355644, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 764427270923, Int.ofNat 1562094875584, Int.negSucc 1548052540913, Int.ofNat 1614390012366, Int.negSucc 1592381563259, Int.ofNat 1692819715651, Int.negSucc 1624411184589, Int.ofNat 1748861791282,
    Int.negSucc 1591561187108, Int.ofNat 1722697312742, Int.negSucc 1445667991275, Int.ofNat 1565145644500, Int.negSucc 1173148240734, Int.ofNat 1267459503497, Int.negSucc 823312226398, Int.ofNat 882104989903,
    Int.negSucc 505480578644, Int.ofNat 505759850287, Int.negSucc 323453441462, Int.ofNat 208511692272, Int.negSucc 258806575199, Int.negSucc 49777331521, Int.negSucc 106529871517, Int.negSucc 404152327733,
    Int.ofNat 377216044962, Int.negSucc 887320599056, Int.ofNat 1102768139670, Int.negSucc 1195099921209, Int.ofNat 1422165253776, Int.negSucc 811716833260, Int.ofNat 618811723780, Int.ofNat 337571423164,
    Int.negSucc 1005572360784, Int.ofNat 1391872737865, Int.negSucc 1848124857560, Int.ofNat 1238877495880, Int.negSucc 729261641378, Int.negSucc 82321876969, Int.ofNat 1139470130481, Int.negSucc 1282082345301,
    Int.ofNat 1468837275393, Int.negSucc 1220602927223, Int.ofNat 208434134937, Int.ofNat 339304238914, Int.negSucc 1013811648579, Int.ofNat 1953752678488, Int.negSucc 1373320010265, Int.ofNat 431857053751,
    Int.ofNat 452033681559, Int.negSucc 2006789661412, Int.ofNat 2170756168917, Int.ofNat 467559820268, Int.negSucc 1381455761747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 782146126345, Int.negSucc 1297580510797, Int.ofNat 1553175558705, Int.negSucc 1281283815022, Int.ofNat 1514205975072, Int.negSucc 1241997515172, Int.ofNat 1432941935204, Int.negSucc 1170528885838,
    Int.ofNat 1293125783600, Int.negSucc 1062170151390, Int.ofNat 1086713774212, Int.negSucc 922439860102, Int.ofNat 822313800493, Int.negSucc 764376516703, Int.ofNat 524239395160, Int.negSucc 590939657482,
    Int.ofNat 216463053337, Int.negSucc 368178279407, Int.negSucc 100513383658, Int.negSucc 19988023334, Int.negSucc 449839407718, Int.ofNat 507641134447, Int.negSucc 821927064983, Int.ofNat 1105728579217,
    Int.negSucc 1082218882049, Int.ofNat 1405170483405, Int.negSucc 964377561245, Int.ofNat 954638013893, Int.negSucc 283634520404, Int.negSucc 261699704910, Int.ofNat 725588070305, Int.negSucc 1437081646869,
    Int.ofNat 1364826455925, Int.negSucc 1454662013920, Int.ofNat 1001084261548, Int.negSucc 173228020111, Int.negSucc 259336931246, Int.ofNat 1148057386711, Int.negSucc 1450886689019, Int.ofNat 1280179842970,
    Int.negSucc 1250111944847, Int.ofNat 262484620848, Int.ofNat 733568208828, Int.negSucc 1192869569254, Int.ofNat 2094762803517, Int.negSucc 1532819625391, Int.negSucc 13180223613, Int.ofNat 884739150113,
    Int.negSucc 1840098278446, Int.ofNat 1984007242638, Int.ofNat 458568285262, Int.negSucc 1381455761747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 568984794395, Int.ofNat 984026788350, Int.negSucc 1124338450749, Int.ofNat 938917229399, Int.negSucc 1081659665209, Int.ofNat 847673701021, Int.negSucc 1005016397030, Int.ofNat 710227522229,
    Int.negSucc 887229413198, Int.ofNat 530094591829, Int.negSucc 719070476578, Int.ofNat 315254859646, Int.negSucc 488207086002, Int.ofNat 75161882167, Int.negSucc 179118177866, Int.negSucc 184852995082,
    Int.ofNat 218493900098, Int.negSucc 463815133465, Int.ofNat 682429520528, Int.negSucc 747538478838, Int.ofNat 1113029235033, Int.negSucc 971137244749, Int.ofNat 1307131361576, Int.negSucc 992638175013,
    Int.ofNat 1026006837370, Int.negSucc 642210651783, Int.ofNat 201703200645, Int.ofNat 115960750040, Int.negSucc 836747652573, Int.ofNat 997923674218, Int.negSucc 1418516975615, Int.ofNat 1409842263559,
    Int.negSucc 1034140457242, Int.ofNat 818703219452, Int.ofNat 111715368265, Int.negSucc 633748276271, Int.ofNat 1179261724033, Int.negSucc 1756932347353, Int.ofNat 1320269281151, Int.negSucc 1014382686406,
    Int.ofNat 145833486635, Int.ofNat 1295284096951, Int.negSucc 1593432957570, Int.ofNat 1985400027839, Int.negSucc 1415570805832, Int.negSucc 482092597306, Int.ofNat 1359572518566, Int.negSucc 1589413985638,
    Int.ofNat 1642907448460, Int.ofNat 432611589870, Int.negSucc 1329325355644, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 187708083568, Int.negSucc 575130194654, Int.ofNat 357772246499, Int.negSucc 527291937140, Int.ofNat 305229224063, Int.negSucc 429578872471, Int.ofNat 218834022538, Int.negSucc 278713151115,
    Int.ofNat 99745119703, Int.negSucc 71900857960, Int.negSucc 51936806359, Int.ofNat 189901930855, Int.negSucc 238096850040, Int.ofNat 495755185697, Int.negSucc 460102640141, Int.ofNat 813956351326,
    Int.negSucc 707599030055, Int.ofNat 1078209243106, Int.negSucc 935921011701, Int.ofNat 1181158548707, Int.negSucc 1042376137381, Int.ofNat 997517930007, Int.negSucc 873724760620, Int.ofNat 457919893004,
    Int.negSucc 308358101582, Int.negSucc 342353226450, Int.ofNat 581125680933, Int.negSucc 1083802549832, Int.ofNat 1385795300361, Int.negSucc 1324933295297, Int.ofNat 1453310911474, Int.negSucc 779921792876,
    Int.ofNat 385752414123, Int.ofNat 385651887652, Int.negSucc 1263031305315, Int.ofNat 1443342175765, Int.negSucc 1912913480338, Int.ofNat 1350041184745, Int.negSucc 415225319803, Int.negSucc 315848288038,
    Int.ofNat 1810196543100, Int.negSucc 1985835416783, Int.ofNat 1604428788283, Int.negSucc 973644126414, Int.negSucc 877444222227, Int.ofNat 1735682512233, Int.negSucc 1289007040604, Int.ofNat 1204244496590,
    Int.ofNat 392554961178, Int.negSucc 1230856810781, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 71896131833, Int.ofNat 31255073936, Int.ofNat 167294502131, Int.negSucc 6857174451, Int.ofNat 237466707827, Int.negSucc 85394475447, Int.ofNat 352775095170, Int.negSucc 208458299642,
    Int.ofNat 508753565601, Int.negSucc 379996964547, Int.ofNat 694664583028, Int.negSucc 598621718424, Int.ofNat 888132560784, Int.negSucc 847016015175, Int.ofNat 1048229175275, Int.negSucc 1075839998775,
    Int.ofNat 1110347409855, Int.negSucc 1189073192810, Int.ofNat 991277437331, Int.negSucc 1050095151822, Int.ofNat 617199564541, Int.negSucc 537462275936, Int.negSucc 17336547430, Int.ofNat 334744415772,
    Int.negSucc 774607681402, Int.ofNat 1279074318449, Int.negSucc 1338230009456, Int.ofNat 1725299988897, Int.negSucc 1301785518827, Int.ofNat 1123642398360, Int.negSucc 437496271258, Int.negSucc 449775764084,
    Int.ofNat 932765128650, Int.negSucc 1879306503266, Int.ofNat 1791576414091, Int.negSucc 1636423632021, Int.ofNat 1039310237503, Int.ofNat 428882805860, Int.negSucc 1047047338068, Int.ofNat 2066970662230,
    Int.negSucc 2108649137170, Int.ofNat 1024272907679, Int.negSucc 292044155667, Int.negSucc 1131370729546, Int.ofNat 1909511887053, Int.negSucc 975967979359, Int.ofNat 735710500202, Int.ofNat 342593420665,
    Int.negSucc 1096581522332, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r1_e0_M : List (List Int) := bx_HH_4_r1_e0_p0 ++ bx_HH_4_r1_e0_p1 ++ bx_HH_4_r1_e0_p2 ++ bx_HH_4_r1_e0_p3 ++ bx_HH_4_r1_e0_p4 ++ bx_HH_4_r1_e0_p5 ++ bx_HH_4_r1_e0_p6
private def bx_HH_4_r1_e0 : List (List Int) × Nat := (bx_HH_4_r1_e0_M, 6825558326685346)
private def bx_HH_4_r1 : List (List (List Int) × Nat) := [bx_HH_4_r1_e0]

private def bx_HH_4_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 25860473582397851128, Int.ofNat 47090228693397840604, Int.negSucc 34830261548877896642, Int.ofNat 19100042753411642332, Int.negSucc 4760171219439969109, Int.negSucc 4604393284440951522, Int.ofNat 7866005197441701396, Int.negSucc 6291197038493343430,
    Int.ofNat 2465570519151296591, Int.ofNat 1097118120425879545, Int.negSucc 2945892875245726465, Int.ofNat 2926221370750711712, Int.negSucc 1763863392822758564, Int.ofNat 398797202670232111, Int.ofNat 528364296215730865, Int.negSucc 844915870845788232,
    Int.ofNat 720771338801918271, Int.negSucc 432286545314804710, Int.ofNat 182506284179462680, Int.negSucc 44427184648492858, Int.negSucc 1873247575388026, Int.ofNat 4987595736823063, Int.ofNat 175845998399452, Int.negSucc 1582111892024327,
    Int.ofNat 306692709930415, Int.ofNat 559329021513421, Int.negSucc 328095454000195, Int.negSucc 133570519217890, Int.ofNat 211355871366772, Int.negSucc 26314285524750, Int.negSucc 90081334797526, Int.ofNat 49964573273938,
    Int.ofNat 24077417282106, Int.negSucc 33410896092308, Int.negSucc 2917038622820, Int.ofNat 23516636678762, Int.negSucc 10978647484813, Int.negSucc 8476362934460, Int.ofNat 12365500406722, Int.negSucc 4020694792648,
    Int.negSucc 2376566099628, Int.ofNat 2228002495019, Int.negSucc 813778604448, Int.ofNat 1663073944267, Int.negSucc 2614541757765, Int.ofNat 880243572223, Int.ofNat 2336932326760, Int.negSucc 3415133161087,
    Int.ofNat 1219153021593, Int.ofNat 1600575937788, Int.negSucc 2314621372436, Int.ofNat 984950374116, Int.ofNat 660275386698, Int.negSucc 1182516402919, Int.ofNat 562073100497, Int.ofNat 103215787047,
    Int.negSucc 250843595494, Int.ofNat 240964430689, Int.negSucc 315182254831, Int.ofNat 220267385851, Int.ofNat 208229829275, Int.negSucc 508546074238, Int.ofNat 253338042461, Int.ofNat 216921624257,
    Int.negSucc 369049773252, Int.ofNat 182433418202, Int.ofNat 85197581888, Int.negSucc 234201860092, Int.ofNat 198287359596, Int.negSucc 36793271330, Int.negSucc 49870331289, Int.ofNat 83017975171,
    Int.negSucc 87056461630, Int.ofNat 42615020347, Int.negSucc 32511897918, Int.ofNat 9409283349, Int.negSucc 6219837246, Int.ofNat 1172824408, Int.negSucc 717574656, Int.ofNat 90099954
],
  [
    Int.ofNat 47090228693397840604, Int.negSucc 85462533817696367709, Int.ofNat 62425843170223307685, Int.negSucc 33001751475895969898, Int.ofNat 6426118381743265172, Int.ofNat 10551575103559916488, Int.negSucc 15912790712503894539, Int.ofNat 12210490954067213169,
    Int.negSucc 4469322868988463032, Int.negSucc 2499715404273119408, Int.ofNat 5987774056142514392, Int.negSucc 5801131943185313975, Int.ofNat 3422901866947444628, Int.negSucc 708895702624961615, Int.negSucc 1101876869828938245, Int.ofNat 1696740617238975148,
    Int.negSucc 1428837683313639115, Int.ofNat 848734207107213375, Int.negSucc 354164144957083366, Int.ofNat 83938439585687110, Int.ofNat 5013934618193942, Int.negSucc 9935477765176658, Int.negSucc 500940332595393, Int.ofNat 3168063722190445,
    Int.negSucc 568834888997191, Int.negSucc 1131641270227386, Int.ofNat 642948324638444, Int.ofNat 277252111882773, Int.negSucc 420948576481280, Int.ofNat 47478251719173, Int.ofNat 181419332528244, Int.negSucc 98129889535588,
    Int.negSucc 49422701386900, Int.ofNat 66340968353694, Int.ofNat 6726368717168, Int.negSucc 47158908551280, Int.ofNat 21485990060237, Int.ofNat 17356830324771, Int.negSucc 24715278354297, Int.ofNat 7877980935648,
    Int.ofNat 4888487801801, Int.negSucc 4508382585246, Int.ofNat 1653701240029, Int.negSucc 3342011177164, Int.ofNat 5132377414204, Int.negSucc 1667294988521, Int.negSucc 4715467657873, Int.ofNat 6758285712789,
    Int.negSucc 2315017447814, Int.negSucc 3191924990690, Int.ofNat 4572718688660, Int.negSucc 1900560268479, Int.negSucc 1304787531032, Int.ofNat 2274372832040, Int.negSucc 1150300219572, Int.negSucc 154019883522,
    Int.ofNat 497750262366, Int.negSucc 517317266051, Int.ofNat 696762608728, Int.negSucc 363340210850, Int.negSucc 481830925703, Int.ofNat 915853389686, Int.negSucc 491715317894, Int.negSucc 348698203764,
    Int.ofNat 775837452972, Int.negSucc 408358556911, Int.negSucc 224390078136, Int.ofNat 481157299077, Int.negSucc 335628190131, Int.ofNat 124004092618, Int.ofNat 112566339896, Int.negSucc 189869737766,
    Int.ofNat 136798063047, Int.negSucc 117505527739, Int.ofNat 43194387766, Int.negSucc 30317642252, Int.ofNat 7029809905, Int.negSucc 4441482567, Int.ofNat 681697606, Int.negSucc 408113100
],
  [
    Int.negSucc 34830261548877896642, Int.ofNat 62425843170223307685, Int.negSucc 43430131926855594380, Int.ofNat 19533510577329937161, Int.ofNat 1367989205984033378, Int.negSucc 13676568387731334986, Int.ofNat 16008496369967952240, Int.negSucc 10947612956484482360,
    Int.ofNat 3092365243510051610, Int.ofNat 3356135899199645471, Int.negSucc 6221927404382672387, Int.ofNat 5619272542483689810, Int.negSucc 3103373765598821099, Int.ofNat 449534502511511694, Int.ofNat 1228559758136028641, Int.negSucc 1711629129257223190,
    Int.ofNat 1388542276970601433, Int.negSucc 801357000138047319, Int.ofNat 322523914607729457, Int.negSucc 69950259845655332, Int.negSucc 8440191018319241, Int.ofNat 9712578380751395, Int.ofNat 947307518951954, Int.negSucc 3167175721283515,
    Int.ofNat 434231045176754, Int.ofNat 1167129371572268, Int.negSucc 602002700996154, Int.negSucc 306544627366141, Int.ofNat 414505533441987, Int.negSucc 31857263842276, Int.negSucc 185016274303544, Int.ofNat 92482629324808,
    Int.ofNat 53294548873253, Int.negSucc 65120305211765, Int.negSucc 9172308919316, Int.ofNat 47454976824469, Int.negSucc 20165191111959, Int.negSucc 18201408799043, Int.ofNat 24481557408467, Int.negSucc 7282318658218,
    Int.negSucc 5062791287278, Int.ofNat 4377107756825, Int.negSucc 1599786461085, Int.ofNat 3407047334445, Int.negSucc 5191021783971, Int.ofNat 1541646142845, Int.ofNat 4857029451375, Int.negSucc 6779192913449,
    Int.ofNat 2231009986863, Int.ofNat 3341717919178, Int.negSucc 4603415450428, Int.ofNat 1854655528238, Int.ofNat 1400837948407, Int.negSucc 2362117950904, Int.ofNat 1079175965522, Int.ofNat 236396128312,
    Int.negSucc 508174644247, Int.ofNat 485420306051, Int.negSucc 627709732850, Int.ofNat 420558610101, Int.ofNat 437779551893, Int.negSucc 1017254187693, Int.ofNat 486280091479, Int.ofNat 453963133766,
    Int.negSucc 739031739523, Int.ofNat 349478720542, Int.ofNat 183872676745, Int.negSucc 470063990513, Int.ofNat 391322466157, Int.negSucc 67090969761, Int.negSucc 104224574442, Int.ofNat 166377242219,
    Int.negSucc 173107864787, Int.ofNat 83947798567, Int.negSucc 63845581167, Int.ofNat 18336372327, Int.negSucc 12099198706, Int.ofNat 2263205800, Int.negSucc 1383439447, Int.ofNat 172097536
],
  [
    Int.ofNat 19100042753411642332, Int.negSucc 33001751475895969898, Int.ofNat 19533510577329937161, Int.negSucc 3136337387336218059, Int.negSucc 10178921100787370901, Int.ofNat 16407777969153484033, Int.negSucc 15003138902088276997, Int.ofNat 8520167775079241561,
    Int.negSucc 893385655067431074, Int.negSucc 4569558214915946963, Int.ofNat 6440401384799323260, Int.negSucc 5234122190679159195, Int.ofNat 2561278860285414942, Int.negSucc 42444391281138578, Int.negSucc 1410614531510186086, Int.ofNat 1718071619750251520,
    Int.negSucc 1315053667173742131, Int.ofNat 723320282123346084, Int.negSucc 272896729369039812, Int.ofNat 49100112677681984, Int.ofNat 12980218440834615, Int.negSucc 9041430285436544, Int.negSucc 1671827069144021, Int.ofNat 3123448376644775,
    Int.negSucc 207642797925876, Int.negSucc 1214539969921218, Int.ofNat 529588786258567, Int.ofNat 352549018137450, Int.negSucc 401328050515290, Int.ofNat 6131920150516, Int.ofNat 189708658739383, Int.negSucc 82754997717730,
    Int.negSucc 59272884795436, Int.ofNat 62555098184447, Int.ofNat 13348444131064, Int.negSucc 47787073248002, Int.ofNat 17838413081153, Int.ofNat 19770168082632, Int.negSucc 24140589399517, Int.ofNat 6362886130738,
    Int.ofNat 5471459122553, Int.negSucc 4339455520553, Int.ofNat 1607507886582, Int.negSucc 3509045378228, Int.ofNat 5047586450950, Int.negSucc 1220714933617, Int.negSucc 5077243269016, Int.ofNat 6646540203661,
    Int.negSucc 1893312829788, Int.negSucc 3470881130988, Int.ofNat 4513236193023, Int.negSucc 1665099350877, Int.negSucc 1466971126384, Int.ofNat 2262234644007, Int.negSucc 1054058957379, Int.negSucc 211741723878,
    Int.ofNat 506643982999, Int.negSucc 521511479686, Int.ofNat 694525998523, Int.negSucc 327221930011, Int.negSucc 529758018962, Int.ofNat 917443571312, Int.negSucc 444256694621, Int.negSucc 387596992050,
    Int.ofNat 772572315059, Int.negSucc 379961497948, Int.negSucc 249224705743, Int.ofNat 487349830104, Int.negSucc 323776042461, Int.ofNat 109640410282, Int.ofNat 119236860238, Int.negSucc 191810112142,
    Int.ofNat 134508356279, Int.negSucc 114512040516, Int.ofNat 41421105976, Int.negSucc 28937738719, Int.ofNat 6606831838, Int.negSucc 4163151158, Int.ofNat 628079445, Int.negSucc 375668566
],
  [
    Int.negSucc 4760171219439969109, Int.ofNat 6426118381743265172, Int.ofNat 1367989205984033378, Int.negSucc 10178921100787370901, Int.ofNat 16026075723351309947, Int.negSucc 16571099068511878644, Int.ofNat 12064691272930831004, Int.negSucc 4900575850618405536,
    Int.negSucc 1816282002738144086, Int.ofNat 5800731579155230250, Int.negSucc 6421296597111636057, Int.ofNat 4561330035798078450, Int.negSucc 1805454315749315945, Int.negSucc 467056280210550081, Int.ofNat 1605813189071326520, Int.negSucc 1692516956389934399,
    Int.ofNat 1202026401165556663, Int.negSucc 617446952290158674, Int.ofNat 210153886366785440, Int.negSucc 24811794401990948, Int.negSucc 17161422462787020, Int.ofNat 7619429022183019, Int.ofNat 2606154609235770, Int.negSucc 2976195164168105,
    Int.negSucc 108017498143994, Int.ofNat 1255597161674402, Int.negSucc 421184740835538, Int.negSucc 409979831452125, Int.ofNat 377389415800529, Int.ofNat 29284464701310, Int.negSucc 193904966090369, Int.ofNat 68387641240793,
    Int.ofNat 66917370364083, Int.negSucc 58518366218447, Int.negSucc 18908382869238, Int.ofNat 47839831305905, Int.negSucc 14535421001073, Int.negSucc 21605111702881, Int.ofNat 23423087780686, Int.negSucc 5004468771904,
    Int.negSucc 5865466911125, Int.ofNat 4094379617608, Int.negSucc 1540471450919, Int.ofNat 3647052815680, Int.negSucc 5034999253657, Int.ofNat 866657494847, Int.ofNat 5370111308154, Int.negSucc 6575963310945,
    Int.ofNat 1598671153448, Int.ofNat 3733955614452, Int.negSucc 4495068543622, Int.ofNat 1502878627096, Int.ofNat 1627414909650, Int.negSucc 2338745563980, Int.ofNat 941732833972, Int.ofNat 321525379606,
    Int.negSucc 524769452594, Int.ofNat 495308833184, Int.negSucc 617660273384, Int.ofNat 358306880399, Int.ofNat 500012826959, Int.negSucc 1013049204529, Int.ofNat 423132967445, Int.ofNat 511907372323,
    Int.negSucc 738673825737, Int.ofNat 302318858043, Int.ofNat 223295918930, Int.negSucc 473402110068, Int.ofNat 374658815282, Int.negSucc 47829539209, Int.negSucc 117143882546, Int.ofNat 167022516699,
    Int.negSucc 169887111803, Int.ofNat 80122295130, Int.negSucc 60376352716, Int.ofNat 16943801362, Int.negSucc 11121254460, Int.ofNat 2030267395, Int.negSucc 1237767039, Int.ofNat 149671074
],
  [
    Int.negSucc 4604393284440951522, Int.ofNat 10551575103559916488, Int.negSucc 13676568387731334986, Int.ofNat 16407777969153484033, Int.negSucc 16571099068511878644, Int.ofNat 13238670408817100878, Int.negSucc 7222790090159294925, Int.ofNat 588183046125541509,
    Int.ofNat 4457268059819386818, Int.negSucc 6616231367970832283, Int.ofNat 5944640767456462540, Int.negSucc 3555634088365588245, Int.ofNat 885150088282538765, Int.ofNat 1007176379432905256, Int.negSucc 1760746153275724463, Int.ofNat 1610395142975379559,
    Int.negSucc 1046286166148798200, Int.ofNat 489938513935399914, Int.negSucc 141200027616113650, Int.ofNat 1244258187245676, Int.ofNat 19466463125669409, Int.negSucc 5276177509813155, Int.negSucc 3598304193935135, Int.ofNat 2651418444926555,
    Int.ofNat 497655923047875, Int.negSucc 1264646728751865, Int.ofNat 273346171931408, Int.ofNat 470856300602053, Int.negSucc 338576008207656, Int.negSucc 72667304937883, Int.ofNat 194922415611315, Int.negSucc 49100502691349,
    Int.negSucc 75136135727841, Int.ofNat 52151976580408, Int.ofNat 25861173251576, Int.negSucc 47287306177355, Int.ofNat 10122308302398, Int.ofNat 23873790653633, Int.negSucc 22393153301519, Int.ofNat 3358931803372,
    Int.ofNat 6381343961504, Int.negSucc 3917504743948, Int.ofNat 1564905334018, Int.negSucc 3834117731971, Int.ofNat 4794823239965, Int.negSucc 295816217011, Int.negSucc 5724427686911, Int.ofNat 6325566573473,
    Int.negSucc 1034152919338, Int.negSucc 3968329269524, Int.ofNat 4334750034034, Int.negSucc 1184904570228, Int.negSucc 1762480679543, Int.ofNat 2210485053390, Int.negSucc 857001850447, Int.negSucc 318396435628,
    Int.ofNat 519057086826, Int.negSucc 528030133777, Int.ofNat 685077587986, Int.negSucc 251447482530, Int.negSucc 621181757958, Int.ofNat 912402269049, Int.negSucc 345872399340, Int.negSucc 461362502728,
    Int.ofNat 759473032917, Int.negSucc 320763359815, Int.negSucc 296238097750, Int.ofNat 496386420931, Int.negSucc 298742361823, Int.ofNat 81130108959, Int.ofNat 131514120576, Int.negSucc 194781561677,
    Int.ofNat 129680566192, Int.negSucc 108511450977, Int.ofNat 38006052258, Int.negSucc 26310800146, Int.ofNat 5821908998, Int.negSucc 3649723240, Int.ofNat 531638608, Int.negSucc 317484214
],
  [
    Int.ofNat 7866005197441701396, Int.negSucc 15912790712503894539, Int.ofNat 16008496369967952240, Int.negSucc 15003138902088276997, Int.ofNat 12064691272930831004, Int.negSucc 7222790090159294925, Int.ofNat 1522618470687864863, Int.ofNat 3442322827937795709,
    Int.negSucc 6319041011548377707, Int.ofNat 6627049750064716762, Int.negSucc 4890997957309014038, Int.ofNat 2261561545264476734, Int.ofNat 95716712500056347, Int.negSucc 1484708680809882092, Int.ofNat 1821248461765067342, Int.negSucc 1454363627347625645,
    Int.ofNat 851883704590563024, Int.negSucc 351245146839369100, Int.ofNat 74405481992298151, Int.ofNat 17468861056373014, Int.negSucc 18791531387051728, Int.ofNat 2127817755610508, Int.ofNat 4407880962585705, Int.negSucc 2085769051780494,
    Int.negSucc 923864409326999, Int.ofNat 1210735211451108, Int.negSucc 87434158267477, Int.negSucc 523298753700100, Int.ofNat 280331629096969, Int.ofNat 121266951566650, Int.negSucc 189977165715947, Int.ofNat 24829810379639,
    Int.ofNat 82738070250295, Int.negSucc 43215743645808, Int.negSucc 33531806804204, Int.ofNat 45591422027451, Int.negSucc 4651935330103, Int.negSucc 25999093000708, Int.ofNat 20723764247757, Int.negSucc 1315430661260,
    Int.negSucc 6775021479540, Int.ofNat 3507009053280, Int.negSucc 1530544425684, Int.ofNat 4022624665209, Int.negSucc 4632919536048, Int.negSucc 302148163693, Int.ofNat 6089826828859, Int.negSucc 6076997910139,
    Int.ofNat 526390336469, Int.ofNat 4281802854592, Int.negSucc 4216726073692, Int.ofNat 905110910079, Int.ofNat 1953894681152, Int.negSucc 2253323032933, Int.ofNat 707577140545, Int.ofNat 446621646630,
    Int.negSucc 543486747071, Int.ofNat 509872035040, Int.negSucc 593816941380, Int.ofNat 247606935827, Int.ofNat 597000306257, Int.negSucc 990482863658, Int.ofNat 312345485850, Int.ofNat 599633200280,
    Int.negSucc 727689517697, Int.ofNat 221110309530, Int.ofNat 285201205350, Int.negSucc 473588995446, Int.ofNat 344125262931, Int.negSucc 16651533238, Int.negSucc 136851859020, Int.ofNat 166893393151,
    Int.negSucc 163896131893, Int.ofNat 73843218833, Int.negSucc 54822254687, Int.ofNat 14798191811, Int.negSucc 9630394138, Int.ofNat 1686743344, Int.negSucc 1024161973, Int.ofNat 117945973
],
  [
    Int.negSucc 6291197038493343430, Int.ofNat 12210490954067213169, Int.negSucc 10947612956484482360, Int.ofNat 8520167775079241561, Int.negSucc 4900575850618405536, Int.ofNat 588183046125541509, Int.ofNat 3442322827937795709, Int.negSucc 6133239367219809265,
    Int.ofNat 6845813251414577608, Int.negSucc 5664202665144589838, Int.ofNat 3325347844576318524, Int.negSucc 835607904833368035, Int.negSucc 987985024754640648, Int.ofNat 1803575648324448793, Int.negSucc 1747741130363328843, Int.ofNat 1222649240105577831,
    Int.negSucc 632616735958201996, Int.ofNat 215534435371306429, Int.negSucc 18295358317532945, Int.negSucc 28186377616759549, Int.ofNat 14864150135440657, Int.ofNat 1352226018654682, Int.negSucc 4747464232314499, Int.ofNat 1260528347905849,
    Int.ofNat 1321781988855776, Int.negSucc 1063903468497580, Int.negSucc 126815512334254, Int.ofNat 552582031127486, Int.negSucc 200454785650495, Int.negSucc 169972572830210, Int.ofNat 175634987373912, Int.ofNat 3683091366632,
    Int.negSucc 87894677107613, Int.ofNat 31011998934135, Int.ofNat 41533026017445, Int.negSucc 42336471067509, Int.negSucc 1809444202294, Int.ofNat 27988768963556, Int.negSucc 18495732932133, Int.negSucc 871650616211,
    Int.ofNat 7104709918686, Int.negSucc 3150020297042, Int.ofNat 1638564707150, Int.negSucc 4267007282255, Int.ofNat 4205081490569, Int.ofNat 1133883298309, Int.negSucc 6477668958187, Int.ofNat 5615340638275,
    Int.ofNat 260697176252, Int.negSucc 4549119034034, Int.ofNat 3929547000693, Int.negSucc 458949187305, Int.negSucc 2126915365276, Int.ofNat 2069392501623, Int.negSucc 557007997162, Int.negSucc 454876132459,
    Int.ofNat 525833914156, Int.negSucc 533328048967, Int.ofNat 657946715653, Int.negSucc 130347423448, Int.negSucc 744990737906, Int.ofNat 884403434255, Int.negSucc 191990199604, Int.negSucc 560413455447,
    Int.ofNat 723986511909, Int.negSucc 227265754611, Int.negSucc 359392580021, Int.ofNat 501663202207, Int.negSucc 258424350451, Int.ofNat 39306011398, Int.ofNat 147246542838, Int.negSucc 197066993187,
    Int.ofNat 121926384998, Int.negSucc 99546474769, Int.ofNat 33218617635, Int.negSucc 22695451302, Int.ofNat 4786794645, Int.negSucc 2979107747, Int.ofNat 410961887, Int.negSucc 245009504
]
]

private def bx_HH_4_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 2465570519151296591, Int.negSucc 4469322868988463032, Int.ofNat 3092365243510051610, Int.negSucc 893385655067431074, Int.negSucc 1816282002738144086, Int.ofNat 4457268059819386818, Int.negSucc 6319041011548377707, Int.ofNat 6845813251414577608,
    Int.negSucc 5908633897232560708, Int.ofNat 3888909989190515252, Int.negSucc 1510981625091158776, Int.negSucc 483286644309770011, Int.ofNat 1635240451842116164, Int.negSucc 1893808122291483428, Int.ofNat 1530785257655631862, Int.negSucc 933972243291899783,
    Int.ofNat 411270977519319286, Int.negSucc 98289285457917138, Int.negSucc 20374834169727506, Int.ofNat 29685522065363289, Int.negSucc 8453020114656747, Int.negSucc 4409387033641210, Int.ofNat 4378704430983803, Int.negSucc 238607158380845,
    Int.negSucc 1601823689111333, Int.ofNat 805127911117900, Int.ofNat 347773476246963, Int.negSucc 542390417152459, Int.ofNat 99692978107545, Int.ofNat 212047241607024, Int.negSucc 149457510736683, Int.negSucc 34676888051672,
    Int.ofNat 88716268780686, Int.negSucc 15761382376856, Int.negSucc 48632962392778, Int.ofNat 36922927983503, Int.ofNat 9022416898159, Int.negSucc 29155958436083, Int.ofNat 15407371167273, Int.ofNat 3279520619655,
    Int.negSucc 7173736173685, Int.ofNat 2573764748872, Int.negSucc 1716708923219, Int.ofNat 4440429722975, Int.negSucc 3773686943685, Int.negSucc 1963909344611, Int.ofNat 6771787728419, Int.negSucc 5073411464584,
    Int.negSucc 955926699075, Int.ofNat 4805924258083, Int.negSucc 3644102295150, Int.ofNat 73831761808, Int.ofNat 2294248370047, Int.negSucc 2045976776767, Int.ofNat 380357132423, Int.ofNat 584437889889,
    Int.negSucc 553293236635, Int.ofNat 526096414171, Int.negSucc 545181348645, Int.ofNat 81156729473, Int.ofNat 715387906323, Int.negSucc 927023785492, Int.ofNat 149220998303, Int.ofNat 701408390448,
    Int.negSucc 691251487918, Int.ofNat 104438715015, Int.ofNat 362511852285, Int.negSucc 463040075939, Int.ofNat 296529669760, Int.ofNat 24503484921, Int.negSucc 160489159479, Int.ofNat 164397039561,
    Int.negSucc 154414970380, Int.ofNat 65336994565, Int.negSucc 47552563278, Int.ofNat 12144554999, Int.negSucc 7814415126, Int.ofNat 1288940366, Int.negSucc 778794182, Int.ofNat 83474344
],
  [
    Int.ofNat 1097118120425879545, Int.negSucc 2499715404273119408, Int.ofNat 3356135899199645471, Int.negSucc 4569558214915946963, Int.ofNat 5800731579155230250, Int.negSucc 6616231367970832283, Int.ofNat 6627049750064716762, Int.negSucc 5664202665144589838,
    Int.ofNat 3888909989190515252, Int.negSucc 1755178423241121454, Int.negSucc 172409462223909686, Int.ofNat 1452553605663559194, Int.negSucc 1928332676742449592, Int.ofNat 1739295528825073837, Int.negSucc 1199263485220709617, Int.ofNat 625574957366211124,
    Int.negSucc 214775257041210674, Int.ofNat 12406994576460880, Int.ofNat 38582333915036133, Int.negSucc 23166666435677124, Int.ofNat 1226186495838857, Int.ofNat 6240502036041559, Int.negSucc 3230817004947094, Int.negSucc 819655346040284,
    Int.ofNat 1669693678688691, Int.negSucc 440032375582925, Int.negSucc 541436536417442, Int.ofNat 479076698345436, Int.ofNat 15098831137928, Int.negSucc 238703742166549, Int.ofNat 109841886131593, Int.ofNat 65147292532405,
    Int.negSucc 83165800688908, Int.negSucc 2284784380643, Int.ofNat 53929334337530, Int.negSucc 29158098658152, Int.negSucc 16493641184424, Int.ofNat 29369299616337, Int.negSucc 11667211025661, Int.negSucc 5503672634869,
    Int.ofNat 6963558744529, Int.negSucc 2085234492073, Int.ofNat 1994119940313, Int.negSucc 4649700867458, Int.ofNat 3040656205553, Int.ofNat 3008634351127, Int.negSucc 7018451935573, Int.ofNat 4299984991042,
    Int.ofNat 1907253130031, Int.negSucc 4988004845638, Int.ofNat 3172412201289, Int.ofNat 472556799391, Int.negSucc 2453039755826, Int.ofNat 1780503258208, Int.negSucc 167316935435, Int.negSucc 590679822504,
    Int.ofNat 517499417625, Int.negSucc 532189538372, Int.ofNat 596575724660, Int.ofNat 40577221292, Int.negSucc 879414806568, Int.ofNat 810152036482, Int.ofNat 18130081162, Int.negSucc 667140120364,
    Int.ofNat 649365302480, Int.negSucc 97571805047, Int.negSucc 428177888015, Int.ofNat 493784732652, Int.negSucc 201066284468, Int.negSucc 13681678948, Int.ofNat 163234377654, Int.negSucc 196382577514,
    Int.ofNat 110919713332, Int.negSucc 87835526045, Int.ofNat 27468083628, Int.negSucc 18456715499, Int.ofNat 3644098368, Int.negSucc 2248134142, Int.ofNat 287324347, Int.negSucc 171169098
],
  [
    Int.negSucc 2945892875245726465, Int.ofNat 5987774056142514392, Int.negSucc 6221927404382672387, Int.ofNat 6440401384799323260, Int.negSucc 6421296597111636057, Int.ofNat 5944640767456462540, Int.negSucc 4890997957309014038, Int.ofNat 3325347844576318524,
    Int.negSucc 1510981625091158776, Int.negSucc 172409462223909686, Int.ofNat 1375977200923053807, Int.negSucc 1919951092552211752, Int.ofNat 1850296894213252146, Int.negSucc 1389067912776432676, Int.ofNat 814822033146362975, Int.negSucc 343279306384200417,
    Int.ofNat 66363998450084773, Int.ofNat 35841203871860582, Int.negSucc 38161664675796508, Int.ofNat 11990504866796158, Int.ofNat 4780205697616660, Int.negSucc 6319531391120904, Int.ofNat 1490458229223049, Int.ofNat 1678983978694027,
    Int.negSucc 1459465075189823, Int.ofNat 9121033679692, Int.ofNat 665926617222165, Int.negSucc 356878627967336, Int.negSucc 131022163485593, Int.ofNat 241450258674024, Int.negSucc 58302200326996, Int.negSucc 90711377773754,
    Int.ofNat 69750997148891, Int.ofNat 21628199903081, Int.negSucc 55746486760353, Int.ofNat 18814162849286, Int.ofNat 23654266466782, Int.negSucc 27981961910979, Int.ofNat 7147983002514, Int.ofNat 7578929028161,
    Int.negSucc 6404587591556, Int.ofNat 1482912328434, Int.negSucc 2266237432230, Int.ofNat 4659472197095, Int.negSucc 2207209285338, Int.negSucc 3975730972837, Int.ofNat 7024443288402, Int.negSucc 3364233898830,
    Int.negSucc 2697424793453, Int.ofNat 5038300414029, Int.negSucc 2661201199045, Int.negSucc 918895054152, Int.ofNat 2520623718688, Int.negSucc 1657835165757, Int.negSucc 14840047695, Int.ofNat 696498747663,
    Int.negSucc 543893012399, Int.ofNat 538582146861, Int.negSucc 456303748007, Int.negSucc 143994368511, Int.ofNat 830824128601, Int.negSucc 794599129926, Int.negSucc 65224637367, Int.ofNat 791584850636,
    Int.negSucc 611155943576, Int.negSucc 44759572899, Int.ofNat 443151380153, Int.negSucc 432532547104, Int.ofNat 229364997636, Int.ofNat 72020962589, Int.negSucc 183979275009, Int.ofNat 157765603239,
    Int.negSucc 140846588946, Int.ofNat 55048437479, Int.negSucc 39114599833, Int.ofNat 9285676767, Int.negSucc 5894977860, Int.ofNat 896590156, Int.negSucc 539144370, Int.ofNat 52326195
],
  [
    Int.ofNat 2926221370750711712, Int.negSucc 5801131943185313975, Int.ofNat 5619272542483689810, Int.negSucc 5234122190679159195, Int.ofNat 4561330035798078450, Int.negSucc 3555634088365588245, Int.ofNat 2261561545264476734, Int.negSucc 835607904833368035,
    Int.negSucc 483286644309770011, Int.ofNat 1452553605663559194, Int.negSucc 1919951092552211752, Int.ofNat 1883753326836466775, Int.negSucc 1485930026929300362, Int.ofNat 942776404927466782, Int.negSucc 452271623511972289, Int.ofNat 126602934235358990,
    Int.ofNat 22175061868827450, Int.negSucc 49078689615233991, Int.ofNat 25331945578889231, Int.negSucc 565682028617561, Int.negSucc 7928831633119673, Int.ofNat 4673955622520792, Int.ofNat 404871799514238, Int.negSucc 2102230695785011,
    Int.ofNat 973917451599385, Int.ofNat 410124301381870, Int.negSucc 682205637050914, Int.ofNat 183910483268488, Int.ofNat 228787719224128, Int.negSucc 213627892801516, Int.negSucc 878659350999, Int.ofNat 106454775589143,
    Int.negSucc 48059682664897, Int.negSucc 40314324959202, Int.ofNat 53101676380531, Int.negSucc 6472169164684, Int.negSucc 29492564728943, Int.ofNat 24908141923292, Int.negSucc 2309081831151, Int.negSucc 8978690735913,
    Int.ofNat 5439554569597, Int.negSucc 1075880794676, Int.ofNat 2750443718565, Int.negSucc 4635973391436, Int.ofNat 1078110030568, Int.ofNat 5060112700847, Int.negSucc 6885517789050, Int.ofNat 2231502420434,
    Int.ofNat 3657781111876, Int.negSucc 4980612275350, Int.ofNat 1980973107652, Int.ofNat 1488600900908, Int.negSucc 2595143623442, Int.ofNat 1302113868324, Int.ofNat 268670826309, Int.negSucc 686871270632,
    Int.ofNat 489300024624, Int.negSucc 516823000759, Int.ofNat 478890118562, Int.ofNat 258734488514, Int.negSucc 987848933471, Int.ofNat 663258796159, Int.ofNat 273966207059, Int.negSucc 753795883254,
    Int.ofNat 518686486302, Int.ofNat 64629321680, Int.negSucc 486931368955, Int.ofNat 461876317351, Int.negSucc 126867238925, Int.negSucc 73586645998, Int.ofNat 175483612033, Int.negSucc 190307551308,
    Int.ofNat 96653440310, Int.negSucc 73899637125, Int.ofNat 21283926775, Int.negSucc 14027432569, Int.ofNat 2540271183, Int.negSucc 1552571351, Int.ofNat 179085377, Int.negSucc 106886244
],
  [
    Int.negSucc 1763863392822758564, Int.ofNat 3422901866947444628, Int.negSucc 3103373765598821099, Int.ofNat 2561278860285414942, Int.negSucc 1805454315749315945, Int.ofNat 885150088282538765, Int.ofNat 95716712500056347, Int.negSucc 987985024754640648,
    Int.ofNat 1635240451842116164, Int.negSucc 1928332676742449592, Int.ofNat 1850296894213252146, Int.negSucc 1485930026929300362, Int.ofNat 987734715796668819, Int.negSucc 514433879115616614, Int.ofNat 173542877602563995, Int.ofNat 4648262895052725,
    Int.negSucc 54417117947197901, Int.ofNat 37883893331312322, Int.negSucc 8514826706197579, Int.negSucc 7265734571735312, Int.ofNat 7662006405742754, Int.negSucc 1954258164503140, Int.negSucc 1897634929929852, Int.ofNat 1951136247082575,
    Int.negSucc 307969034821669, Int.negSucc 719573125326439, Int.ofNat 570220771097273, Int.ofNat 14266813478051, Int.negSucc 287197954084523, Int.ofNat 154335425421389, Int.ofNat 59061444749578, Int.negSucc 107453031207718,
    Int.ofNat 19299118835397, Int.ofNat 55348652918224, Int.negSucc 44797554003303, Int.negSucc 7144027213691, Int.ofNat 33242694854775, Int.negSucc 19900385914338, Int.negSucc 2661363293571, Int.ofNat 9764441859141,
    Int.negSucc 4231314857716, Int.ofNat 761443563523, Int.negSucc 3198642636143, Int.ofNat 4231665904817, Int.ofNat 216812237732, Int.negSucc 5922395550966, Int.ofNat 6348036482216, Int.negSucc 896653304996,
    Int.negSucc 4350201077904, Int.ofNat 4661874127366, Int.negSucc 1237974300268, Int.negSucc 1905900623604, Int.ofNat 2481174538718, Int.negSucc 1063458581846, Int.negSucc 420003687112, Int.ofNat 740624587326,
    Int.negSucc 510490673674, Int.ofNat 536573217621, Int.negSucc 309215258662, Int.negSucc 417454191771, Int.ofNat 904986918336, Int.negSucc 567058694748, Int.negSucc 316637564360, Int.ofNat 834313788282,
    Int.negSucc 470489111478, Int.negSucc 214941056097, Int.ofNat 509359212765, Int.negSucc 373417540681, Int.ofNat 142745988859, Int.ofNat 120221822886, Int.negSucc 202321131557, Int.ofNat 145552478042,
    Int.negSucc 123062046502, Int.ofNat 43691387494, Int.negSucc 30214677534, Int.ofNat 6536607281, Int.negSucc 4089405842, Int.ofNat 559277898, Int.negSucc 335265701, Int.ofNat 28448991
],
  [
    Int.ofNat 398797202670232111, Int.negSucc 708895702624961615, Int.ofNat 449534502511511694, Int.negSucc 42444391281138578, Int.negSucc 467056280210550081, Int.ofNat 1007176379432905256, Int.negSucc 1484708680809882092, Int.ofNat 1803575648324448793,
    Int.negSucc 1893808122291483428, Int.ofNat 1739295528825073837, Int.negSucc 1389067912776432676, Int.ofNat 942776404927466782, Int.negSucc 514433879115616614, Int.ofNat 191214708132908483, Int.negSucc 7344073217112855, Int.negSucc 55765062204450527,
    Int.ofNat 47101784696022148, Int.negSucc 16677072268645528, Int.negSucc 4767806356475859, Int.ofNat 9651265199976333, Int.negSucc 4741945788780370, Int.negSucc 788696569292126, Int.ofNat 2535086933106446, Int.negSucc 1272839793989437,
    Int.negSucc 361437234605122, Int.ofNat 831655408222962, Int.negSucc 343510280679611, Int.negSucc 197164505701199, Int.ofNat 288817124342701, Int.negSucc 70348141559819, Int.negSucc 105594042002642, Int.ofNat 91062907493331,
    Int.ofNat 12990948882330, Int.negSucc 63622205991457, Int.ofNat 31045436333973, Int.ofNat 20284487586656, Int.negSucc 33744684295825, Int.ofNat 13263582523828, Int.ofNat 7058758518368, Int.negSucc 9461752755650,
    Int.ofNat 2738655080912, Int.negSucc 773635266411, Int.ofNat 3741935816078, Int.negSucc 3682823194075, Int.negSucc 1691179457372, Int.ofNat 6695105832710, Int.negSucc 5574454594449, Int.negSucc 499962488532,
    Int.ofNat 5047412969967, Int.negSucc 4218434288991, Int.ofNat 404707167419, Int.ofNat 2363694745375, Int.negSucc 2400733921498, Int.ofNat 645243326627, Int.ofNat 669578197236, Int.negSucc 706613885882,
    Int.ofNat 445574731116, Int.negSucc 474449229178, Int.ofNat 281505137308, Int.ofNat 505690863497, Int.negSucc 1017769834066, Int.ofNat 422939225792, Int.ofNat 545199590871, Int.negSucc 783100939848,
    Int.ofNat 321951202981, Int.ofNat 245524396925, Int.negSucc 515745275244, Int.ofNat 396214247397, Int.negSucc 39754410059, Int.negSucc 133598319114, Int.ofNat 179826010059, Int.negSucc 176911649609,
    Int.ofNat 79676591885, Int.negSucc 58637055925, Int.ofNat 15258827281, Int.negSucc 9847389098, Int.ofNat 1596482333, Int.negSucc 967510550, Int.ofNat 97419392, Int.negSucc 58581249
],
  [
    Int.ofNat 528364296215730865, Int.negSucc 1101876869828938245, Int.ofNat 1228559758136028641, Int.negSucc 1410614531510186086, Int.ofNat 1605813189071326520, Int.negSucc 1760746153275724463, Int.ofNat 1821248461765067342, Int.negSucc 1747741130363328843,
    Int.ofNat 1530785257655631862, Int.negSucc 1199263485220709617, Int.ofNat 814822033146362975, Int.negSucc 452271623511972289, Int.ofNat 173542877602563995, Int.negSucc 7344073217112855, Int.negSucc 55795480567840800, Int.ofNat 51834673086436395,
    Int.negSucc 22658126124356340, Int.negSucc 1781088061774389, Int.ofNat 10500083687807099, Int.negSucc 7248040499101557, Int.ofNat 876031255718255, Int.ofNat 2550571615712508, Int.negSucc 2183719562705537, Int.ofNat 313970413158644,
    Int.ofNat 831965866376714, Int.negSucc 710251109285173, Int.ofNat 55810814135192, Int.ofNat 318720749229535, Int.negSucc 228318927876025, Int.negSucc 22469580181695, Int.ofNat 129006232672610, Int.negSucc 57723841481761,
    Int.negSucc 43541708517798, Int.ofNat 62461026762811, Int.negSucc 12715582929319, Int.negSucc 31208929161902, Int.ofNat 30707368026531, Int.negSucc 5564041141783, Int.negSucc 10435820099709, Int.ofNat 8324407379989,
    Int.negSucc 1407676673713, Int.ofNat 1079556967356, Int.negSucc 4099105566135, Int.ofNat 2589096170983, Int.ofNat 3283018541101, Int.negSucc 7044230590566, Int.ofNat 4314647608821, Int.ofNat 2041310063884,
    Int.negSucc 5357287190528, Int.ofNat 3430135853221, Int.ofNat 473379248666, Int.negSucc 2621013058034, Int.ofNat 2051561684031, Int.negSucc 310363156496, Int.negSucc 745450793827, Int.ofNat 687678313516,
    Int.negSucc 456595306939, Int.ofNat 499153836577, Int.negSucc 89528686166, Int.negSucc 703735117667, Int.ofNat 887057396833, Int.negSucc 233966850089, Int.negSucc 569516953930, Int.ofNat 788246660622,
    Int.negSucc 261549589946, Int.negSucc 382480351742, Int.ofNat 539040546949, Int.negSucc 281061104153, Int.ofNat 41458292320, Int.ofNat 161592046967, Int.negSucc 210365035792, Int.ofNat 127215260630,
    Int.negSucc 101706911531, Int.ofNat 32219730783, Int.negSucc 21643519848, Int.ofNat 4168467490, Int.negSucc 2570479248, Int.ofNat 306189350, Int.negSucc 183777484, Int.ofNat 12987838
],
  [
    Int.negSucc 844915870845788232, Int.ofNat 1696740617238975148, Int.negSucc 1711629129257223190, Int.ofNat 1718071619750251520, Int.negSucc 1692516956389934399, Int.ofNat 1610395142975379559, Int.negSucc 1454363627347625645, Int.ofNat 1222649240105577831,
    Int.negSucc 933972243291899783, Int.ofNat 625574957366211124, Int.negSucc 343279306384200417, Int.ofNat 126602934235358990, Int.ofNat 4648262895052725, Int.negSucc 55765062204450527, Int.ofNat 51834673086436395, Int.negSucc 24836864723865031,
    Int.ofNat 187993691337711, Int.ofNat 10629688753136127, Int.negSucc 9019880474396990, Int.ofNat 2559858144752975, Int.ofNat 2117082691589475, Int.negSucc 2828530448241321, Int.ofNat 1111795258753988, Int.ofNat 562794815017150,
    Int.negSucc 958899789364016, Int.ofNat 397008578967710, Int.ofNat 210551489289847, Int.negSucc 344491038595905, Int.ofNat 118221959637086, Int.ofNat 102153660084350, Int.negSucc 122046030609339, Int.ofNat 13138030826695,
    Int.ofNat 65571828739331, Int.negSucc 50544455741799, Int.negSucc 7524545517379, Int.ofNat 37653667968997, Int.negSucc 23771672288001, Int.negSucc 2304110280695, Int.ofNat 12175555342179, Int.negSucc 6220880756575,
    Int.ofNat 202957436491, Int.negSucc 1692659766262, Int.ofNat 4245115550620, Int.negSucc 1279340926603, Int.negSucc 4756328881501, Int.ofNat 7016057098223, Int.negSucc 2809290047443, Int.negSucc 3380964343658,
    Int.ofNat 5452487158524, Int.negSucc 2552529592078, Int.negSucc 1289614527732, Int.ofNat 2796921296260, Int.negSucc 1778635871084, Int.negSucc 93590158090, Int.ofNat 928329689462, Int.negSucc 633087034674,
    Int.ofNat 398443611881, Int.negSucc 384292515303, Int.negSucc 8847368888, Int.ofNat 737423154378, Int.negSucc 908157238298, Int.ofNat 88643473158, Int.ofNat 776021996516, Int.negSucc 714663747852,
    Int.ofNat 65854669026, Int.ofNat 417959195641, Int.negSucc 494232101513, Int.ofNat 292241835982, Int.ofNat 51380062229, Int.negSucc 184692907427, Int.ofNat 172950652792, Int.negSucc 155486103980,
    Int.ofNat 61205238859, Int.negSucc 43282432863, Int.ofNat 9951831523, Int.negSucc 6287088186, Int.ofNat 885010044, Int.negSucc 533564775, Int.ofNat 44793480, Int.negSucc 27448266
]
]

private def bx_HH_4_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 720771338801918271, Int.negSucc 1428837683313639115, Int.ofNat 1388542276970601433, Int.negSucc 1315053667173742131, Int.ofNat 1202026401165556663, Int.negSucc 1046286166148798200, Int.ofNat 851883704590563024, Int.negSucc 632616735958201996,
    Int.ofNat 411270977519319286, Int.negSucc 214775257041210674, Int.ofNat 66363998450084773, Int.ofNat 22175061868827450, Int.negSucc 54417117947197901, Int.ofNat 47101784696022148, Int.negSucc 22658126124356340, Int.ofNat 187993691337711,
    Int.ofNat 10591767760332246, Int.negSucc 9905682913893243, Int.ofNat 3775224847487805, Int.ofNat 1544298842466704, Int.negSucc 3165260189027466, Int.ofNat 1832509163687160, Int.ofNat 128547662243420, Int.negSucc 1036482879092228,
    Int.ofNat 728349468845814, Int.negSucc 8580342092854, Int.negSucc 371977426766893, Int.ofNat 267426566089112, Int.ofNat 10955017845539, Int.negSucc 146746126860881, Int.ofNat 84498418043783, Int.ofNat 33058993686950,
    Int.negSucc 73392874096780, Int.ofNat 29235402100669, Int.ofNat 26195354001914, Int.negSucc 38171983492168, Int.ofNat 14058293755826, Int.ofNat 9009159248830, Int.negSucc 11981913708609, Int.ofNat 3719562031647,
    Int.ofNat 290406197653, Int.ofNat 2558395301794, Int.negSucc 3951491694828, Int.negSucc 550942584407, Int.ofNat 6110995140474, Int.negSucc 6395217645880, Int.ofNat 924314529947, Int.ofNat 4678047470044,
    Int.negSucc 5098401330659, Int.ofNat 1366227173755, Int.ofNat 2078214515168, Int.negSucc 2764842864903, Int.ofNat 1217760302968, Int.ofNat 455759171959, Int.negSucc 895311037323, Int.ofNat 543163928721,
    Int.negSucc 389953917822, Int.ofNat 391971999532, Int.ofNat 200570193923, Int.negSucc 932373220060, Int.ofNat 724862476528, Int.ofNat 180175584701, Int.negSucc 763865475142, Int.ofNat 619159201696,
    Int.ofNat 3908912435, Int.negSucc 511731144944, Int.ofNat 510468419754, Int.negSucc 158909127196, Int.negSucc 63747901078, Int.ofNat 188020436220, Int.negSucc 204106435053, Int.ofNat 103607074588,
    Int.negSucc 78331146715, Int.ofNat 21688208728, Int.negSucc 14144463495, Int.ofNat 2355103194, Int.negSucc 1434915417, Int.ofNat 142510798, Int.negSucc 86447386, Int.ofNat 4718737
],
  [
    Int.negSucc 432286545314804710, Int.ofNat 848734207107213375, Int.negSucc 801357000138047319, Int.ofNat 723320282123346084, Int.negSucc 617446952290158674, Int.ofNat 489938513935399914, Int.negSucc 351245146839369100, Int.ofNat 215534435371306429,
    Int.negSucc 98289285457917138, Int.ofNat 12406994576460880, Int.ofNat 35841203871860582, Int.negSucc 49078689615233991, Int.ofNat 37883893331312322, Int.negSucc 16677072268645528, Int.negSucc 1781088061774389, Int.ofNat 10629688753136127,
    Int.negSucc 9905682913893243, Int.ofNat 4214118952811948, Int.ofNat 1157881086811853, Int.negSucc 3284760833365148, Int.ofNat 2347650948565839, Int.negSucc 318962561558740, Int.negSucc 974744408721930, Int.ofNat 980048245697076,
    Int.negSucc 273631431364434, Int.negSucc 307200634224422, Int.ofNat 380401894324904, Int.negSucc 117568108455204, Int.negSucc 118448150620053, Int.ofNat 142729329159243, Int.negSucc 26149966317163, Int.negSucc 68354248987789,
    Int.ofNat 63660032946191, Int.negSucc 2259254239401, Int.negSucc 39245668149303, Int.ofNat 32105297570785, Int.negSucc 2802275514223, Int.negSucc 13564740535586, Int.ofNat 9948356513892, Int.negSucc 1186082846313,
    Int.negSucc 261509255450, Int.negSucc 3348034553572, Int.ofNat 3060605879686, Int.ofNat 2464840221415, Int.negSucc 6881519812946, Int.ofNat 5171903992258, Int.ofNat 1042280427661, Int.negSucc 5431250594077,
    Int.ofNat 4348547059761, Int.negSucc 209144826093, Int.negSucc 2611556940102, Int.ofNat 2526974876746, Int.negSucc 787681398203, Int.negSucc 731498487235, Int.ofNat 954227395169, Int.negSucc 486074054456,
    Int.ofNat 355245917827, Int.negSucc 218531361129, Int.negSucc 374183981190, Int.ofNat 879604112373, Int.negSucc 611477557028, Int.negSucc 301842546952, Int.ofNat 889308091224, Int.negSucc 519673427197,
    Int.negSucc 216867917633, Int.ofNat 542650766673, Int.negSucc 408699491149, Int.ofNat 155115550410, Int.ofNat 133010547739, Int.negSucc 217239813856, Int.ofNat 153656170133, Int.negSucc 127142377030,
    Int.ofNat 43001046446, Int.negSucc 29214118732, Int.ofNat 5771700596, Int.negSucc 3575717930, Int.ofNat 419201118, Int.negSucc 253363626, Int.ofNat 16528441, Int.negSucc 10570238
],
  [
    Int.ofNat 182506284179462680, Int.negSucc 354164144957083366, Int.ofNat 322523914607729457, Int.negSucc 272896729369039812, Int.ofNat 210153886366785440, Int.negSucc 141200027616113650, Int.ofNat 74405481992298151, Int.negSucc 18295358317532945,
    Int.negSucc 20374834169727506, Int.ofNat 38582333915036133, Int.negSucc 38161664675796508, Int.ofNat 25331945578889231, Int.negSucc 8514826706197579, Int.negSucc 4767806356475859, Int.ofNat 10500083687807099, Int.negSucc 9019880474396990,
    Int.ofNat 3775224847487805, Int.ofNat 1157881086811853, Int.negSucc 3307050506123897, Int.ofNat 2608829771404482, Int.negSucc 644331657992019, Int.negSucc 857048982688653, Int.ofNat 1132328740577461, Int.negSucc 518268939306253,
    Int.negSucc 183451821098580, Int.ofNat 436162319375896, Int.negSucc 247986929148558, Int.negSucc 46664202950305, Int.ofNat 168992747825739, Int.negSucc 92640294683325, Int.negSucc 35115609572868, Int.ofNat 82309638444273,
    Int.negSucc 38279908136699, Int.negSucc 23776625736403, Int.ofNat 43377629907008, Int.negSucc 20470907069415, Int.negSucc 7508113127737, Int.ofNat 14867557748235, Int.negSucc 6444093163408, Int.negSucc 730892278065,
    Int.negSucc 628423277931, Int.ofNat 3935857674899, Int.negSucc 1598661428761, Int.negSucc 4481550416378, Int.ofNat 7156906142844, Int.negSucc 3401781999428, Int.negSucc 2994242599785, Int.ofNat 5873931145484,
    Int.negSucc 3248905537831, Int.negSucc 1048502785381, Int.ofNat 3008495214134, Int.negSucc 2156884350936, Int.ofNat 152490164744, Int.ofNat 1014484633985, Int.negSucc 818047789966, Int.ofNat 358024199361,
    Int.negSucc 308735600205, Int.ofNat 174422731404, Int.ofNat 522437487881, Int.negSucc 1000745945301, Int.ofNat 390119256386, Int.ofNat 598427322738, Int.negSucc 823593297145, Int.ofNat 320667262798,
    Int.ofNat 286088776432, Int.negSucc 561902479555, Int.ofNat 410648742838, Int.negSucc 21460311358, Int.negSucc 156836742145, Int.ofNat 193107038839, Int.negSucc 182225628967, Int.ofNat 77112185818,
    Int.negSucc 55209196839, Int.ofNat 13018361064, Int.negSucc 8254560608, Int.ofNat 1141869979, Int.negSucc 691757217, Int.ofNat 53609038, Int.negSucc 33530878, Int.ofNat 1229507
],
  [
    Int.negSucc 44427184648492858, Int.ofNat 83938439585687110, Int.negSucc 69950259845655332, Int.ofNat 49100112677681984, Int.negSucc 24811794401990948, Int.ofNat 1244258187245676, Int.ofNat 17468861056373014, Int.negSucc 28186377616759549,
    Int.ofNat 29685522065363289, Int.negSucc 23166666435677124, Int.ofNat 11990504866796158, Int.negSucc 565682028617561, Int.negSucc 7265734571735312, Int.ofNat 9651265199976333, Int.negSucc 7248040499101557, Int.ofNat 2559858144752975,
    Int.ofNat 1544298842466704, Int.negSucc 3284760833365148, Int.ofNat 2608829771404482, Int.negSucc 762185082503370, Int.negSucc 771639930117982, Int.ofNat 1203889208643671, Int.negSucc 697560736863602, Int.negSucc 49693063440695,
    Int.ofNat 442192012647176, Int.negSucc 353665912020406, Int.ofNat 46137378868303, Int.ofNat 160418342860994, Int.negSucc 148004209591280, Int.ofNat 16041383187693, Int.ofNat 78819993559396, Int.negSucc 70191583637755,
    Int.ofNat 3986509344560, Int.ofNat 42281221057166, Int.negSucc 37495581796192, Int.ofNat 5935486867201, Int.ofNat 14866956894601, Int.negSucc 13047109201588, Int.ofNat 2559617027749, Int.ofNat 1498072485444,
    Int.ofNat 1838528223384, Int.negSucc 3773992766132, Int.negSucc 546854730861, Int.ofNat 6129961530460, Int.negSucc 6439796369648, Int.ofNat 1111444495206, Int.ofNat 4671907310453, Int.negSucc 5528781080988,
    Int.ofNat 1752634335686, Int.ofNat 2089492184832, Int.negSucc 3010574303702, Int.ofNat 1518973094609, Int.ofNat 310100173500, Int.negSucc 1061115151099, Int.ofNat 735407250294, Int.negSucc 319390065079,
    Int.ofNat 296231160270, Int.ofNat 43944350898, Int.negSucc 738891501547, Int.ofNat 839235838357, Int.negSucc 131725576616, Int.negSucc 659987234879, Int.ofNat 808668073822, Int.negSucc 202621406175,
    Int.negSucc 465090657670, Int.ofNat 577144295832, Int.negSucc 261306172550, Int.ofNat 2656763399, Int.ofNat 189807787497, Int.negSucc 223863001722, Int.ofNat 123828922214, Int.negSucc 94941028040,
    Int.ofNat 26977590258, Int.negSucc 17636263223, Int.ofNat 2882824386, Int.negSucc 1760645116, Int.ofNat 161455106, Int.negSucc 99492533, Int.ofNat 4440857, Int.negSucc 3139810
],
  [
    Int.negSucc 1873247575388026, Int.ofNat 5013934618193942, Int.negSucc 8440191018319241, Int.ofNat 12980218440834615, Int.negSucc 17161422462787020, Int.ofNat 19466463125669409, Int.negSucc 18791531387051728, Int.ofNat 14864150135440657,
    Int.negSucc 8453020114656747, Int.ofNat 1226186495838857, Int.ofNat 4780205697616660, Int.negSucc 7928831633119673, Int.ofNat 7662006405742754, Int.negSucc 4741945788780370, Int.ofNat 876031255718255, Int.ofNat 2117082691589475,
    Int.negSucc 3165260189027466, Int.ofNat 2347650948565839, Int.negSucc 644331657992019, Int.negSucc 771639930117982, Int.ofNat 1223438918597669, Int.negSucc 790024950696595, Int.ofNat 49689505595507, Int.ofNat 423265940724391,
    Int.negSucc 424096992890851, Int.ofNat 135160797703952, Int.ofNat 127690026341696, Int.negSucc 183282357792234, Int.ofNat 71022668047428, Int.ofNat 55968666001600, Int.negSucc 89729821895652, Int.ofNat 36443954570664,
    Int.ofNat 28500819650910, Int.negSucc 47660253968958, Int.ofNat 23066778447910, Int.ofNat 7954471077015, Int.negSucc 17526705497376, Int.ofNat 8547572411203, Int.ofNat 828497680108, Int.negSucc 1082191951987,
    Int.negSucc 3132654272430, Int.ofNat 2830436305858, Int.ofNat 2881698848268, Int.negSucc 7085408349796, Int.ofNat 4989819241257, Int.ofNat 1289826221058, Int.negSucc 5736944468213, Int.ofNat 4693799517387,
    Int.negSucc 233339036777, Int.negSucc 2895461237389, Int.ofNat 2791697959849, Int.negSucc 919770330017, Int.negSucc 790234386572, Int.ofNat 1166953208684, Int.negSucc 557070444885, Int.ofNat 206308822807,
    Int.negSucc 185461423355, Int.negSucc 170618155868, Int.ofNat 782964009635, Int.negSucc 805217935578, Int.negSucc 84634716805, Int.ofNat 891336820416, Int.negSucc 683432801252, Int.negSucc 63482195906,
    Int.ofNat 517581719215, Int.negSucc 502334706982, Int.ofNat 245265968350, Int.ofNat 106467528058, Int.negSucc 220129029459, Int.ofNat 174938945500, Int.negSucc 147232521825, Int.ofNat 51194223745,
    Int.negSucc 34809328346, Int.ofNat 6747120632, Int.negSucc 4178388391, Int.ofNat 452456428, Int.negSucc 276469071, Int.ofNat 14865262, Int.negSucc 10060343, Int.ofNat 170800
],
  [
    Int.ofNat 4987595736823063, Int.negSucc 9935477765176658, Int.ofNat 9712578380751395, Int.negSucc 9041430285436544, Int.ofNat 7619429022183019, Int.negSucc 5276177509813155, Int.ofNat 2127817755610508, Int.ofNat 1352226018654682,
    Int.negSucc 4409387033641210, Int.ofNat 6240502036041559, Int.negSucc 6319531391120904, Int.ofNat 4673955622520792, Int.negSucc 1954258164503140, Int.negSucc 788696569292126, Int.ofNat 2550571615712508, Int.negSucc 2828530448241321,
    Int.ofNat 1832509163687160, Int.negSucc 318962561558740, Int.negSucc 857048982688653, Int.ofNat 1203889208643671, Int.negSucc 790024950696595, Int.ofNat 86032624832088, Int.ofNat 405430982610021, Int.negSucc 461681322994051,
    Int.ofNat 202104393463477, Int.ofNat 87763703365631, Int.negSucc 198818894590301, Int.ofNat 118442521902277, Int.ofNat 22889378832888, Int.negSucc 94822402979949, Int.ofNat 65803519272105, Int.ofNat 6086249618091,
    Int.negSucc 48578620992703, Int.ofNat 38987862752318, Int.negSucc 4781037651502, Int.negSucc 17260789672962, Int.ofNat 15196457635817, Int.negSucc 3125377754299, Int.negSucc 2508680005508, Int.negSucc 533287490216,
    Int.ofNat 3794842352307, Int.negSucc 840161975547, Int.negSucc 5268685519269, Int.ofNat 7110482643478, Int.negSucc 2632871564714, Int.negSucc 3656006042336, Int.ofNat 6151895700161, Int.negSucc 3186821322930,
    Int.negSucc 1409557645470, Int.ofNat 3324201163047, Int.negSucc 2220297940754, Int.ofNat 114293743071, Int.ofNat 1112686149924, Int.negSucc 973128758010, Int.ofNat 379613033303, Int.negSucc 184259511796,
    Int.ofNat 161614382171, Int.ofNat 383742748439, Int.negSucc 957719011792, Int.ofNat 545134575157, Int.ofNat 433792675381, Int.negSucc 856314475681, Int.ofNat 500661939524, Int.ofNat 178653044766,
    Int.negSucc 602232067381, Int.ofNat 493354834027, Int.negSucc 76820646780, Int.negSucc 136267116543, Int.ofNat 209946439686, Int.negSucc 202733579220, Int.ofNat 88473287427, Int.negSucc 63272522835,
    Int.ofNat 14631172726, Int.negSucc 9244224880, Int.ofNat 1181563791, Int.negSucc 720133297, Int.ofNat 46299536, Int.negSucc 30295461, Int.ofNat 673046, Int.negSucc 639956
],
  [
    Int.ofNat 175845998399452, Int.negSucc 500940332595393, Int.ofNat 947307518951954, Int.negSucc 1671827069144021, Int.ofNat 2606154609235770, Int.negSucc 3598304193935135, Int.ofNat 4407880962585705, Int.negSucc 4747464232314499,
    Int.ofNat 4378704430983803, Int.negSucc 3230817004947094, Int.ofNat 1490458229223049, Int.ofNat 404871799514238, Int.negSucc 1897634929929852, Int.ofNat 2535086933106446, Int.negSucc 2183719562705537, Int.ofNat 1111795258753988,
    Int.ofNat 128547662243420, Int.negSucc 974744408721930, Int.ofNat 1132328740577461, Int.negSucc 697560736863602, Int.ofNat 49689505595507, Int.ofNat 405430982610021, Int.negSucc 473128353693080, Int.ofNat 237619924547112,
    Int.ofNat 56667405173871, Int.negSucc 201614764261222, Int.ofNat 152469072082833, Int.negSucc 10842589574198, Int.negSucc 88926025614241, Int.ofNat 87044422871378, Int.negSucc 19093765077024, Int.negSucc 41040721092593,
    Int.ofNat 50092503270246, Int.negSucc 19789064570011, Int.negSucc 11675036285351, Int.ofNat 19940968249407, Int.negSucc 9281048544823, Int.negSucc 1501289493332, Int.ofNat 2260968615522, Int.ofNat 2312012394528,
    Int.negSucc 3293763377229, Int.negSucc 1811858457631, Int.ofNat 6857021157781, Int.negSucc 5798150371990, Int.negSucc 148732176972, Int.ofNat 5389384278000, Int.negSucc 5522751444137, Int.ofNat 1315277809764,
    Int.ofNat 2615233300838, Int.negSucc 3242921363939, Int.ofNat 1443536843458, Int.ofNat 452634883790, Int.negSucc 1229385781239, Int.ofNat 876490275683, Int.negSucc 250287960247, Int.ofNat 123072974193,
    Int.ofNat 27539424232, Int.negSucc 583004143117, Int.ofNat 841398981378, Int.negSucc 309934114719, Int.negSucc 575141884599, Int.ofNat 914357386761, Int.negSucc 332879286261, Int.negSucc 431113531541,
    Int.ofNat 620843243817, Int.negSucc 332586401865, Int.ofNat 44931711350, Int.ofNat 196349749189, Int.negSucc 240655437050, Int.ofNat 137968855682, Int.negSucc 105394204909, Int.ofNat 29353598270,
    Int.negSucc 19051074775, Int.ofNat 2878055048, Int.negSucc 1759389429, Int.ofNat 134582437, Int.negSucc 85855985, Int.ofNat 2421674, Int.negSucc 2076169, Int.negSucc 9233
],
  [
    Int.negSucc 1582111892024327, Int.ofNat 3168063722190445, Int.negSucc 3167175721283515, Int.ofNat 3123448376644775, Int.negSucc 2976195164168105, Int.ofNat 2651418444926555, Int.negSucc 2085769051780494, Int.ofNat 1260528347905849,
    Int.negSucc 238607158380845, Int.negSucc 819655346040284, Int.ofNat 1678983978694027, Int.negSucc 2102230695785011, Int.ofNat 1951136247082575, Int.negSucc 1272839793989437, Int.ofNat 313970413158644, Int.ofNat 562794815017150,
    Int.negSucc 1036482879092228, Int.ofNat 980048245697076, Int.negSucc 518268939306253, Int.negSucc 49693063440695, Int.ofNat 423265940724391, Int.negSucc 461681322994051, Int.ofNat 237619924547112, Int.ofNat 45079837661293,
    Int.negSucc 200527404610829, Int.ofNat 172069170245518, Int.negSucc 37396285239742, Int.negSucc 78249779924968, Int.ofNat 99800602897269, Int.negSucc 41846205331025, Int.negSucc 28125586301473, Int.ofNat 55186181993574,
    Int.negSucc 33968107133429, Int.negSucc 2190496951413, Int.ofNat 20926630643415, Int.negSucc 15755997378916, Int.ofNat 2092855681920, Int.ofNat 3737443259960, Int.negSucc 300978912535, Int.negSucc 3666726050230,
    Int.ofNat 1526713383619, Int.ofNat 4606600457873, Int.negSucc 7356743188695, Int.ofNat 3526143728023, Int.ofNat 2960895760281, Int.negSucc 6283304350728, Int.ofNat 4203409997961, Int.ofNat 622448132163,
    Int.negSucc 3498732266751, Int.ofNat 2798133365857, Int.negSucc 594253191752, Int.negSucc 1038731702877, Int.ofNat 1292009584956, Int.negSucc 566710794579, Int.ofNat 72665243807, Int.negSucc 73128558004,
    Int.negSucc 115773056772, Int.ofNat 697863981021, Int.negSucc 854140725158, Int.ofNat 16932896318, Int.ofNat 882699559258, Int.negSucc 768941079560, Int.ofNat 23236774965, Int.ofNat 511699007651,
    Int.negSucc 568363366555, Int.ofNat 298430930731, Int.ofNat 99491403570, Int.negSucc 230042001092, Int.ofNat 191058503551, Int.negSucc 159606809552, Int.ofNat 54337063669, Int.negSucc 36518313497,
    Int.ofNat 6541423408, Int.negSucc 4033032035, Int.ofNat 365936798, Int.negSucc 229230154, Int.ofNat 8042473, Int.negSucc 6358371, Int.negSucc 12594, Int.negSucc 67160
]
]

private def bx_HH_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 306692709930415, Int.negSucc 568834888997191, Int.ofNat 434231045176754, Int.negSucc 207642797925876, Int.negSucc 108017498143994, Int.ofNat 497655923047875, Int.negSucc 923864409326999, Int.ofNat 1321781988855776,
    Int.negSucc 1601823689111333, Int.ofNat 1669693678688691, Int.negSucc 1459465075189823, Int.ofNat 973917451599385, Int.negSucc 307969034821669, Int.negSucc 361437234605122, Int.ofNat 831965866376714, Int.negSucc 958899789364016,
    Int.ofNat 728349468845814, Int.negSucc 273631431364434, Int.negSucc 183451821098580, Int.ofNat 442192012647176, Int.negSucc 424096992890851, Int.ofNat 202104393463477, Int.ofNat 56667405173871, Int.negSucc 200527404610829,
    Int.ofNat 178365515567086, Int.negSucc 51534134439823, Int.negSucc 68966922298751, Int.ofNat 106028833653627, Int.negSucc 59023089340645, Int.negSucc 14414278906935, Int.ofNat 55297731871835, Int.negSucc 45375494613075,
    Int.ofNat 8853015278536, Int.ofNat 18470904183546, Int.negSucc 20851698339250, Int.ofNat 7564487560424, Int.ofNat 3173094085570, Int.negSucc 2989348835832, Int.negSucc 2220502282750, Int.ofNat 3389882210210,
    Int.ofNat 1463399364930, Int.negSucc 6795260925027, Int.ofNat 6265342472387, Int.negSucc 279413259747, Int.negSucc 5276398218138, Int.ofNat 6024447110593, Int.negSucc 2069875202690, Int.negSucc 2453855638924,
    Int.ofNat 3657749141982, Int.negSucc 1879594451184, Int.negSucc 321421088158, Int.ofNat 1303302410542, Int.negSucc 1020607302569, Int.ofNat 347340844619, Int.negSucc 40058489113, Int.ofNat 44271503042,
    Int.ofNat 344197074189, Int.negSucc 880941974221, Int.ofNat 571374585720, Int.ofNat 367139216493, Int.negSucc 876393575352, Int.ofNat 590297648421, Int.ofNat 142196875123, Int.negSucc 647094535589,
    Int.ofNat 544200028673, Int.negSucc 96268560128, Int.negSucc 139233098224, Int.ofNat 227783231272, Int.negSucc 216831769323, Int.ofNat 92395042388, Int.negSucc 64950841920, Int.ofNat 13870503538,
    Int.negSucc 8673832086, Int.ofNat 932353787, Int.negSucc 577126682, Int.ofNat 24828177, Int.negSucc 18407946, Int.ofNat 15615, Int.negSucc 221068, Int.negSucc 6099
],
  [
    Int.ofNat 559329021513421, Int.negSucc 1131641270227386, Int.ofNat 1167129371572268, Int.negSucc 1214539969921218, Int.ofNat 1255597161674402, Int.negSucc 1264646728751865, Int.ofNat 1210735211451108, Int.negSucc 1063903468497580,
    Int.ofNat 805127911117900, Int.negSucc 440032375582925, Int.ofNat 9121033679692, Int.ofNat 410124301381870, Int.negSucc 719573125326439, Int.ofNat 831655408222962, Int.negSucc 710251109285173, Int.ofNat 397008578967710,
    Int.negSucc 8580342092854, Int.negSucc 307200634224422, Int.ofNat 436162319375896, Int.negSucc 353665912020406, Int.ofNat 135160797703952, Int.ofNat 87763703365631, Int.negSucc 201614764261222, Int.ofNat 172069170245518,
    Int.negSucc 51534134439823, Int.negSucc 65369970105686, Int.ofNat 108046454538827, Int.negSucc 69410817295541, Int.negSucc 3436350726069, Int.ofNat 52764129465510, Int.negSucc 52894558866386, Int.ofNat 19228982050375,
    Int.ofNat 13916691964037, Int.negSucc 23793925037076, Int.ofNat 13227983615329, Int.ofNat 718145998103, Int.negSucc 4943035248917, Int.ofNat 238894264292, Int.ofNat 3728009116543, Int.negSucc 1399709651657,
    Int.negSucc 4584372497523, Int.ofNat 7417493984189, Int.negSucc 3633401665677, Int.negSucc 2915758052735, Int.ofNat 6399365053194, Int.negSucc 4573158742490, Int.negSucc 220052306134, Int.ofNat 3547192478380,
    Int.negSucc 3211601672881, Int.ofNat 849152028644, Int.ofNat 933537301876, Int.negSucc 1367760509658, Int.ofNat 850796554530, Int.negSucc 122688690372, Int.negSucc 62032241338, Int.ofNat 94546596891,
    Int.negSucc 512293118456, Int.ofNat 793517670087, Int.negSucc 337693335897, Int.negSucc 571989745473, Int.ofNat 971962932029, Int.negSucc 368184181012, Int.negSucc 455753747876, Int.ofNat 664843066146,
    Int.negSucc 361803625757, Int.ofNat 46086391568, Int.ofNat 217328418625, Int.negSucc 257838539994, Int.ofNat 143274436886, Int.negSucc 106778660890, Int.ofNat 27414364635, Int.negSucc 17495098906,
    Int.ofNat 2228706824, Int.negSucc 1371101491, Int.ofNat 71604168, Int.negSucc 50440158, Int.ofNat 206927, Int.negSucc 689734, Int.negSucc 19275, Int.ofNat 0
],
  [
    Int.negSucc 328095454000195, Int.ofNat 642948324638444, Int.negSucc 602002700996154, Int.ofNat 529588786258567, Int.negSucc 421184740835538, Int.ofNat 273346171931408, Int.negSucc 87434158267477, Int.negSucc 126815512334254,
    Int.ofNat 347773476246963, Int.negSucc 541436536417442, Int.ofNat 665926617222165, Int.negSucc 682205637050914, Int.ofNat 570220771097273, Int.negSucc 343510280679611, Int.ofNat 55810814135192, Int.ofNat 210551489289847,
    Int.negSucc 371977426766893, Int.ofNat 380401894324904, Int.negSucc 247986929148558, Int.ofNat 46137378868303, Int.ofNat 127690026341696, Int.negSucc 198818894590301, Int.ofNat 152469072082833, Int.negSucc 37396285239742,
    Int.negSucc 68966922298751, Int.ofNat 108046454538827, Int.negSucc 72852352288996, Int.ofNat 2804013963907, Int.ofNat 50061684553150, Int.negSucc 57050665234794, Int.ofNat 27351775692556, Int.ofNat 8504546379201,
    Int.negSucc 24758630883535, Int.ofNat 17949155434525, Int.negSucc 2828116695735, Int.negSucc 5414811628323, Int.ofNat 2840280381535, Int.ofNat 2869464924614, Int.negSucc 3298531174823, Int.negSucc 1938567542397,
    Int.ofNat 6974151637334, Int.negSucc 6215400661707, Int.ofNat 114597212313, Int.ofNat 5553590646573, Int.negSucc 6218103155498, Int.ofNat 2346993022077, Int.ofNat 2343359156477, Int.negSucc 4045105302088,
    Int.ofNat 2252519741078, Int.ofNat 235272372671, Int.negSucc 1429877357310, Int.ofNat 1262743220666, Int.negSucc 422015081758, Int.negSucc 83238776073, Int.ofNat 60513403138, Int.negSucc 160392532011,
    Int.ofNat 656237731866, Int.negSucc 804363122221, Int.negSucc 17206196849, Int.ofNat 922078313072, Int.negSucc 791474590160, Int.ofNat 5167861574, Int.ofNat 558740119945, Int.negSucc 609812741097,
    Int.ofNat 302498202666, Int.ofNat 126474533865, Int.negSucc 254356178362, Int.ofNat 200151148534, Int.negSucc 161295049065, Int.ofNat 50416755340, Int.negSucc 33063855497, Int.ofNat 5002314168,
    Int.negSucc 3075221873, Int.ofNat 193620001, Int.negSucc 130957312, Int.ofNat 1029097, Int.negSucc 2042674, Int.negSucc 57827, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 133570519217890, Int.ofNat 277252111882773, Int.negSucc 306544627366141, Int.ofNat 352549018137450, Int.negSucc 409979831452125, Int.ofNat 470856300602053, Int.negSucc 523298753700100, Int.ofNat 552582031127486,
    Int.negSucc 542390417152459, Int.ofNat 479076698345436, Int.negSucc 356878627967336, Int.ofNat 183910483268488, Int.ofNat 14266813478051, Int.negSucc 197164505701199, Int.ofNat 318720749229535, Int.negSucc 344491038595905,
    Int.ofNat 267426566089112, Int.negSucc 117568108455204, Int.negSucc 46664202950305, Int.ofNat 160418342860994, Int.negSucc 183282357792234, Int.ofNat 118442521902277, Int.negSucc 10842589574198, Int.negSucc 78249779924968,
    Int.ofNat 106028833653627, Int.negSucc 69410817295541, Int.ofNat 2804013963907, Int.ofNat 48950847811711, Int.negSucc 59015695696293, Int.ofNat 32403521521529, Int.ofNat 3919957865743, Int.negSucc 24476520239249,
    Int.ofNat 21590436821488, Int.negSucc 6515338101234, Int.negSucc 4638579432731, Int.ofNat 4928955255504, Int.ofNat 1040053372648, Int.negSucc 4074865207743, Int.ofNat 438302691746, Int.ofNat 5448745556447,
    Int.negSucc 7364314025074, Int.ofNat 3067532641493, Int.ofNat 3652164382305, Int.negSucc 6744832693737, Int.ofNat 4504557365991, Int.ofNat 373463926652, Int.negSucc 3832977445880, Int.ofNat 3496940886883,
    Int.negSucc 893063765720, Int.negSucc 1104772962337, Int.ofNat 1467822142833, Int.negSucc 853948369181, Int.ofNat 177805556160, Int.ofNat 114023396558, Int.negSucc 99180346048, Int.ofNat 376161734108,
    Int.negSucc 811279463911, Int.ofNat 486332720146, Int.ofNat 436228686820, Int.negSucc 913192766254, Int.ofNat 574635069713, Int.ofNat 207317170836, Int.negSucc 713648839319, Int.ofNat 559092433619,
    Int.negSucc 62686920304, Int.negSucc 176655360842, Int.ofNat 246352539555, Int.negSucc 221725265938, Int.ofNat 86023051253, Int.negSucc 58459660415, Int.ofNat 10546143628, Int.negSucc 6513345747,
    Int.ofNat 492233931, Int.negSucc 322459319, Int.ofNat 3937094, Int.negSucc 5749751, Int.negSucc 164914, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 211355871366772, Int.negSucc 420948576481280, Int.ofNat 414505533441987, Int.negSucc 401328050515290, Int.ofNat 377389415800529, Int.negSucc 338576008207656, Int.ofNat 280331629096969, Int.negSucc 200454785650495,
    Int.ofNat 99692978107545, Int.ofNat 15098831137928, Int.negSucc 131022163485593, Int.ofNat 228787719224128, Int.negSucc 287197954084523, Int.ofNat 288817124342701, Int.negSucc 228318927876025, Int.ofNat 118221959637086,
    Int.ofNat 10955017845539, Int.negSucc 118448150620053, Int.ofNat 168992747825739, Int.negSucc 148004209591280, Int.ofNat 71022668047428, Int.ofNat 22889378832888, Int.negSucc 88926025614241, Int.ofNat 99800602897269,
    Int.negSucc 59023089340645, Int.negSucc 3436350726069, Int.ofNat 50061684553150, Int.negSucc 59015695696293, Int.ofNat 34105334201903, Int.ofNat 1544598426412, Int.negSucc 23840261892145, Int.ofNat 23894963534204,
    Int.negSucc 9603883454584, Int.negSucc 3510948773472, Int.ofNat 6259998616969, Int.negSucc 1034152035602, Int.negSucc 3912584965900, Int.ofNat 2430349562875, Int.ofNat 3468244894470, Int.negSucc 7340379115581,
    Int.ofNat 5366832919740, Int.ofNat 1039353411445, Int.negSucc 6193351931763, Int.ofNat 6088814147958, Int.negSucc 1850057502078, Int.negSucc 2655527865046, Int.ofNat 4176704328787, Int.negSucc 2356218719868,
    Int.negSucc 335944299107, Int.ofNat 1536168689629, Int.negSucc 1294432077006, Int.ofNat 579793263016, Int.ofNat 80585642759, Int.negSucc 224344801727, Int.ofNat 191582571913, Int.negSucc 509968462598,
    Int.ofNat 709355885849, Int.negSucc 213438208716, Int.negSucc 668709440519, Int.ofNat 985416827277, Int.negSucc 287245118469, Int.negSucc 565056163735, Int.ofNat 711932573092, Int.negSucc 330829061519,
    Int.negSucc 7895398121, Int.ofNat 254844771037, Int.negSucc 272793866810, Int.ofNat 135540757725, Int.negSucc 96468999813, Int.ofNat 20882313226, Int.negSucc 13027419840, Int.ofNat 1178996396,
    Int.negSucc 753639462, Int.ofNat 13017061, Int.negSucc 15401118, Int.negSucc 447625, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26314285524750, Int.ofNat 47478251719173, Int.negSucc 31857263842276, Int.ofNat 6131920150516, Int.ofNat 29284464701310, Int.negSucc 72667304937883, Int.ofNat 121266951566650, Int.negSucc 169972572830210,
    Int.ofNat 212047241607024, Int.negSucc 238703742166549, Int.ofNat 241450258674024, Int.negSucc 213627892801516, Int.ofNat 154335425421389, Int.negSucc 70348141559819, Int.negSucc 22469580181695, Int.ofNat 102153660084350,
    Int.negSucc 146746126860881, Int.ofNat 142729329159243, Int.negSucc 92640294683325, Int.ofNat 16041383187693, Int.ofNat 55968666001600, Int.negSucc 94822402979949, Int.ofNat 87044422871378, Int.negSucc 41846205331025,
    Int.negSucc 14414278906935, Int.ofNat 52764129465510, Int.negSucc 57050665234794, Int.ofNat 32403521521529, Int.ofNat 1544598426412, Int.negSucc 23543950569275, Int.ofNat 24780298633016, Int.negSucc 11617855844034,
    Int.negSucc 2389736447729, Int.ofNat 6944925474629, Int.negSucc 2598864472131, Int.negSucc 3209111610791, Int.ofNat 3734665727019, Int.ofNat 1510627659564, Int.negSucc 6761181597642, Int.ofNat 6811834395103,
    Int.negSucc 1498501256155, Int.negSucc 4827227744899, Int.ofNat 7018471539980, Int.negSucc 3916640972081, Int.negSucc 1060023915011, Int.ofNat 4123449065857, Int.negSucc 3650789270554, Int.ofNat 808554470264,
    Int.ofNat 1377495556486, Int.negSucc 1652480263993, Int.ofNat 932251903930, Int.negSucc 99036679898, Int.negSucc 255191863316, Int.ofNat 172663283658, Int.negSucc 247281503537, Int.ofNat 639755421202,
    Int.negSucc 663014336970, Int.negSucc 190611650700, Int.ofNat 1014986290404, Int.negSucc 732158850705, Int.negSucc 148918992759, Int.ofNat 665956111225, Int.negSucc 607868857673, Int.ofNat 239168890856,
    Int.ofNat 193545381439, Int.negSucc 290765470431, Int.ofNat 195738715726, Int.negSucc 148037261820, Int.ofNat 38810750577, Int.negSucc 24599309122, Int.ofNat 2664816896, Int.negSucc 1672981655,
    Int.ofNat 38797523, Int.negSucc 39299407, Int.negSucc 1157652, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90081334797526, Int.ofNat 181419332528244, Int.negSucc 185016274303544, Int.ofNat 189708658739383, Int.negSucc 193904966090369, Int.ofNat 194922415611315, Int.negSucc 189977165715947, Int.ofNat 175634987373912,
    Int.negSucc 149457510736683, Int.ofNat 109841886131593, Int.negSucc 58302200326996, Int.negSucc 878659350999, Int.ofNat 59061444749578, Int.negSucc 105594042002642, Int.ofNat 129006232672610, Int.negSucc 122046030609339,
    Int.ofNat 84498418043783, Int.negSucc 26149966317163, Int.negSucc 35115609572868, Int.ofNat 78819993559396, Int.negSucc 89729821895652, Int.ofNat 65803519272105, Int.negSucc 19093765077024, Int.negSucc 28125586301473,
    Int.ofNat 55297731871835, Int.negSucc 52894558866386, Int.ofNat 27351775692556, Int.ofNat 3919957865743, Int.negSucc 23840261892145, Int.ofNat 24780298633016, Int.negSucc 12311703657744, Int.negSucc 1522166057460,
    Int.ofNat 7218637115453, Int.negSucc 3694727946432, Int.negSucc 2400797720595, Int.ofNat 4213630129409, Int.negSucc 110572775891, Int.negSucc 5796125367265, Int.ofNat 7513902666328, Int.negSucc 3427103989860,
    Int.negSucc 3071487131761, Int.ofNat 7063553681883, Int.negSucc 5564613445770, Int.ofNat 640526515521, Int.ofNat 3449092750199, Int.negSucc 4325132205285, Int.ofNat 2086879475044, Int.ofNat 746340003199,
    Int.negSucc 1822819451055, Int.ofNat 1272657140157, Int.negSucc 393434798230, Int.negSucc 95419859536, Int.ofNat 232110622435, Int.negSucc 220016491659, Int.ofNat 442428349483, Int.negSucc 729173047499,
    Int.ofNat 279344366470, Int.ofNat 640281408719, Int.negSucc 939483040521, Int.ofNat 413327789790, Int.ofNat 388510446464, Int.negSucc 783245443776, Int.ofNat 512306292598, Int.ofNat 38075905691,
    Int.negSucc 248021905580, Int.ofNat 255823335565, Int.negSucc 210079956965, Int.ofNat 67616713109, Int.negSucc 43826343515, Int.ofNat 5690543998, Int.negSucc 3529369889, Int.ofNat 106396934,
    Int.negSucc 95628557, Int.negSucc 2855542, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 49964573273938, Int.negSucc 98129889535588, Int.ofNat 92482629324808, Int.negSucc 82754997717730, Int.ofNat 68387641240793, Int.negSucc 49100502691349, Int.ofNat 24829810379639, Int.ofNat 3683091366632,
    Int.negSucc 34676888051672, Int.ofNat 65147292532405, Int.negSucc 90711377773754, Int.ofNat 106454775589143, Int.negSucc 107453031207718, Int.ofNat 91062907493331, Int.negSucc 57723841481761, Int.ofNat 13138030826695,
    Int.ofNat 33058993686950, Int.negSucc 68354248987789, Int.ofNat 82309638444273, Int.negSucc 70191583637755, Int.ofNat 36443954570664, Int.ofNat 6086249618091, Int.negSucc 41040721092593, Int.ofNat 55186181993574,
    Int.negSucc 45375494613075, Int.ofNat 19228982050375, Int.ofNat 8504546379201, Int.negSucc 24476520239249, Int.ofNat 23894963534204, Int.negSucc 11617855844034, Int.negSucc 1522166057460, Int.ofNat 7282473936480,
    Int.negSucc 4426513218640, Int.negSucc 1800015285415, Int.ofNat 4379098535963, Int.negSucc 1246061658187, Int.negSucc 4606797186875, Int.ofNat 7692634774878, Int.negSucc 4890901562849, Int.negSucc 1330773141889,
    Int.ofNat 6369491997652, Int.negSucc 6651466511247, Int.ofNat 2430594992579, Int.ofNat 2371991257664, Int.negSucc 4445700315561, Int.ofNat 3215306882420, Int.negSucc 343307395455, Int.negSucc 1686998035756,
    Int.ofNat 1706443767085, Int.negSucc 777346803080, Int.ofNat 111405704114, Int.ofNat 268931214611, Int.negSucc 327074535695, Int.ofNat 291711053685, Int.negSucc 530146256782, Int.ofNat 550800521377,
    Int.ofNat 70621978860, Int.negSucc 832099759644, Int.ofNat 897596487509, Int.negSucc 56907925119, Int.negSucc 747205609542, Int.ofNat 726839314241, Int.negSucc 210455301479, Int.negSucc 122892155894,
    Int.ofNat 295614489193, Int.negSucc 273253801840, Int.ofNat 110190250973, Int.negSucc 73595345350, Int.ofNat 11490381851, Int.negSucc 7078885806, Int.ofNat 271611012, Int.negSucc 222105035,
    Int.negSucc 6724342, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 24077417282106, Int.negSucc 49422701386900, Int.ofNat 53294548873253, Int.negSucc 59272884795436, Int.ofNat 66917370364083, Int.negSucc 75136135727841, Int.ofNat 82738070250295, Int.negSucc 87894677107613,
    Int.ofNat 88716268780686, Int.negSucc 83165800688908, Int.ofNat 69750997148891, Int.negSucc 48059682664897, Int.ofNat 19299118835397, Int.ofNat 12990948882330, Int.negSucc 43541708517798, Int.ofNat 65571828739331,
    Int.negSucc 73392874096780, Int.ofNat 63660032946191, Int.negSucc 38279908136699, Int.ofNat 3986509344560, Int.ofNat 28500819650910, Int.negSucc 48578620992703, Int.ofNat 50092503270246, Int.negSucc 33968107133429,
    Int.ofNat 8853015278536, Int.ofNat 13916691964037, Int.negSucc 24758630883535, Int.ofNat 21590436821488, Int.negSucc 9603883454584, Int.negSucc 2389736447729, Int.ofNat 7218637115453, Int.negSucc 4426513218640,
    Int.negSucc 1580024318257, Int.ofNat 4577210368498, Int.negSucc 1895722354593, Int.negSucc 3745306082248, Int.ofNat 7586638041471, Int.negSucc 6034158763350, Int.ofNat 152701471070, Int.ofNat 5523465250537,
    Int.negSucc 7195024493014, Int.ofNat 4085363263413, Int.ofNat 1095557764617, Int.negSucc 4316802660114, Int.ofNat 4043246940368, Int.negSucc 1499039304768, Int.negSucc 1216847752422, Int.ofNat 2098303535939,
    Int.negSucc 1235336363285, Int.ofNat 263551426848, Int.ofNat 255257572738, Int.negSucc 361947064126, Int.ofNat 245690911114, Int.negSucc 338794290785, Int.ofNat 591164895751, Int.negSucc 390558223773,
    Int.negSucc 486189717666, Int.ofNat 1090039474826, Int.negSucc 525156370344, Int.negSucc 450890261203, Int.ofNat 793446520134, Int.negSucc 510470697056, Int.ofNat 87440557529, Int.ofNat 287094374117,
    Int.negSucc 320853327835, Int.ofNat 167390237337, Int.negSucc 116300984978, Int.ofNat 21949609485, Int.negSucc 13502663429, Int.ofNat 650226664, Int.negSucc 492795548, Int.negSucc 15129769,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33410896092308, Int.ofNat 66340968353694, Int.negSucc 65120305211765, Int.ofNat 62555098184447, Int.negSucc 58518366218447, Int.ofNat 52151976580408, Int.negSucc 43215743645808, Int.ofNat 31011998934135,
    Int.negSucc 15761382376856, Int.negSucc 2284784380643, Int.ofNat 21628199903081, Int.negSucc 40314324959202, Int.ofNat 55348652918224, Int.negSucc 63622205991457, Int.ofNat 62461026762811, Int.negSucc 50544455741799,
    Int.ofNat 29235402100669, Int.negSucc 2259254239401, Int.negSucc 23776625736403, Int.ofNat 42281221057166, Int.negSucc 47660253968958, Int.ofNat 38987862752318, Int.negSucc 19789064570011, Int.negSucc 2190496951413,
    Int.ofNat 18470904183546, Int.negSucc 23793925037076, Int.ofNat 17949155434525, Int.negSucc 6515338101234, Int.negSucc 3510948773472, Int.ofNat 6944925474629, Int.negSucc 3694727946432, Int.negSucc 1800015285415,
    Int.ofNat 4577210368498, Int.negSucc 2106146714589, Int.negSucc 3453858123562, Int.ofNat 7423524989642, Int.negSucc 6641332903411, Int.ofNat 1263284227505, Int.ofNat 4841834448846, Int.negSucc 7359676497036,
    Int.ofNat 5219010407952, Int.negSucc 180768163827, Int.negSucc 3971055234870, Int.ofNat 4565620411712, Int.negSucc 2396417875309, Int.negSucc 525204899119, Int.ofNat 2159191971993, Int.negSucc 1699586026131,
    Int.ofNat 483275694358, Int.ofNat 196102297996, Int.negSucc 288913330109, Int.ofNat 262928603396, Int.negSucc 312826675177, Int.ofNat 500299119881, Int.negSucc 560821180034, Int.negSucc 76023980974,
    Int.ofNat 916677806632, Int.negSucc 853975775182, Int.ofNat 47428357286, Int.ofNat 658266523953, Int.negSucc 778981841997, Int.ofNat 356475530580, Int.ofNat 201191186868, Int.negSucc 330279526239,
    Int.ofNat 235762420803, Int.negSucc 172551109972, Int.ofNat 39673582923, Int.negSucc 24497639535, Int.ofNat 1467142877, Int.negSucc 1045323890, Int.negSucc 32551929, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2917038622820, Int.ofNat 6726368717168, Int.negSucc 9172308919316, Int.ofNat 13348444131064, Int.negSucc 18908382869238, Int.ofNat 25861173251576, Int.negSucc 33531806804204, Int.ofNat 41533026017445,
    Int.negSucc 48632962392778, Int.ofNat 53929334337530, Int.negSucc 55746486760353, Int.ofNat 53101676380531, Int.negSucc 44797554003303, Int.ofNat 31045436333973, Int.negSucc 12715582929319, Int.negSucc 7524545517379,
    Int.ofNat 26195354001914, Int.negSucc 39245668149303, Int.ofNat 43377629907008, Int.negSucc 37495581796192, Int.ofNat 23066778447910, Int.negSucc 4781037651502, Int.negSucc 11675036285351, Int.ofNat 20926630643415,
    Int.negSucc 20851698339250, Int.ofNat 13227983615329, Int.negSucc 2828116695735, Int.negSucc 4638579432731, Int.ofNat 6259998616969, Int.negSucc 2598864472131, Int.negSucc 2400797720595, Int.ofNat 4379098535963,
    Int.negSucc 1895722354593, Int.negSucc 3453858123562, Int.ofNat 7353664887749, Int.negSucc 6750639446105, Int.ofNat 1939750676178, Int.ofNat 4207585091365, Int.negSucc 7335659158136, Int.ofNat 5842614139012,
    Int.negSucc 1272425118117, Int.negSucc 3311518839346, Int.ofNat 4824863073970, Int.negSucc 3108360035334, Int.ofNat 225127957244, Int.ofNat 1841741249920, Int.negSucc 2059338560930, Int.ofNat 921596362281,
    Int.ofNat 67949359551, Int.negSucc 256494242690, Int.ofNat 299362934302, Int.negSucc 377420405052, Int.ofNat 396329892729, Int.negSucc 493205963620, Int.ofNat 238967445227, Int.ofNat 495941168226,
    Int.negSucc 944625596396, Int.ofNat 586789793626, Int.ofNat 335257351577, Int.negSucc 913119694701, Int.ofNat 627461473779, Int.ofNat 19786843150, Int.negSucc 278090359809, Int.ofNat 305203115702,
    Int.negSucc 239524613197, Int.ofNat 67837442722, Int.negSucc 42274249759, Int.ofNat 3131512149, Int.negSucc 2121392601, Int.negSucc 67018677, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23516636678762, Int.negSucc 47158908551280, Int.ofNat 47454976824469, Int.negSucc 47787073248002, Int.ofNat 47839831305905, Int.negSucc 47287306177355, Int.ofNat 45591422027451, Int.negSucc 42336471067509,
    Int.ofNat 36922927983503, Int.negSucc 29158098658152, Int.ofNat 18814162849286, Int.negSucc 6472169164684, Int.negSucc 7144027213691, Int.ofNat 20284487586656, Int.negSucc 31208929161902, Int.ofNat 37653667968997,
    Int.negSucc 38171983492168, Int.ofNat 32105297570785, Int.negSucc 20470907069415, Int.ofNat 5935486867201, Int.ofNat 7954471077015, Int.negSucc 17260789672962, Int.ofNat 19940968249407, Int.negSucc 15755997378916,
    Int.ofNat 7564487560424, Int.ofNat 718145998103, Int.negSucc 5414811628323, Int.ofNat 4928955255504, Int.negSucc 1034152035602, Int.negSucc 3209111610791, Int.ofNat 4213630129409, Int.negSucc 1246061658187,
    Int.negSucc 3745306082248, Int.ofNat 7423524989642, Int.negSucc 6750639446105, Int.ofNat 2164294041259, Int.ofNat 3708101381978, Int.negSucc 7260065349973, Int.ofNat 6304755175688, Int.negSucc 2073780154455,
    Int.negSucc 2562002623652, Int.ofNat 4875519605220, Int.negSucc 3806593345908, Int.ofNat 928620551975, Int.ofNat 1428660390569, Int.negSucc 2251246268407, Int.ofNat 1479084881129, Int.negSucc 160696892165,
    Int.negSucc 351205150830, Int.ofNat 356674982516, Int.negSucc 371143120516, Int.ofNat 327573242347, Int.negSucc 388532617318, Int.ofNat 399349625257, Int.ofNat 61975162240, Int.negSucc 807699679433,
    Int.ofNat 971835900625, Int.negSucc 90536823759, Int.negSucc 831828928974, Int.ofNat 826655340137, Int.negSucc 250334803881, Int.negSucc 148258278305, Int.ofNat 357709787945, Int.negSucc 309466266162,
    Int.ofNat 109661907032, Int.negSucc 69373996789, Int.ofNat 6340224749, Int.negSucc 4121562768, Int.negSucc 132122536, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10978647484813, Int.ofNat 21485990060237, Int.negSucc 20165191111959, Int.ofNat 17838413081153, Int.negSucc 14535421001073, Int.ofNat 10122308302398, Int.negSucc 4651935330103, Int.negSucc 1809444202294,
    Int.ofNat 9022416898159, Int.negSucc 16493641184424, Int.ofNat 23654266466782, Int.negSucc 29492564728943, Int.ofNat 33242694854775, Int.negSucc 33744684295825, Int.ofNat 30707368026531, Int.negSucc 23771672288001,
    Int.ofNat 14058293755826, Int.negSucc 2802275514223, Int.negSucc 7508113127737, Int.ofNat 14866956894601, Int.negSucc 17526705497376, Int.ofNat 15196457635817, Int.negSucc 9281048544823, Int.ofNat 2092855681920,
    Int.ofNat 3173094085570, Int.negSucc 4943035248917, Int.ofNat 2840280381535, Int.ofNat 1040053372648, Int.negSucc 3912584965900, Int.ofNat 3734665727019, Int.negSucc 110572775891, Int.negSucc 4606797186875,
    Int.ofNat 7586638041471, Int.negSucc 6641332903411, Int.ofNat 1939750676178, Int.ofNat 3708101381978, Int.negSucc 7222820954186, Int.ofNat 6663879220551, Int.negSucc 2558817530685, Int.negSucc 2114732603985,
    Int.ofNat 4808212171599, Int.negSucc 4373974333955, Int.ofNat 1535780529599, Int.ofNat 1152893005984, Int.negSucc 2304311558969, Int.ofNat 1880960298133, Int.negSucc 468703165963, Int.negSucc 441385576412,
    Int.ofNat 445199684841, Int.negSucc 270735649609, Int.ofNat 278991716184, Int.negSucc 389354373446, Int.ofNat 444640919688, Int.negSucc 195700826176, Int.negSucc 543379326331, Int.ofNat 1074943456289,
    Int.negSucc 496398811600, Int.negSucc 520723698233, Int.ofNat 888735381515, Int.negSucc 568165552696, Int.ofNat 58761863020, Int.ofNat 368664887641, Int.negSucc 369094869084, Int.ofNat 167398737417,
    Int.negSucc 108224153384, Int.ofNat 12202690724, Int.negSucc 7670686264, Int.negSucc 249564791, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8476362934460, Int.ofNat 17356830324771, Int.negSucc 18201408799043, Int.ofNat 19770168082632, Int.negSucc 21605111702881, Int.ofNat 23873790653633, Int.negSucc 25999093000708, Int.ofNat 27988768963556,
    Int.negSucc 29155958436083, Int.ofNat 29369299616337, Int.negSucc 27981961910979, Int.ofNat 24908141923292, Int.negSucc 19900385914338, Int.ofNat 13263582523828, Int.negSucc 5564041141783, Int.negSucc 2304110280695,
    Int.ofNat 9009159248830, Int.negSucc 13564740535586, Int.ofNat 14867557748235, Int.negSucc 13047109201588, Int.ofNat 8547572411203, Int.negSucc 3125377754299, Int.negSucc 1501289493332, Int.ofNat 3737443259960,
    Int.negSucc 2989348835832, Int.ofNat 238894264292, Int.ofNat 2869464924614, Int.negSucc 4074865207743, Int.ofNat 2430349562875, Int.ofNat 1510627659564, Int.negSucc 5796125367265, Int.ofNat 7692634774878,
    Int.negSucc 6034158763350, Int.ofNat 1263284227505, Int.ofNat 4207585091365, Int.negSucc 7260065349973, Int.ofNat 6663879220551, Int.negSucc 2722116073053, Int.negSucc 2011824447557, Int.ofNat 4726554955345,
    Int.negSucc 4595320180625, Int.ofNat 2002164992732, Int.ofNat 930721516897, Int.negSucc 2286340266361, Int.ofNat 2024351811418, Int.negSucc 782759554003, Int.negSucc 338403194602, Int.ofNat 539313802068,
    Int.negSucc 223217705728, Int.ofNat 234563005544, Int.negSucc 456548601678, Int.ofNat 444502091880, Int.negSucc 254464776900, Int.negSucc 271758466377, Int.ofNat 909071350550, Int.negSucc 776948797064,
    Int.negSucc 53950127282, Int.ofNat 784284771892, Int.negSucc 861275597262, Int.ofNat 320230820377, Int.ofNat 311763460321, Int.negSucc 400763890695, Int.ofNat 240845571686, Int.negSucc 160397285762,
    Int.ofNat 22364130767, Int.negSucc 13682845768, Int.negSucc 451914622, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12365500406722, Int.negSucc 24715278354297, Int.ofNat 24481557408467, Int.negSucc 24140589399517, Int.ofNat 23423087780686, Int.negSucc 22393153301519, Int.ofNat 20723764247757, Int.negSucc 18495732932133,
    Int.ofNat 15407371167273, Int.negSucc 11667211025661, Int.ofNat 7147983002514, Int.negSucc 2309081831151, Int.negSucc 2661363293571, Int.ofNat 7058758518368, Int.negSucc 10435820099709, Int.ofNat 12175555342179,
    Int.negSucc 11981913708609, Int.ofNat 9948356513892, Int.negSucc 6444093163408, Int.ofNat 2559617027749, Int.ofNat 828497680108, Int.negSucc 2508680005508, Int.ofNat 2260968615522, Int.negSucc 300978912535,
    Int.negSucc 2220502282750, Int.ofNat 3728009116543, Int.negSucc 3298531174823, Int.ofNat 438302691746, Int.ofNat 3468244894470, Int.negSucc 6761181597642, Int.ofNat 7513902666328, Int.negSucc 4890901562849,
    Int.ofNat 152701471070, Int.ofNat 4841834448846, Int.negSucc 7335659158136, Int.ofNat 6304755175688, Int.negSucc 2558817530685, Int.negSucc 2011824447557, Int.ofNat 4693835839071, Int.negSucc 4565741376383,
    Int.ofNat 2288151456181, Int.ofNat 612941344296, Int.negSucc 2242188389126, Int.ofNat 2093923724526, Int.negSucc 1039936869031, Int.negSucc 61749373483, Int.ofNat 594703663919, Int.negSucc 350707638362,
    Int.ofNat 210287612520, Int.negSucc 446924285327, Int.ofNat 434346640072, Int.negSucc 242744539783, Int.negSucc 65006015995, Int.ofNat 616579111855, Int.negSucc 889528256615, Int.ofNat 427092643929,
    Int.ofNat 535130510745, Int.negSucc 1044777073483, Int.ofNat 592700964170, Int.ofNat 167469110533, Int.negSucc 385851542140, Int.ofNat 325649119125, Int.negSucc 225650282269, Int.ofNat 39084240369,
    Int.negSucc 23404867762, Int.negSucc 784904343, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4020694792648, Int.ofNat 7877980935648, Int.negSucc 7282318658218, Int.ofNat 6362886130738, Int.negSucc 5004468771904, Int.ofNat 3358931803372, Int.negSucc 1315430661260, Int.negSucc 871650616211,
    Int.ofNat 3279520619655, Int.negSucc 5503672634869, Int.ofNat 7578929028161, Int.negSucc 8978690735913, Int.ofNat 9764441859141, Int.negSucc 9461752755650, Int.ofNat 8324407379989, Int.negSucc 6220880756575,
    Int.ofNat 3719562031647, Int.negSucc 1186082846313, Int.negSucc 730892278065, Int.ofNat 1498072485444, Int.negSucc 1082191951987, Int.negSucc 533287490216, Int.ofNat 2312012394528, Int.negSucc 3666726050230,
    Int.ofNat 3389882210210, Int.negSucc 1399709651657, Int.negSucc 1938567542397, Int.ofNat 5448745556447, Int.negSucc 7340379115581, Int.ofNat 6811834395103, Int.negSucc 3427103989860, Int.negSucc 1330773141889,
    Int.ofNat 5523465250537, Int.negSucc 7359676497036, Int.ofNat 5842614139012, Int.negSucc 2073780154455, Int.negSucc 2114732603985, Int.ofNat 4726554955345, Int.negSucc 4565741376383, Int.ofNat 2382554787402,
    Int.ofNat 324428404020, Int.negSucc 2196686571211, Int.ofNat 2270657956152, Int.negSucc 1223885434649, Int.ofNat 162634135864, Int.ofNat 597603562711, Int.negSucc 577107848197, Int.ofNat 228509334979,
    Int.negSucc 299389217908, Int.ofNat 408323067727, Int.negSucc 301371995065, Int.ofNat 72435406966, Int.ofNat 373502506989, Int.negSucc 862925355879, Int.ofNat 775729021269, Int.ofNat 207360896749,
    Int.negSucc 1052718864098, Int.ofNat 822665074175, Int.negSucc 67045338768, Int.negSucc 310023336229, Int.ofNat 411944132429, Int.negSucc 300966384545, Int.ofNat 65209033094, Int.negSucc 38407988123,
    Int.negSucc 1308173906, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 2376566099628, Int.ofNat 4888487801801, Int.negSucc 5062791287278, Int.ofNat 5471459122553, Int.negSucc 5865466911125, Int.ofNat 6381343961504, Int.negSucc 6775021479540, Int.ofNat 7104709918686,
    Int.negSucc 7173736173685, Int.ofNat 6963558744529, Int.negSucc 6404587591556, Int.ofNat 5439554569597, Int.negSucc 4231314857716, Int.ofNat 2738655080912, Int.negSucc 1407676673713, Int.ofNat 202957436491,
    Int.ofNat 290406197653, Int.negSucc 261509255450, Int.negSucc 628423277931, Int.ofNat 1838528223384, Int.negSucc 3132654272430, Int.ofNat 3794842352307, Int.negSucc 3293763377229, Int.ofNat 1526713383619,
    Int.ofNat 1463399364930, Int.negSucc 4584372497523, Int.ofNat 6974151637334, Int.negSucc 7364314025074, Int.ofNat 5366832919740, Int.negSucc 1498501256155, Int.negSucc 3071487131761, Int.ofNat 6369491997652,
    Int.negSucc 7195024493014, Int.ofNat 5219010407952, Int.negSucc 1272425118117, Int.negSucc 2562002623652, Int.ofNat 4808212171599, Int.negSucc 4595320180625, Int.ofNat 2288151456181, Int.ofNat 324428404020,
    Int.negSucc 2176608868466, Int.ofNat 2464232869495, Int.negSucc 1338873048033, Int.ofNat 181995143334, Int.ofNat 574564742265, Int.negSucc 702859093004, Int.ofNat 281775949103, Int.negSucc 120260264292,
    Int.ofNat 356386270378, Int.negSucc 448502414084, Int.ofNat 172354264679, Int.ofNat 273335961788, Int.negSucc 766526588130, Int.ofNat 912557112929, Int.negSucc 116543740828, Int.negSucc 869443129331,
    Int.ofNat 963645920024, Int.negSucc 370368871942, Int.negSucc 168934346274, Int.ofNat 484089269461, Int.negSucc 379964523546, Int.ofNat 103966022829, Int.negSucc 60492581294, Int.negSucc 2093078249,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2228002495019, Int.negSucc 4508382585246, Int.ofNat 4377107756825, Int.negSucc 4339455520553, Int.ofNat 4094379617608, Int.negSucc 3917504743948, Int.ofNat 3507009053280, Int.negSucc 3150020297042,
    Int.ofNat 2573764748872, Int.negSucc 2085234492073, Int.ofNat 1482912328434, Int.negSucc 1075880794676, Int.ofNat 761443563523, Int.negSucc 773635266411, Int.ofNat 1079556967356, Int.negSucc 1692659766262,
    Int.ofNat 2558395301794, Int.negSucc 3348034553572, Int.ofNat 3935857674899, Int.negSucc 3773992766132, Int.ofNat 2830436305858, Int.negSucc 840161975547, Int.negSucc 1811858457631, Int.ofNat 4606600457873,
    Int.negSucc 6795260925027, Int.ofNat 7417493984189, Int.negSucc 6215400661707, Int.ofNat 3067532641493, Int.ofNat 1039353411445, Int.negSucc 4827227744899, Int.ofNat 7063553681883, Int.negSucc 6651466511247,
    Int.ofNat 4085363263413, Int.negSucc 180768163827, Int.negSucc 3311518839346, Int.ofNat 4875519605220, Int.negSucc 4373974333955, Int.ofNat 2002164992732, Int.ofNat 612941344296, Int.negSucc 2196686571211,
    Int.ofNat 2464232869495, Int.negSucc 1379383331764, Int.ofNat 97098216952, Int.ofNat 556056695861, Int.negSucc 641778806261, Int.ofNat 337346857678, Int.negSucc 70500171057, Int.ofNat 292007480745,
    Int.negSucc 572924342735, Int.ofNat 258092858993, Int.ofNat 276098705632, Int.negSucc 663941732491, Int.ofNat 865211084790, Int.negSucc 372372263576, Int.negSucc 544271158182, Int.ofNat 992953377369,
    Int.negSucc 696237251677, Int.ofNat 27871904842, Int.ofNat 522236138061, Int.negSucc 453094642854, Int.ofNat 158528634674, Int.negSucc 91476586347, Int.negSucc 3216193408, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 813778604448, Int.ofNat 1653701240029, Int.negSucc 1599786461085, Int.ofNat 1607507886582, Int.negSucc 1540471450919, Int.ofNat 1564905334018, Int.negSucc 1530544425684, Int.ofNat 1638564707150,
    Int.negSucc 1716708923219, Int.ofNat 1994119940313, Int.negSucc 2266237432230, Int.ofNat 2750443718565, Int.negSucc 3198642636143, Int.ofNat 3741935816078, Int.negSucc 4099105566135, Int.ofNat 4245115550620,
    Int.negSucc 3951491694828, Int.ofNat 3060605879686, Int.negSucc 1598661428761, Int.negSucc 546854730861, Int.ofNat 2881698848268, Int.negSucc 5268685519269, Int.ofNat 6857021157781, Int.negSucc 7356743188695,
    Int.ofNat 6265342472387, Int.negSucc 3633401665677, Int.ofNat 114597212313, Int.ofNat 3652164382305, Int.negSucc 6193351931763, Int.ofNat 7018471539980, Int.negSucc 5564613445770, Int.ofNat 2430594992579,
    Int.ofNat 1095557764617, Int.negSucc 3971055234870, Int.ofNat 4824863073970, Int.negSucc 3806593345908, Int.ofNat 1535780529599, Int.ofNat 930721516897, Int.negSucc 2242188389126, Int.ofNat 2270657956152,
    Int.negSucc 1338873048033, Int.ofNat 97098216952, Int.ofNat 550485074172, Int.negSucc 522515506706, Int.ofNat 370766938504, Int.negSucc 182360780929, Int.ofNat 241364765315, Int.negSucc 558545180012,
    Int.ofNat 327417530965, Int.ofNat 261904626386, Int.negSucc 583714100338, Int.ofNat 746936109738, Int.negSucc 536635276100, Int.negSucc 177797075031, Int.ofNat 920092393963, Int.negSucc 982726944481,
    Int.ofNat 257068413353, Int.ofNat 506076899624, Int.negSucc 508927940336, Int.ofNat 231343377277, Int.negSucc 132858851600, Int.negSucc 4747714078, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1663073944267, Int.negSucc 3342011177164, Int.ofNat 3407047334445, Int.negSucc 3509045378228, Int.ofNat 3647052815680, Int.negSucc 3834117731971, Int.ofNat 4022624665209, Int.negSucc 4267007282255,
    Int.ofNat 4440429722975, Int.negSucc 4649700867458, Int.ofNat 4659472197095, Int.negSucc 4635973391436, Int.ofNat 4231665904817, Int.negSucc 3682823194075, Int.ofNat 2589096170983, Int.negSucc 1279340926603,
    Int.negSucc 550942584407, Int.ofNat 2464840221415, Int.negSucc 4481550416378, Int.ofNat 6129961530460, Int.negSucc 7085408349796, Int.ofNat 7110482643478, Int.negSucc 5798150371990, Int.ofNat 3526143728023,
    Int.negSucc 279413259747, Int.negSucc 2915758052735, Int.ofNat 5553590646573, Int.negSucc 6744832693737, Int.ofNat 6088814147958, Int.negSucc 3916640972081, Int.ofNat 640526515521, Int.ofNat 2371991257664,
    Int.negSucc 4316802660114, Int.ofNat 4565620411712, Int.negSucc 3108360035334, Int.ofNat 928620551975, Int.ofNat 1152893005984, Int.negSucc 2286340266361, Int.ofNat 2093923724526, Int.negSucc 1223885434649,
    Int.ofNat 181995143334, Int.ofNat 556056695861, Int.negSucc 522515506706, Int.ofNat 380518051720, Int.negSucc 317085658928, Int.ofNat 216571496035, Int.negSucc 413972883263, Int.ofNat 368905696858,
    Int.ofNat 144969237863, Int.negSucc 522877110695, Int.ofNat 683525151648, Int.negSucc 625170936060, Int.ofNat 118311204783, Int.ofNat 782015701380, Int.negSucc 1170327723311, Int.ofNat 486644155812,
    Int.ofNat 420365631402, Int.negSucc 536546461033, Int.ofNat 323291173603, Int.negSucc 185384444093, Int.negSucc 6735129274, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2614541757765, Int.ofNat 5132377414204, Int.negSucc 5191021783971, Int.ofNat 5047586450950, Int.negSucc 5034999253657, Int.ofNat 4794823239965, Int.negSucc 4632919536048, Int.ofNat 4205081490569,
    Int.negSucc 3773686943685, Int.ofNat 3040656205553, Int.negSucc 2207209285338, Int.ofNat 1078110030568, Int.ofNat 216812237732, Int.negSucc 1691179457372, Int.ofNat 3283018541101, Int.negSucc 4756328881501,
    Int.ofNat 6110995140474, Int.negSucc 6881519812946, Int.ofNat 7156906142844, Int.negSucc 6439796369648, Int.ofNat 4989819241257, Int.negSucc 2632871564714, Int.negSucc 148732176972, Int.ofNat 2960895760281,
    Int.negSucc 5276398218138, Int.ofNat 6399365053194, Int.negSucc 6218103155498, Int.ofNat 4504557365991, Int.negSucc 1850057502078, Int.negSucc 1060023915011, Int.ofNat 3449092750199, Int.negSucc 4445700315561,
    Int.ofNat 4043246940368, Int.negSucc 2396417875309, Int.ofNat 225127957244, Int.ofNat 1428660390569, Int.negSucc 2304311558969, Int.ofNat 2024351811418, Int.negSucc 1039936869031, Int.ofNat 162634135864,
    Int.ofNat 574564742265, Int.negSucc 641778806261, Int.ofNat 370766938504, Int.negSucc 317085658928, Int.ofNat 210546440903, Int.negSucc 274941906404, Int.ofNat 383764126954, Int.negSucc 47172601109,
    Int.negSucc 471471234134, Int.ofNat 734514918075, Int.negSucc 671686790152, Int.ofNat 270383174146, Int.ofNat 626999827937, Int.negSucc 1223296582731, Int.ofNat 684889126196, Int.ofNat 260906041930,
    Int.negSucc 528595810296, Int.ofNat 432845291109, Int.negSucc 248583686398, Int.negSucc 9184267192, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 880243572223, Int.negSucc 1667294988521, Int.ofNat 1541646142845, Int.negSucc 1220714933617, Int.ofNat 866657494847, Int.negSucc 295816217011, Int.negSucc 302148163693, Int.ofNat 1133883298309,
    Int.negSucc 1963909344611, Int.ofNat 3008634351127, Int.negSucc 3975730972837, Int.ofNat 5060112700847, Int.negSucc 5922395550966, Int.ofNat 6695105832710, Int.negSucc 7044230590566, Int.ofNat 7016057098223,
    Int.negSucc 6395217645880, Int.ofNat 5171903992258, Int.negSucc 3401781999428, Int.ofNat 1111444495206, Int.ofNat 1289826221058, Int.negSucc 3656006042336, Int.ofNat 5389384278000, Int.negSucc 6283304350728,
    Int.ofNat 6024447110593, Int.negSucc 4573158742490, Int.ofNat 2346993022077, Int.ofNat 373463926652, Int.negSucc 2655527865046, Int.ofNat 4123449065857, Int.negSucc 4325132205285, Int.ofNat 3215306882420,
    Int.negSucc 1499039304768, Int.negSucc 525204899119, Int.ofNat 1841741249920, Int.negSucc 2251246268407, Int.ofNat 1880960298133, Int.negSucc 782759554003, Int.negSucc 61749373483, Int.ofNat 597603562711,
    Int.negSucc 702859093004, Int.ofNat 337346857678, Int.negSucc 182360780929, Int.ofNat 216571496035, Int.negSucc 274941906404, Int.ofNat 385939900174, Int.negSucc 196106591241, Int.negSucc 431740173097,
    Int.ofNat 861516130449, Int.negSucc 702662507935, Int.ofNat 275089216991, Int.ofNat 495264577585, Int.negSucc 1145571666420, Int.ofNat 830074741445, Int.ofNat 39022563450, Int.negSucc 484143793382,
    Int.ofNat 555460755756, Int.negSucc 320396751357, Int.negSucc 12041594764, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2336932326760, Int.negSucc 4715467657873, Int.ofNat 4857029451375, Int.negSucc 5077243269016, Int.ofNat 5370111308154, Int.negSucc 5724427686911, Int.ofNat 6089826828859, Int.negSucc 6477668958187,
    Int.ofNat 6771787728419, Int.negSucc 7018451935573, Int.ofNat 7024443288402, Int.negSucc 6885517789050, Int.ofNat 6348036482216, Int.negSucc 5574454594449, Int.ofNat 4314647608821, Int.negSucc 2809290047443,
    Int.ofNat 924314529947, Int.ofNat 1042280427661, Int.negSucc 2994242599785, Int.ofNat 4671907310453, Int.negSucc 5736944468213, Int.ofNat 6151895700161, Int.negSucc 5522751444137, Int.ofNat 4203409997961,
    Int.negSucc 2069875202690, Int.negSucc 220052306134, Int.ofNat 2343359156477, Int.negSucc 3832977445880, Int.ofNat 4176704328787, Int.negSucc 3650789270554, Int.ofNat 2086879475044, Int.negSucc 343307395455,
    Int.negSucc 1216847752422, Int.ofNat 2159191971993, Int.negSucc 2059338560930, Int.ofNat 1479084881129, Int.negSucc 468703165963, Int.negSucc 338403194602, Int.ofNat 594703663919, Int.negSucc 577107848197,
    Int.ofNat 281775949103, Int.negSucc 70500171057, Int.ofNat 241364765315, Int.negSucc 413972883263, Int.ofNat 383764126954, Int.negSucc 196106591241, Int.negSucc 416140292550, Int.ofNat 965444898382,
    Int.negSucc 725460923045, Int.ofNat 195959589389, Int.ofNat 406447586816, Int.negSucc 983141134745, Int.ofNat 916739392815, Int.negSucc 217509029067, Int.negSucc 410292986159, Int.ofNat 683446381090,
    Int.negSucc 397013365812, Int.negSucc 15182880354, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3415133161087, Int.ofNat 6758285712789, Int.negSucc 6779192913449, Int.ofNat 6646540203661, Int.negSucc 6575963310945, Int.ofNat 6325566573473, Int.negSucc 6076997910139, Int.ofNat 5615340638275,
    Int.negSucc 5073411464584, Int.ofNat 4299984991042, Int.negSucc 3364233898830, Int.ofNat 2231502420434, Int.negSucc 896653304996, Int.negSucc 499962488532, Int.ofNat 2041310063884, Int.negSucc 3380964343658,
    Int.ofNat 4678047470044, Int.negSucc 5431250594077, Int.ofNat 5873931145484, Int.negSucc 5528781080988, Int.ofNat 4693799517387, Int.negSucc 3186821322930, Int.ofNat 1315277809764, Int.ofNat 622448132163,
    Int.negSucc 2453855638924, Int.ofNat 3547192478380, Int.negSucc 4045105302088, Int.ofNat 3496940886883, Int.negSucc 2356218719868, Int.ofNat 808554470264, Int.ofNat 746340003199, Int.negSucc 1686998035756,
    Int.ofNat 2098303535939, Int.negSucc 1699586026131, Int.ofNat 921596362281, Int.negSucc 160696892165, Int.negSucc 441385576412, Int.ofNat 539313802068, Int.negSucc 350707638362, Int.ofNat 228509334979,
    Int.negSucc 120260264292, Int.ofNat 292007480745, Int.negSucc 558545180012, Int.ofNat 368905696858, Int.negSucc 47172601109, Int.negSucc 431740173097, Int.ofNat 965444898382, Int.negSucc 734479513582,
    Int.ofNat 124092709331, Int.ofNat 359945480914, Int.negSucc 809683449213, Int.ofNat 955527775153, Int.negSucc 468281726781, Int.negSucc 321689210118, Int.ofNat 806503098028, Int.negSucc 473037201819,
    Int.negSucc 18413280430, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1219153021593, Int.negSucc 2315017447814, Int.ofNat 2231009986863, Int.negSucc 1893312829788, Int.ofNat 1598671153448, Int.negSucc 1034152919338, Int.ofNat 526390336469, Int.ofNat 260697176252,
    Int.negSucc 955926699075, Int.ofNat 1907253130031, Int.negSucc 2697424793453, Int.ofNat 3657781111876, Int.negSucc 4350201077904, Int.ofNat 5047412969967, Int.negSucc 5357287190528, Int.ofNat 5452487158524,
    Int.negSucc 5098401330659, Int.ofNat 4348547059761, Int.negSucc 3248905537831, Int.ofNat 1752634335686, Int.negSucc 233339036777, Int.negSucc 1409557645470, Int.ofNat 2615233300838, Int.negSucc 3498732266751,
    Int.ofNat 3657749141982, Int.negSucc 3211601672881, Int.ofNat 2252519741078, Int.negSucc 893063765720, Int.negSucc 335944299107, Int.ofNat 1377495556486, Int.negSucc 1822819451055, Int.ofNat 1706443767085,
    Int.negSucc 1235336363285, Int.ofNat 483275694358, Int.ofNat 67949359551, Int.negSucc 351205150830, Int.ofNat 445199684841, Int.negSucc 223217705728, Int.ofNat 210287612520, Int.negSucc 299389217908,
    Int.ofNat 356386270378, Int.negSucc 572924342735, Int.ofNat 327417530965, Int.ofNat 144969237863, Int.negSucc 471471234134, Int.ofNat 861516130449, Int.negSucc 725460923045, Int.ofNat 124092709331,
    Int.ofNat 346163550732, Int.negSucc 699703256561, Int.ofNat 966294943401, Int.negSucc 668516017995, Int.negSucc 237668266948, Int.ofNat 912960532557, Int.negSucc 542021793751, Int.negSucc 21482160501,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1600575937788, Int.negSucc 3191924990690, Int.ofNat 3341717919178, Int.negSucc 3470881130988, Int.ofNat 3733955614452, Int.negSucc 3968329269524, Int.ofNat 4281802854592, Int.negSucc 4549119034034,
    Int.ofNat 4805924258083, Int.negSucc 4988004845638, Int.ofNat 5038300414029, Int.negSucc 4980612275350, Int.ofNat 4661874127366, Int.negSucc 4218434288991, Int.ofNat 3430135853221, Int.negSucc 2552529592078,
    Int.ofNat 1366227173755, Int.negSucc 209144826093, Int.negSucc 1048502785381, Int.ofNat 2089492184832, Int.negSucc 2895461237389, Int.ofNat 3324201163047, Int.negSucc 3242921363939, Int.ofNat 2798133365857,
    Int.negSucc 1879594451184, Int.ofNat 849152028644, Int.ofNat 235272372671, Int.negSucc 1104772962337, Int.ofNat 1536168689629, Int.negSucc 1652480263993, Int.ofNat 1272657140157, Int.negSucc 777346803080,
    Int.ofNat 263551426848, Int.ofNat 196102297996, Int.negSucc 256494242690, Int.ofNat 356674982516, Int.negSucc 270735649609, Int.ofNat 234563005544, Int.negSucc 446924285327, Int.ofNat 408323067727,
    Int.negSucc 448502414084, Int.ofNat 258092858993, Int.ofNat 261904626386, Int.negSucc 522877110695, Int.ofNat 734514918075, Int.negSucc 702662507935, Int.ofNat 195959589389, Int.ofNat 359945480914,
    Int.negSucc 699703256561, Int.ofNat 967421130875, Int.negSucc 779743700189, Int.negSucc 177614069882, Int.ofNat 991542781420, Int.negSucc 597330140052, Int.negSucc 24112629134, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2314621372436, Int.ofNat 4572718688660, Int.negSucc 4603415450428, Int.ofNat 4513236193023, Int.negSucc 4495068543622, Int.ofNat 4334750034034, Int.negSucc 4216726073692, Int.ofNat 3929547000693,
    Int.negSucc 3644102295150, Int.ofNat 3172412201289, Int.negSucc 2661201199045, Int.ofNat 1980973107652, Int.negSucc 1237974300268, Int.ofNat 404707167419, Int.ofNat 473379248666, Int.negSucc 1289614527732,
    Int.ofNat 2078214515168, Int.negSucc 2611556940102, Int.ofNat 3008495214134, Int.negSucc 3010574303702, Int.ofNat 2791697959849, Int.negSucc 2220297940754, Int.ofNat 1443536843458, Int.negSucc 594253191752,
    Int.negSucc 321421088158, Int.ofNat 933537301876, Int.negSucc 1429877357310, Int.ofNat 1467822142833, Int.negSucc 1294432077006, Int.ofNat 932251903930, Int.negSucc 393434798230, Int.ofNat 111405704114,
    Int.ofNat 255257572738, Int.negSucc 288913330109, Int.ofNat 299362934302, Int.negSucc 371143120516, Int.ofNat 278991716184, Int.negSucc 456548601678, Int.ofNat 434346640072, Int.negSucc 301371995065,
    Int.ofNat 172354264679, Int.ofNat 276098705632, Int.negSucc 583714100338, Int.ofNat 683525151648, Int.negSucc 671686790152, Int.ofNat 275089216991, Int.ofNat 406447586816, Int.negSucc 809683449213,
    Int.ofNat 966294943401, Int.negSucc 779743700189, Int.negSucc 155839553341, Int.ofNat 1033308248649, Int.negSucc 633169948455, Int.negSucc 26041639465, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 984950374116, Int.negSucc 1900560268479, Int.ofNat 1854655528238, Int.negSucc 1665099350877, Int.ofNat 1502878627096, Int.negSucc 1184904570228, Int.ofNat 905110910079, Int.negSucc 458949187305,
    Int.ofNat 73831761808, Int.ofNat 472556799391, Int.negSucc 918895054152, Int.ofNat 1488600900908, Int.negSucc 1905900623604, Int.ofNat 2363694745375, Int.negSucc 2621013058034, Int.ofNat 2796921296260,
    Int.negSucc 2764842864903, Int.ofNat 2526974876746, Int.negSucc 2156884350936, Int.ofNat 1518973094609, Int.negSucc 919770330017, Int.ofNat 114293743071, Int.ofNat 452634883790, Int.negSucc 1038731702877,
    Int.ofNat 1303302410542, Int.negSucc 1367760509658, Int.ofNat 1262743220666, Int.negSucc 853948369181, Int.ofNat 579793263016, Int.negSucc 99036679898, Int.negSucc 95419859536, Int.ofNat 268931214611,
    Int.negSucc 361947064126, Int.ofNat 262928603396, Int.negSucc 377420405052, Int.ofNat 327573242347, Int.negSucc 389354373446, Int.ofNat 444502091880, Int.negSucc 242744539783, Int.ofNat 72435406966,
    Int.ofNat 273335961788, Int.negSucc 663941732491, Int.ofNat 746936109738, Int.negSucc 625170936060, Int.ofNat 270383174146, Int.ofNat 495264577585, Int.negSucc 983141134745, Int.ofNat 955527775153,
    Int.negSucc 668516017995, Int.negSucc 177614069882, Int.ofNat 1033308248649, Int.negSucc 645585045483, Int.negSucc 27062880228, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 660275386698, Int.negSucc 1304787531032, Int.ofNat 1400837948407, Int.negSucc 1466971126384, Int.ofNat 1627414909650, Int.negSucc 1762480679543, Int.ofNat 1953894681152, Int.negSucc 2126915365276,
    Int.ofNat 2294248370047, Int.negSucc 2453039755826, Int.ofNat 2520623718688, Int.negSucc 2595143623442, Int.ofNat 2481174538718, Int.negSucc 2400733921498, Int.ofNat 2051561684031, Int.negSucc 1778635871084,
    Int.ofNat 1217760302968, Int.negSucc 787681398203, Int.ofNat 152490164744, Int.ofNat 310100173500, Int.negSucc 790234386572, Int.ofNat 1112686149924, Int.negSucc 1229385781239, Int.ofNat 1292009584956,
    Int.negSucc 1020607302569, Int.ofNat 850796554530, Int.negSucc 422015081758, Int.ofNat 177805556160, Int.ofNat 80585642759, Int.negSucc 255191863316, Int.ofNat 232110622435, Int.negSucc 327074535695,
    Int.ofNat 245690911114, Int.negSucc 312826675177, Int.ofNat 396329892729, Int.negSucc 388532617318, Int.ofNat 444640919688, Int.negSucc 254464776900, Int.negSucc 65006015995, Int.ofNat 373502506989,
    Int.negSucc 766526588130, Int.ofNat 865211084790, Int.negSucc 536635276100, Int.ofNat 118311204783, Int.ofNat 626999827937, Int.negSucc 1145571666420, Int.ofNat 916739392815, Int.negSucc 468281726781,
    Int.negSucc 237668266948, Int.ofNat 991542781420, Int.negSucc 633169948455, Int.negSucc 27062880228, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1182516402919, Int.ofNat 2274372832040, Int.negSucc 2362117950904, Int.ofNat 2262234644007, Int.negSucc 2338745563980, Int.ofNat 2210485053390, Int.negSucc 2253323032933, Int.ofNat 2069392501623,
    Int.negSucc 2045976776767, Int.ofNat 1780503258208, Int.negSucc 1657835165757, Int.ofNat 1302113868324, Int.negSucc 1063458581846, Int.ofNat 645243326627, Int.negSucc 310363156496, Int.negSucc 93590158090,
    Int.ofNat 455759171959, Int.negSucc 731498487235, Int.ofNat 1014484633985, Int.negSucc 1061115151099, Int.ofNat 1166953208684, Int.negSucc 973128758010, Int.ofNat 876490275683, Int.negSucc 566710794579,
    Int.ofNat 347340844619, Int.negSucc 122688690372, Int.negSucc 83238776073, Int.ofNat 114023396558, Int.negSucc 224344801727, Int.ofNat 172663283658, Int.negSucc 220016491659, Int.ofNat 291711053685,
    Int.negSucc 338794290785, Int.ofNat 500299119881, Int.negSucc 493205963620, Int.ofNat 399349625257, Int.negSucc 195700826176, Int.negSucc 271758466377, Int.ofNat 616579111855, Int.negSucc 862925355879,
    Int.ofNat 912557112929, Int.negSucc 372372263576, Int.negSucc 177797075031, Int.ofNat 782015701380, Int.negSucc 1223296582731, Int.ofNat 830074741445, Int.negSucc 217509029067, Int.negSucc 321689210118,
    Int.ofNat 912960532557, Int.negSucc 597330140052, Int.negSucc 26041639465, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 562073100497, Int.negSucc 1150300219572, Int.ofNat 1079175965522, Int.negSucc 1054058957379, Int.ofNat 941732833972, Int.negSucc 857001850447, Int.ofNat 707577140545, Int.negSucc 557007997162,
    Int.ofNat 380357132423, Int.negSucc 167316935435, Int.negSucc 14840047695, Int.ofNat 268670826309, Int.negSucc 420003687112, Int.ofNat 669578197236, Int.negSucc 745450793827, Int.ofNat 928329689462,
    Int.negSucc 895311037323, Int.ofNat 954227395169, Int.negSucc 818047789966, Int.ofNat 735407250294, Int.negSucc 557070444885, Int.ofNat 379613033303, Int.negSucc 250287960247, Int.ofNat 72665243807,
    Int.negSucc 40058489113, Int.negSucc 62032241338, Int.ofNat 60513403138, Int.negSucc 99180346048, Int.ofNat 191582571913, Int.negSucc 247281503537, Int.ofNat 442428349483, Int.negSucc 530146256782,
    Int.ofNat 591164895751, Int.negSucc 560821180034, Int.ofNat 238967445227, Int.ofNat 61975162240, Int.negSucc 543379326331, Int.ofNat 909071350550, Int.negSucc 889528256615, Int.ofNat 775729021269,
    Int.negSucc 116543740828, Int.negSucc 544271158182, Int.ofNat 920092393963, Int.negSucc 1170327723311, Int.ofNat 684889126196, Int.ofNat 39022563450, Int.negSucc 410292986159, Int.ofNat 806503098028,
    Int.negSucc 542021793751, Int.negSucc 24112629134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 103215787047, Int.negSucc 154019883522, Int.ofNat 236396128312, Int.negSucc 211741723878, Int.ofNat 321525379606, Int.negSucc 318396435628, Int.ofNat 446621646630, Int.negSucc 454876132459,
    Int.ofNat 584437889889, Int.negSucc 590679822504, Int.ofNat 696498747663, Int.negSucc 686871270632, Int.ofNat 740624587326, Int.negSucc 706613885882, Int.ofNat 687678313516, Int.negSucc 633087034674,
    Int.ofNat 543163928721, Int.negSucc 486074054456, Int.ofNat 358024199361, Int.negSucc 319390065079, Int.ofNat 206308822807, Int.negSucc 184259511796, Int.ofNat 123072974193, Int.negSucc 73128558004,
    Int.ofNat 44271503042, Int.ofNat 94546596891, Int.negSucc 160392532011, Int.ofNat 376161734108, Int.negSucc 509968462598, Int.ofNat 639755421202, Int.negSucc 729173047499, Int.ofNat 550800521377,
    Int.negSucc 390558223773, Int.negSucc 76023980974, Int.ofNat 495941168226, Int.negSucc 807699679433, Int.ofNat 1074943456289, Int.negSucc 776948797064, Int.ofNat 427092643929, Int.ofNat 207360896749,
    Int.negSucc 869443129331, Int.ofNat 992953377369, Int.negSucc 982726944481, Int.ofNat 486644155812, Int.ofNat 260906041930, Int.negSucc 484143793382, Int.ofNat 683446381090, Int.negSucc 473037201819,
    Int.negSucc 21482160501, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r2_e0_M : List (List Int) := bx_HH_4_r2_e0_p0 ++ bx_HH_4_r2_e0_p1 ++ bx_HH_4_r2_e0_p2 ++ bx_HH_4_r2_e0_p3 ++ bx_HH_4_r2_e0_p4 ++ bx_HH_4_r2_e0_p5 ++ bx_HH_4_r2_e0_p6
private def bx_HH_4_r2_e0 : List (List Int) × Nat := (bx_HH_4_r2_e0_M, 2969621319772286)
private def bx_HH_4_r2 : List (List (List Int) × Nat) := [bx_HH_4_r2_e0]

private def bx_HH_4_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 11986850723307311689, Int.ofNat 21741692955503978341, Int.negSucc 15857640876444960866, Int.ofNat 8380467410394096492, Int.negSucc 1687862098328114771, Int.negSucc 2515953264681052278, Int.ofNat 3770151891502834445, Int.negSucc 2786603999162904943,
    Int.ofNat 877230767141282731, Int.ofNat 750015720130375675, Int.negSucc 1462198138792708929, Int.ofNat 1274867418395578253, Int.negSucc 606226381872891119, Int.negSucc 69383022186605596, Int.ofNat 465259403253256351, Int.negSucc 539918588730582598,
    Int.ofNat 411243425558533811, Int.negSucc 229181051385917227, Int.ofNat 90276651144294425, Int.negSucc 19719253211853009, Int.negSucc 1634061972133498, Int.ofNat 2162642664996046, Int.ofNat 347910290852281, Int.negSucc 736914861744493,
    Int.ofNat 29303059859867, Int.ofNat 300435424617516, Int.negSucc 116869483428961, Int.negSucc 90399288981219, Int.ofNat 84692434409079, Int.ofNat 14649436497017, Int.negSucc 50537318916024, Int.ofNat 14154622673969,
    Int.ofNat 20932958947310, Int.negSucc 17929320206866, Int.negSucc 1183805165610, Int.ofNat 7528338355373, Int.negSucc 696705472939, Int.negSucc 4183241432379, Int.ofNat 690906310930, Int.ofNat 4433581934353,
    Int.negSucc 4124460877288, Int.negSucc 168845196915, Int.ofNat 3136690036430, Int.negSucc 2582601656250, Int.ofNat 480175038848, Int.ofNat 683263430449, Int.negSucc 735439229809, Int.ofNat 774562523636,
    Int.negSucc 865833192283, Int.ofNat 341751857215, Int.ofNat 608717528404, Int.negSucc 1191722188217, Int.ofNat 801396802482, Int.ofNat 340293465910, Int.negSucc 1054261898892, Int.ofNat 684740427884,
    Int.ofNat 152490079113, Int.negSucc 577893210330, Int.ofNat 430439071344, Int.negSucc 103442459926, Int.negSucc 173793709226, Int.ofNat 352298254411, Int.negSucc 274838188710, Int.negSucc 28471880090,
    Int.ofNat 281952595886, Int.negSucc 257227289829, Int.ofNat 21720241119, Int.ofNat 159820300078, Int.negSucc 181096459316, Int.ofNat 128184751830, Int.ofNat 4804474601, Int.negSucc 67649904511,
    Int.ofNat 66358954879, Int.negSucc 70771273074, Int.ofNat 29026314396, Int.negSucc 23461664935, Int.ofNat 6021123190, Int.negSucc 4184403755, Int.ofNat 732409394, Int.negSucc 458302969
],
  [
    Int.ofNat 21741692955503978341, Int.negSucc 39289738015469562493, Int.ofNat 28257458037490985686, Int.negSucc 14307462369620345500, Int.ofNat 1949867292675489519, Int.ofNat 5615984552001720418, Int.negSucc 7581414146175682692, Int.ofNat 5372395883527812726,
    Int.negSucc 1532807056732803426, Int.negSucc 1632593547525168411, Int.ofNat 2952820176539415506, Int.negSucc 2511856634964073951, Int.ofNat 1156525678679235034, Int.ofNat 180334463871797236, Int.negSucc 947711522216080529, Int.ofNat 1078268106414209256,
    Int.negSucc 812844091477463668, Int.ofNat 448896759377906574, Int.negSucc 174686466976850759, Int.ofNat 36984225477885857, Int.ofNat 3831429909627179, Int.negSucc 4282174896031361, Int.negSucc 761895938055824, Int.ofNat 1467417612094329,
    Int.negSucc 37009363857122, Int.negSucc 603851406448537, Int.ofNat 226220669379683, Int.ofNat 184648965550572, Int.negSucc 167533984458115, Int.negSucc 31639713718946, Int.ofNat 101139581569936, Int.negSucc 27225568327700,
    Int.negSucc 42329475447204, Int.ofNat 35487339230731, Int.ofNat 2693877084418, Int.negSucc 15020205216278, Int.ofNat 1144644284219, Int.ofNat 8402849572378, Int.negSucc 1255959445046, Int.negSucc 8978864777789,
    Int.ofNat 8271803827743, Int.ofNat 432545103578, Int.negSucc 6310040927782, Int.ofNat 5220101529860, Int.negSucc 954562567684, Int.negSucc 1406705361064, Int.ofNat 1514395497969, Int.negSucc 1621081749796,
    Int.ofNat 1682921705230, Int.negSucc 616732595904, Int.negSucc 1260473480174, Int.ofNat 2369206683356, Int.negSucc 1499040374366, Int.negSucc 678209745497, Int.ofNat 2058018295575, Int.negSucc 1337853188941,
    Int.negSucc 294239528766, Int.ofNat 1088071377232, Int.negSucc 894737646523, Int.ofNat 270534130297, Int.ofNat 404917381248, Int.negSucc 737220670268, Int.ofNat 516828249758, Int.ofNat 90731519466,
    Int.negSucc 538664630218, Int.ofNat 483238856468, Int.negSucc 85397343432, Int.negSucc 315787231737, Int.ofNat 423163120150, Int.negSucc 187670088530, Int.ofNat 17534185488, Int.ofNat 118765852852,
    Int.negSucc 174307149152, Int.ofNat 98657389325, Int.negSucc 89030023616, Int.ofNat 28335347399, Int.negSucc 21050463855, Int.ofNat 4426812101, Int.negSucc 2906437380, Int.ofNat 425228383
],
  [
    Int.negSucc 15857640876444960866, Int.ofNat 28257458037490985686, Int.negSucc 19224143929965313236, Int.ofNat 7991737905849694262, Int.ofNat 1605137533749286936, Int.negSucc 6938162817132339000, Int.ofNat 7499705671593350942, Int.negSucc 4709121271262541419,
    Int.ofNat 878837855400942821, Int.ofNat 1998434466179886787, Int.negSucc 3012322586329308412, Int.ofNat 2386435336985685554, Int.negSucc 988103505509459640, Int.negSucc 300630444442081620, Int.ofNat 994656923830970704, Int.negSucc 1070846015411924073,
    Int.ofNat 783151141927298705, Int.negSucc 420823418977680754, Int.ofNat 157669272627476588, Int.negSucc 30042827640207180, Int.negSucc 5331443962962857, Int.ofNat 4106555527721473, Int.ofNat 957165695710276, Int.negSucc 1442312915915130,
    Int.negSucc 27696756052884, Int.ofNat 611400050564505, Int.negSucc 203412029473342, Int.negSucc 195382083660135, Int.ofNat 161660273129962, Int.ofNat 38563478719140, Int.negSucc 100927499652341, Int.ofNat 23681211250611,
    Int.ofNat 43825696255821, Int.negSucc 34494296397622, Int.negSucc 3853126344369, Int.ofNat 15012412916456, Int.negSucc 742770535082, Int.negSucc 8431364046630, Int.ofNat 924399086330, Int.ofNat 9111465491087,
    Int.negSucc 8013636507542, Int.negSucc 693345143966, Int.ofNat 6387369511582, Int.negSucc 5040657304126, Int.ofNat 809740830174, Int.ofNat 1421392595691, Int.negSucc 1475538815896, Int.ofNat 1552710711256,
    Int.negSucc 1710742443860, Int.ofNat 623434424932, Int.ofNat 1277153842394, Int.negSucc 2388122158673, Int.ofNat 1544189442871, Int.ofNat 747701246348, Int.negSucc 2120739417107, Int.ofNat 1326712531689,
    Int.ofNat 348300239766, Int.negSucc 1166321475358, Int.ofNat 846782672913, Int.negSucc 184856868534, Int.negSucc 364383331795, Int.ofNat 706431113225, Int.negSucc 536322309845, Int.negSucc 73697615419,
    Int.ofNat 570038118912, Int.negSucc 507481236785, Int.ofNat 31334026358, Int.ofNat 327231054837, Int.negSucc 360308842997, Int.ofNat 250490823448, Int.ofNat 13986605509, Int.negSucc 138001799652,
    Int.ofNat 132438625544, Int.negSucc 140374366347, Int.ofNat 57102330928, Int.negSucc 46016935740, Int.ofNat 11727660390, Int.negSucc 8133170803, Int.ofNat 1413516433, Int.negSucc 883042152
],
  [
    Int.ofNat 8380467410394096492, Int.negSucc 14307462369620345500, Int.ofNat 7991737905849694262, Int.negSucc 421274727143945384, Int.negSucc 5515083068815527112, Int.ofNat 7973811807139346020, Int.negSucc 6838400297552416832, Int.ofNat 3480719364615696120,
    Int.ofNat 144081877627803624, Int.negSucc 2497295867909668685, Int.ofNat 3030420350700575259, Int.negSucc 2143816802087737810, Int.ofNat 708681381774607172, Int.ofNat 485374529924171135, Int.negSucc 1057742318068915165, Int.ofNat 1050067335493719656,
    Int.negSucc 731591266923183254, Int.ofNat 375310657107339266, Int.negSucc 131266401272687028, Int.ofNat 19826255310471178, Int.ofNat 7246368226420044, Int.negSucc 3683259690443443, Int.negSucc 1266338523840970, Int.ofNat 1381777398897532,
    Int.ofNat 134133383349513, Int.negSucc 617908628322174, Int.ofNat 164160505208557, Int.ofNat 211691358336002, Int.negSucc 150823587145310, Int.negSucc 49749215290140, Int.ofNat 100147430405367, Int.negSucc 17886652462657,
    Int.negSucc 45965444675219, Int.ofNat 32597713618599, Int.ofNat 5606036455835, Int.negSucc 14842470598604, Int.negSucc 157787769285, Int.ofNat 8492966849211, Int.negSucc 332652627271, Int.negSucc 9437225577475,
    Int.ofNat 7781563295991, Int.ofNat 1135033202072, Int.negSucc 6517055792552, Int.ofNat 4960676940028, Int.negSucc 660833026783, Int.negSucc 1508273345334, Int.ofNat 1520104981254, Int.negSucc 1631090414815,
    Int.ofNat 1644201859966, Int.negSucc 494777645445, Int.negSucc 1380935743518, Int.ofNat 2379678667688, Int.negSucc 1378431781865, Int.negSucc 816508947761, Int.ofNat 2079463157995, Int.negSucc 1248069928691,
    Int.negSucc 383276457589, Int.ofNat 1105561988921, Int.negSucc 860894039392, Int.ofNat 229477655561, Int.ofNat 434626980640, Int.negSucc 742858013811, Int.ofNat 491662806898, Int.ofNat 125854072760,
    Int.negSucc 552220368386, Int.ofNat 466663345928, Int.negSucc 60103031565, Int.negSucc 327478063658, Int.ofNat 420906054521, Int.negSucc 176820945095, Int.ofNat 6434396257, Int.ofNat 122102529473,
    Int.negSucc 174373053783, Int.ofNat 96593381253, Int.negSucc 86479822788, Int.ofNat 27125356184, Int.negSucc 20053522673, Int.ofNat 4158912258, Int.negSucc 2720536645, Int.ofNat 392179713
],
  [
    Int.negSucc 1687862098328114771, Int.ofNat 1949867292675489519, Int.ofNat 1605137533749286936, Int.negSucc 5515083068815527112, Int.ofNat 7901452434461755491, Int.negSucc 7732153154374472832, Int.ofNat 5253159450331525992, Int.negSucc 1716628910471018366,
    Int.negSucc 1362917856796068981, Int.ofNat 2960547290537477332, Int.negSucc 2906278866582729150, Int.ofNat 1753233800005876075, Int.negSucc 330805672506482403, Int.negSucc 708266682867509852, Int.ofNat 1115662525024445387, Int.negSucc 1005615805182777691,
    Int.ofNat 656634264729852381, Int.negSucc 314883736804063773, Int.ofNat 98421872327998573, Int.negSucc 8172390350874485, Int.negSucc 8857871213100051, Int.ofNat 2890454563398471, Int.ofNat 1647852571529500, Int.negSucc 1259642667151153,
    Int.negSucc 277657509455347, Int.ofNat 615003305187590, Int.negSucc 107688954089706, Int.negSucc 230380316143898, Int.ofNat 133648783098590, Int.ofNat 64525997776107, Int.negSucc 97741243369593, Int.ofNat 9541255597651,
    Int.ofNat 48558605575939, Int.negSucc 29805979931162, Int.negSucc 8039024951769, Int.ofNat 14518370840017, Int.ofNat 1201849252235, Int.negSucc 8445542278358, Int.negSucc 491142421039, Int.ofNat 9735635946722,
    Int.negSucc 7220717099076, Int.negSucc 1739585565079, Int.ofNat 6660629778578, Int.negSucc 4632083622793, Int.ofNat 368676037991, Int.ofNat 1566788462893, Int.negSucc 1483548624775, Int.ofNat 1560631788621,
    Int.negSucc 1639722895774, Int.ofNat 438221918596, Int.ofNat 1449621221182, Int.negSucc 2387974866811, Int.ofNat 1359794003518, Int.ofNat 943431148605, Int.negSucc 2144715027159, Int.ofNat 1192381279930,
    Int.ofNat 474387663923, Int.negSucc 1191459242821, Int.ofNat 801467966015, Int.negSucc 118982918363, Int.negSucc 413000115263, Int.ofNat 709236153860, Int.negSucc 494287854043, Int.negSucc 123406338051,
    Int.ofNat 586013553592, Int.negSucc 484768128932, Int.negSucc 4763310441, Int.ofNat 348768775110, Int.negSucc 353662205414, Int.ofNat 232470316567, Int.ofNat 26797611562, Int.negSucc 145641551062,
    Int.ofNat 131375744368, Int.negSucc 136762315758, Int.ofNat 54286059641, Int.negSucc 43359883736, Int.ofNat 10821090235, Int.negSucc 7457859659, Int.ofNat 1268642105, Int.negSucc 788631148
],
  [
    Int.negSucc 2515953264681052278, Int.ofNat 5615984552001720418, Int.negSucc 6938162817132339000, Int.ofNat 7973811807139346020, Int.negSucc 7732153154374472832, Int.ofNat 5855177419835162421, Int.negSucc 2828050801616780521, Int.negSucc 299896239457215292,
    Int.ofNat 2482669978132051474, Int.negSucc 3183234094481517649, Int.ofNat 2547494954487934757, Int.negSucc 1207281095150920811, Int.negSucc 111818779183188137, Int.ofNat 930441667625995071, Int.negSucc 1142699210158991690, Int.ofNat 927659799415161521,
    Int.negSucc 558908249828504774, Int.ofNat 243966564777491311, Int.negSucc 63108324283089409, Int.negSucc 2758953856075899, Int.ofNat 9458937209274635, Int.negSucc 1682169445752100, Int.negSucc 2020901656668175, Int.ofNat 1046906080465385,
    Int.ofNat 446574378739304, Int.negSucc 590713659463671, Int.ofNat 34101486542174, Int.ofNat 247445097178713, Int.negSucc 108694113728166, Int.negSucc 81665081009889, Int.ofNat 92816131448240, Int.ofNat 990747401282,
    Int.negSucc 50883849116321, Int.ofNat 25737394766755, Int.ofNat 10820665958326, Int.negSucc 13786370689575, Int.negSucc 2709333671327, Int.ofNat 8309940722371, Int.ofNat 1581155606947, Int.negSucc 10127438364966,
    Int.ofNat 6634041144810, Int.ofNat 2489310946234, Int.negSucc 6792531798048, Int.ofNat 4375378917647, Int.negSucc 97299200811, Int.negSucc 1672915537580, Int.ofNat 1519569618274, Int.negSucc 1644381842135,
    Int.ofNat 1550667704131, Int.negSucc 242586288959, Int.negSucc 1607031486351, Int.ofNat 2372633395715, Int.negSucc 1122169780679, Int.negSucc 1081000195359, Int.ofNat 2097903908463, Int.negSucc 1057589732976,
    Int.negSucc 553550780643, Int.ofNat 1128514992577, Int.negSucc 786930154946, Int.ofNat 147140836491, Int.ofNat 489841585455, Int.negSucc 748188357337, Int.ofNat 437943936452, Int.ofNat 194444638324,
    Int.negSucc 574805480316, Int.ofNat 430307846603, Int.negSucc 9585643441, Int.negSucc 348307848433, Int.ofNat 414064968724, Int.negSucc 154765303531, Int.negSucc 15171996178, Int.ofNat 127994255265,
    Int.negSucc 173879762933, Int.ofNat 92369288939, Int.negSucc 81431042679, Int.ofNat 24807224483, Int.negSucc 18163942458, Int.ofNat 3662681186, Int.negSucc 2378524927, Int.ofNat 332718629
],
  [
    Int.ofNat 3770151891502834445, Int.negSucc 7581414146175682692, Int.ofNat 7499705671593350942, Int.negSucc 6838400297552416832, Int.ofNat 5253159450331525992, Int.negSucc 2828050801616780521, Int.ofNat 123931400921211229, Int.ofNat 2076743075063861630,
    Int.negSucc 3165004016186257954, Int.ofNat 2996561166290745823, Int.negSucc 1918302366917430731, Int.ofNat 544454830155365669, Int.ofNat 559912145317232547, Int.negSucc 1104759156319741988, Int.ofNat 1114669000663433406, Int.negSucc 811018818405948719,
    Int.ofNat 442980128905580441, Int.negSucc 169060229290706313, Int.ofNat 29887006040896570, Int.ofNat 10924257410273947, Int.negSucc 8588675110519101, Int.ofNat 157159595316849, Int.ofNat 2268097009306201, Int.negSucc 723234833366919,
    Int.negSucc 618828288607234, Int.ofNat 532508726748164, Int.ofNat 53495422187675, Int.negSucc 256823945823591, Int.ofNat 74879108422054, Int.ofNat 99269143496177, Int.negSucc 83965271967731, Int.negSucc 13636160622438,
    Int.ofNat 52425269226794, Int.negSucc 20456810980458, Int.negSucc 13851343401229, Int.ofNat 12585513750067, Int.ofNat 4270781392783, Int.negSucc 7865746429943, Int.negSucc 2917113353583, Int.ofNat 10383441784910,
    Int.negSucc 5643623435175, Int.negSucc 3376972509330, Int.ofNat 6885161679937, Int.negSucc 3853568204510, Int.negSucc 318630150102, Int.ofNat 1746440553903, Int.negSucc 1480447136140, Int.ofNat 1563940095627,
    Int.negSucc 1493702525652, Int.ofNat 116007715486, Int.ofNat 1711143189650, Int.negSucc 2340439405471, Int.ofNat 1027713850530, Int.ofNat 1247211685316, Int.negSucc 2142547391753, Int.ofNat 951339944556,
    Int.ofNat 669575585848, Int.negSucc 1211931117760, Int.ofNat 716866745663, Int.negSucc 10781923414, Int.negSucc 487610881416, Int.ofNat 704982248204, Int.negSucc 418269064070, Int.negSucc 203783275890,
    Int.ofNat 604440366739, Int.negSucc 441289679942, Int.negSucc 63749347944, Int.ofNat 380384492435, Int.negSucc 339431135936, Int.ofNat 201366188675, Int.ofNat 46994722904, Int.negSucc 156818154355,
    Int.ofNat 128901788373, Int.negSucc 130430211632, Int.ofNat 49721055286, Int.negSucc 39142077054, Int.ofNat 9430001860, Int.negSucc 6432832547, Int.ofNat 1055182966, Int.negSucc 650601430
],
  [
    Int.negSucc 2786603999162904943, Int.ofNat 5372395883527812726, Int.negSucc 4709121271262541419, Int.ofNat 3480719364615696120, Int.negSucc 1716628910471018366, Int.negSucc 299896239457215292, Int.ofNat 2076743075063861630, Int.negSucc 3118983739835046022,
    Int.ofNat 3172533546552214618, Int.negSucc 2352099661635632834, Int.ofNat 1076231152806706664, Int.ofNat 144472275158895522, Int.negSucc 936425772420741966, Int.ofNat 1186483293170395467, Int.negSucc 1016810493910223146, Int.ofNat 658984250712020335,
    Int.negSucc 318173778910288872, Int.ofNat 98168992001720533, Int.negSucc 3113495382762655, Int.negSucc 14909168956522954, Int.ofNat 6228807864787506, Int.ofNat 1419765445626557, Int.negSucc 2261009228127384, Int.ofNat 293795133183619,
    Int.ofNat 760510268768074, Int.negSucc 429355968872893, Int.negSucc 148052207128230, Int.ofNat 252197027453019, Int.negSucc 32388451731073, Int.negSucc 114529435573293, Int.ofNat 70235070624517, Int.ofNat 27388916664738,
    Int.negSucc 52162721058449, Int.ofNat 13687101561660, Int.ofNat 16651664440184, Int.negSucc 10679720724887, Int.negSucc 6117877034662, Int.ofNat 7144336168906, Int.ofNat 4462606377713, Int.negSucc 10546901454442,
    Int.ofNat 4569979000674, Int.ofNat 4322791694787, Int.negSucc 6860616897360, Int.ofNat 3370198662293, Int.ofNat 666338357153, Int.negSucc 1827824469052, Int.ofNat 1495765210673, Int.negSucc 1646074019519,
    Int.ofNat 1369676156613, Int.ofNat 149843798628, Int.negSucc 1901805140865, Int.ofNat 2292229944054, Int.negSucc 708210039434, Int.negSucc 1439897694486, Int.ofNat 2065029270601, Int.negSucc 750812680874,
    Int.negSucc 785329823034, Int.ofNat 1133493009399, Int.negSucc 662673341738, Int.ofNat 24651586279, Int.ofNat 561418002617, Int.negSucc 741367850713, Int.ofNat 349998885734, Int.ofNat 291845536497,
    Int.negSucc 597071705696, Int.ofNat 368628796017, Int.ofNat 65112008592, Int.negSucc 372995769746, Int.ofNat 398269236039, Int.negSucc 121163054936, Int.negSucc 45873511295, Int.ofNat 134915979107,
    Int.negSucc 171680767706, Int.ofNat 85861283480, Int.negSucc 74029302038, Int.ofNat 21583940209, Int.negSucc 15581633681, Int.ofNat 3010097896, Int.negSucc 1933737918, Int.ofNat 258252437
]
]

private def bx_HH_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 877230767141282731, Int.negSucc 1532807056732803426, Int.ofNat 878837855400942821, Int.ofNat 144081877627803624, Int.negSucc 1362917856796068981, Int.ofNat 2482669978132051474, Int.negSucc 3165004016186257954, Int.ofNat 3172533546552214618,
    Int.negSucc 2493980447761771415, Int.ofNat 1366103748933128525, Int.negSucc 170702011161260881, Int.negSucc 736326849534828913, Int.ofNat 1167751905823940849, Int.negSucc 1148043237121770316, Int.ofNat 850919479434245840, Int.negSucc 484988351405979391,
    Int.ofNat 197623453219824277, Int.negSucc 39329524308783753, Int.negSucc 14087834331753674, Int.ofNat 14366158606739796, Int.negSucc 2873548069766772, Int.negSucc 2672779435654780, Int.ofNat 1909833728074357, Int.ofNat 196358056992568,
    Int.negSucc 829747360040384, Int.ofNat 278111233497198, Int.ofNat 236990459660036, Int.negSucc 226837046276179, Int.negSucc 16802507334524, Int.ofNat 124040338547527, Int.negSucc 50850989778857, Int.negSucc 41274371647624,
    Int.ofNat 49427997172996, Int.negSucc 5859820117111, Int.negSucc 18868042107283, Int.ofNat 8031605455097, Int.ofNat 7736570233243, Int.negSucc 5864033351926, Int.negSucc 6176025547358, Int.ofNat 10402713794159,
    Int.negSucc 3041427134060, Int.negSucc 5328537662653, Int.ofNat 6726396174521, Int.negSucc 2628249907263, Int.negSucc 1145588375544, Int.ofNat 1875462508895, Int.negSucc 1452789459037, Int.ofNat 1545160874810,
    Int.negSucc 1231797843839, Int.negSucc 351346755582, Int.ofNat 2011077250009, Int.negSucc 2176612626843, Int.ofNat 525312053034, Int.ofNat 1613488575321, Int.negSucc 2053221556655, Int.ofNat 588566969003,
    Int.ofNat 905113797132, Int.negSucc 1196868041110, Int.ofNat 583041056666, Int.ofNat 134449253034, Int.negSucc 576979815732, Int.ofNat 680721038070, Int.negSucc 301615939708, Int.negSucc 309013341605,
    Int.ofNat 612838535749, Int.negSucc 369977587634, Int.negSucc 142406498858, Int.ofNat 415191963960, Int.negSucc 313507179999, Int.ofNat 156308228800, Int.ofNat 72602626309, Int.negSucc 169221686677,
    Int.ofNat 124132581854, Int.negSucc 121066372458, Int.ofNat 43640766058, Int.negSucc 33686961341, Int.ofNat 7719253226, Int.negSucc 5192114750, Int.ofNat 808222476, Int.negSucc 492730824
],
  [
    Int.ofNat 750015720130375675, Int.negSucc 1632593547525168411, Int.ofNat 1998434466179886787, Int.negSucc 2497295867909668685, Int.ofNat 2960547290537477332, Int.negSucc 3183234094481517649, Int.ofNat 2996561166290745823, Int.negSucc 2352099661635632834,
    Int.ofNat 1366103748933128525, Int.negSucc 286963273546290138, Int.negSucc 605713325967659286, Int.ofNat 1117893305693587689, Int.negSucc 1210903364145369567, Int.ofNat 991509492315198538, Int.negSucc 637921987786914046, Int.ofNat 310559703397662169,
    Int.negSucc 95344365361691053, Int.negSucc 1459849199022032, Int.ofNat 20751252579692255, Int.negSucc 10187364214633732, Int.negSucc 586767352170324, Int.ofNat 3242006130518416, Int.negSucc 1217686503528348, Int.negSucc 659102636595421,
    Int.ofNat 787761327602951, Int.negSucc 87999866568758, Int.negSucc 303420908596962, Int.ofNat 176999111306483, Int.ofNat 67862229647128, Int.negSucc 123922120385523, Int.ofNat 26151147905809, Int.ofNat 53267364910378,
    Int.negSucc 43309083175821, Int.negSucc 2869514021437, Int.ofNat 19920235163057, Int.negSucc 4598666475623, Int.negSucc 9205796769556, Int.ofNat 4136207351478, Int.ofNat 7887184724257, Int.negSucc 9903906908124,
    Int.ofNat 1423728709311, Int.ofNat 6228708437925, Int.negSucc 6346276372524, Int.ofNat 1905643397164, Int.ofNat 1485195160091, Int.negSucc 1882437995006, Int.ofNat 1438321448223, Int.negSucc 1608458425443,
    Int.ofNat 1053591551548, Int.ofNat 679292793542, Int.negSucc 2193847680267, Int.ofNat 2059168736685, Int.negSucc 125117546794, Int.negSucc 1829110314816, Int.ofNat 1913189032628, Int.negSucc 320509356687,
    Int.negSucc 1040391967336, Int.ofNat 1088289817755, Int.negSucc 479043370132, Int.negSucc 132639379469, Int.ofNat 634254240622, Int.negSucc 705254555497, Int.ofNat 222291223840, Int.ofNat 407966739729,
    Int.negSucc 604692236450, Int.ofNat 275675560988, Int.ofNat 160284075452, Int.negSucc 393425701822, Int.ofNat 367812326020, Int.negSucc 76396700581, Int.negSucc 83076930207, Int.ofNat 140722171281,
    Int.negSucc 166330177237, Int.ofNat 77040262571, Int.negSucc 64582879214, Int.ofNat 17752312173, Int.negSucc 12582176145, Int.ofNat 2292068727, Int.negSucc 1451749823, Int.ofNat 181810809
],
  [
    Int.negSucc 1462198138792708929, Int.ofNat 2952820176539415506, Int.negSucc 3012322586329308412, Int.ofNat 3030420350700575259, Int.negSucc 2906278866582729150, Int.ofNat 2547494954487934757, Int.negSucc 1918302366917430731, Int.ofNat 1076231152806706664,
    Int.negSucc 170702011161260881, Int.negSucc 605713325967659286, Int.ofNat 1093668910154629163, Int.negSucc 1231482335316591871, Int.ofNat 1072964045790148985, Int.negSucc 751363822719762648, Int.ofNat 413166043701543888, Int.negSucc 159441777950845595,
    Int.ofNat 22112454884189414, Int.ofNat 22132861660183880, Int.negSucc 18451591839559524, Int.ofNat 4258675481120679, Int.ofNat 3169668585551694, Int.negSucc 2943173357665362, Int.ofNat 313925596073242, Int.ofNat 981098512652642,
    Int.negSucc 615583821280385, Int.negSucc 114714371534770, Int.ofNat 328720875078389, Int.negSucc 103076000194816, Int.negSucc 113527188949812, Int.ofNat 111095520076083, Int.ofNat 2305855809913, Int.negSucc 61440245187453,
    Int.ofNat 33639499973422, Int.ofNat 11384539429854, Int.negSucc 19325758933391, Int.ofNat 542054386711, Int.ofNat 9920288690019, Int.negSucc 1706281096674, Int.negSucc 9501315766738, Int.ofNat 8911147021479,
    Int.ofNat 588411318800, Int.negSucc 7034148534276, Int.ofNat 5800025094358, Int.negSucc 989104702762, Int.negSucc 1920423205761, Int.ofNat 1866087766521, Int.negSucc 1399184760645, Int.ofNat 1471489192468,
    Int.negSucc 802844490279, Int.negSucc 947815185915, Int.ofNat 2259454919775, Int.negSucc 1811542603289, Int.negSucc 147659321263, Int.ofNat 1959616107676, Int.negSucc 1801788063633, Int.ofNat 105253714463,
    Int.ofNat 1131527950167, Int.negSucc 1108234052077, Int.ofNat 393586526062, Int.ofNat 304274312302, Int.negSucc 662872092136, Int.ofNat 619939609365, Int.negSucc 140019300078, Int.negSucc 427153835932,
    Int.ofNat 594235088739, Int.negSucc 264057790601, Int.negSucc 233647580150, Int.ofNat 443068893140, Int.negSucc 271547459247, Int.ofNat 97496586684, Int.ofNat 100517909834, Int.negSucc 179774915174,
    Int.ofNat 116172343265, Int.negSucc 108522185030, Int.ofNat 36430069388, Int.negSucc 27446876973, Int.ofNat 5888434923, Int.negSucc 3891155830, Int.ofNat 564731178, Int.negSucc 339394310
],
  [
    Int.ofNat 1274867418395578253, Int.negSucc 2511856634964073951, Int.ofNat 2386435336985685554, Int.negSucc 2143816802087737810, Int.ofNat 1753233800005876075, Int.negSucc 1207281095150920811, Int.ofNat 544454830155365669, Int.ofNat 144472275158895522,
    Int.negSucc 736326849534828913, Int.ofNat 1117893305693587689, Int.negSucc 1231482335316591871, Int.ofNat 1099070701725878437, Int.negSucc 810804603648011882, Int.ofNat 483972567631656156, Int.negSucc 215120527237687580, Int.ofNat 49857310852759186,
    Int.ofNat 18139784395202369, Int.negSucc 25321053154168466, Int.ofNat 10821149146879366, Int.ofNat 1192246535424804, Int.negSucc 4187691771563345, Int.ofNat 1882128516481058, Int.ofNat 566073437525289, Int.negSucc 1063237165879607,
    Int.ofNat 331172625858196, Int.ofNat 289722011974751, Int.negSucc 298944611927749, Int.ofNat 13203532036778, Int.ofNat 144352058315307, Int.negSucc 83979691158031, Int.negSucc 31360773848702, Int.ofNat 63374992059897,
    Int.negSucc 20551337982912, Int.negSucc 18919592478048, Int.ofNat 16731268973897, Int.ofNat 3757347131064, Int.negSucc 9830334403830, Int.negSucc 1112874934131, Int.ofNat 10681244755351, Int.negSucc 7316797399012,
    Int.negSucc 2562595179627, Int.ofNat 7499833749037, Int.negSucc 4906980222163, Int.ofNat 110190304113, Int.ofNat 2134102539474, Int.negSucc 1766607229425, Int.ofNat 1352539149516, Int.negSucc 1481577516854,
    Int.ofNat 549569806051, Int.ofNat 1304251856819, Int.negSucc 2366593163742, Int.ofNat 1587185552168, Int.ofNat 600105282237, Int.negSucc 2141210077528, Int.ofNat 1569788589440, Int.ofNat 212820827640,
    Int.negSucc 1257086211361, Int.ofNat 958826410017, Int.negSucc 235507445239, Int.negSucc 311700162214, Int.ofNat 686865123466, Int.negSucc 619540983029, Int.ofNat 53405184276, Int.ofNat 524515055415,
    Int.negSucc 579208479367, Int.ofNat 148308996544, Int.ofNat 267424482080, Int.negSucc 399082400195, Int.ofNat 316992869189, Int.negSucc 22474183323, Int.negSucc 122687144758, Int.ofNat 142927021060,
    Int.negSucc 156433964717, Int.ofNat 66116663410, Int.negSucc 53626756504, Int.ofNat 13680094245, Int.negSucc 9482739153, Int.ofNat 1600678630, Int.negSucc 996395782, Int.ofNat 114622495
],
  [
    Int.negSucc 606226381872891119, Int.ofNat 1156525678679235034, Int.negSucc 988103505509459640, Int.ofNat 708681381774607172, Int.negSucc 330805672506482403, Int.negSucc 111818779183188137, Int.ofNat 559912145317232547, Int.negSucc 936425772420741966,
    Int.ofNat 1167751905823940849, Int.negSucc 1210903364145369567, Int.ofNat 1072964045790148985, Int.negSucc 810804603648011882, Int.ofNat 509124089537111894, Int.negSucc 247323450372565162, Int.ofNat 72075484803839126, Int.ofNat 11615783913273701,
    Int.negSucc 29572670370573347, Int.ofNat 17397274146563114, Int.negSucc 2249019807030303, Int.negSucc 4430653471661942, Int.ofNat 3549103675132634, Int.negSucc 453105867190362, Int.negSucc 1158757245107090, Int.ofNat 868754646203163,
    Int.ofNat 4522468569528, Int.negSucc 391965956160586, Int.ofNat 211732287412324, Int.ofNat 77526346941244, Int.negSucc 151706312347773, Int.ofNat 44445825117321, Int.ofNat 56335906323154, Int.negSucc 57604638912495,
    Int.ofNat 5350736538503, Int.ofNat 23812075082125, Int.negSucc 11989102001031, Int.negSucc 7805878103431, Int.ofNat 8432165281209, Int.ofNat 4391755950650, Int.negSucc 11297188059203, Int.ofNat 5175704988537,
    Int.ofNat 4662984884514, Int.negSucc 7663129887152, Int.ofNat 3864642287355, Int.ofNat 812102515330, Int.negSucc 2389622589145, Int.ofNat 1675038937865, Int.negSucc 1331025481552, Int.ofNat 1283560197189,
    Int.negSucc 164425258812, Int.negSucc 1602464015869, Int.ofNat 2321700332752, Int.negSucc 1171666467881, Int.negSucc 936358396776, Int.ofNat 2160871133699, Int.negSucc 1322263249618, Int.negSucc 460121245696,
    Int.ofNat 1278064760992, Int.negSucc 911087272650, Int.ofNat 152624589949, Int.ofNat 476242079349, Int.negSucc 719309575952, Int.ofNat 505709128527, Int.ofNat 62958384161, Int.negSucc 537610189901,
    Int.ofNat 529574672370, Int.negSucc 120781443279, Int.negSucc 324879479607, Int.ofNat 451206986546, Int.negSucc 210625541812, Int.ofNat 27402671417, Int.ofNat 126509527666, Int.negSucc 185003295731,
    Int.ofNat 104437427513, Int.negSucc 93030687902, Int.ofNat 28635444241, Int.negSucc 20972421095, Int.ofNat 4140098453, Int.negSucc 2678821062, Int.ofNat 355159159, Int.negSucc 209809183
],
  [
    Int.negSucc 69383022186605596, Int.ofNat 180334463871797236, Int.negSucc 300630444442081620, Int.ofNat 485374529924171135, Int.negSucc 708266682867509852, Int.ofNat 930441667625995071, Int.negSucc 1104759156319741988, Int.ofNat 1186483293170395467,
    Int.negSucc 1148043237121770316, Int.ofNat 991509492315198538, Int.negSucc 751363822719762648, Int.ofNat 483972567631656156, Int.negSucc 247323450372565162, Int.ofNat 80543086339404370, Int.ofNat 6827387864460016, Int.negSucc 31461213286770792,
    Int.ofNat 22475902070169428, Int.negSucc 6033770403432200, Int.negSucc 3730802598604005, Int.ofNat 4854219261001396, Int.negSucc 1801163208880397, Int.negSucc 808077723655927, Int.ofNat 1287088263012667, Int.negSucc 456308619613545,
    Int.negSucc 299187675323678, Int.ofNat 389182725019292, Int.negSucc 82255856649981, Int.negSucc 148324734523264, Int.ofNat 130174691819340, Int.ofNat 2106744154076, Int.negSucc 72180959460629, Int.ofNat 43638797304548,
    Int.ofNat 9979929765070, Int.negSucc 25224988310606, Int.ofNat 5571991378994, Int.ofNat 10758924484976, Int.negSucc 5764456385802, Int.negSucc 7511584125616, Int.ofNat 10928807609420, Int.negSucc 2405974954791,
    Int.negSucc 6414245642333, Int.ofNat 7266172501088, Int.negSucc 2485485250025, Int.negSucc 1635185940491, Int.ofNat 2369448836529, Int.negSucc 1484314667400, Int.ofNat 1250414260644, Int.negSucc 1183722140835,
    Int.negSucc 171936247212, Int.ofNat 1913098940467, Int.negSucc 2263201752225, Int.ofNat 820583498161, Int.ofNat 1369152421064, Int.negSucc 2228584761190, Int.ofNat 987345838463, Int.ofNat 780165120864,
    Int.negSucc 1353721788566, Int.ofNat 721891637166, Int.ofNat 51526213795, Int.negSucc 489042704432, Int.ofNat 692758533302, Int.negSucc 465652203990, Int.negSucc 148527587032, Int.ofNat 613394348407,
    Int.negSucc 501053089375, Int.negSucc 9436385359, Int.ofNat 371422378412, Int.negSucc 378619008351, Int.ofNat 242203872401, Int.ofNat 36158002672, Int.negSucc 159099596269, Int.ofNat 139196525260,
    Int.negSucc 141105196746, Int.ofNat 53656063420, Int.negSucc 41941632156, Int.ofNat 9760838918, Int.negSucc 6594275990, Int.ofNat 1010817961, Int.negSucc 616547800, Int.ofNat 63544370
],
  [
    Int.ofNat 465259403253256351, Int.negSucc 947711522216080529, Int.ofNat 994656923830970704, Int.negSucc 1057742318068915165, Int.ofNat 1115662525024445387, Int.negSucc 1142699210158991690, Int.ofNat 1114669000663433406, Int.negSucc 1016810493910223146,
    Int.ofNat 850919479434245840, Int.negSucc 637921987786914046, Int.ofNat 413166043701543888, Int.negSucc 215120527237687580, Int.ofNat 72075484803839126, Int.ofNat 6827387864460016, Int.negSucc 31928507706180667, Int.ofNat 25177829558221858,
    Int.negSucc 8912873027860741, Int.negSucc 2643147070734217, Int.ofNat 5614528283949517, Int.negSucc 3110373889219474, Int.negSucc 131389364894626, Int.ofNat 1458668853505344, Int.negSucc 950893683627501, Int.negSucc 27836101552163,
    Int.ofNat 462496946912316, Int.negSucc 279161410450264, Int.negSucc 57021442358954, Int.ofNat 179807722130176, Int.negSucc 81863125819008, Int.negSucc 46265328904734, Int.ofNat 74333129355025, Int.negSucc 23150072463009,
    Int.negSucc 22625176367653, Int.ofNat 22075614505792, Int.ofNat 1769452891397, Int.negSucc 12016558701785, Int.ofNat 1834481616272, Int.ofNat 10256956813836, Int.negSucc 9550532290237, Int.negSucc 605312762047,
    Int.ofNat 7806432807675, Int.negSucc 6417425372517, Int.ofNat 1109459912580, Int.ofNat 2279873285684, Int.negSucc 2345046985732, Int.ofNat 1351762282609, Int.negSucc 1246075419697, Int.ofNat 890144099271,
    Int.ofNat 674297117374, Int.negSucc 2157289558015, Int.ofNat 2037646317752, Int.negSucc 245772266847, Int.negSucc 1698650461614, Int.ofNat 2067220462495, Int.negSucc 597934574308, Int.negSucc 1013464502994,
    Int.ofNat 1264536987990, Int.negSucc 590592114217, Int.negSucc 118791727994, Int.ofNat 617530556528, Int.negSucc 714241634190, Int.ofNat 326418643865, Int.ofNat 289210080631, Int.negSucc 610353547528,
    Int.ofNat 403062179574, Int.ofNat 53713650278, Int.negSucc 397597268984, Int.ofNat 426134739111, Int.negSucc 131329936763, Int.negSucc 48205228477, Int.ofNat 145645253289, Int.negSucc 181708546522,
    Int.ofNat 88992621903, Int.negSucc 75371422976, Int.ofNat 20924121018, Int.negSucc 14845546026, Int.ofNat 2643384341, Int.negSucc 1669594225, Int.ofNat 197280227, Int.negSucc 114247335
],
  [
    Int.negSucc 539918588730582598, Int.ofNat 1078268106414209256, Int.negSucc 1070846015411924073, Int.ofNat 1050067335493719656, Int.negSucc 1005615805182777691, Int.ofNat 927659799415161521, Int.negSucc 811018818405948719, Int.ofNat 658984250712020335,
    Int.negSucc 484988351405979391, Int.ofNat 310559703397662169, Int.negSucc 159441777950845595, Int.ofNat 49857310852759186, Int.ofNat 11615783913273701, Int.negSucc 31461213286770792, Int.ofNat 25177829558221858, Int.negSucc 9979954253672195,
    Int.negSucc 1867452480167137, Int.ofNat 5929971853352718, Int.negSucc 4094201235203649, Int.ofNat 620385203958343, Int.ofNat 1397166711026975, Int.negSucc 1354413936144510, Int.ofNat 341130564339708, Int.ofNat 404016112019387,
    Int.negSucc 445794105514237, Int.ofNat 98252427027381, Int.ofNat 164881368585640, Int.negSucc 161205607428477, Int.ofNat 17138166301884, Int.ofNat 77511832858782, Int.negSucc 61393839787824, Int.negSucc 148824634725,
    Int.ofNat 29766167813920, Int.negSucc 14875751655252, Int.negSucc 8465962294713, Int.ofNat 10784935974926, Int.ofNat 2897466314716, Int.negSucc 11819427225377, Int.ofNat 6926918818305, Int.ofNat 3824730464971,
    Int.negSucc 8448485055998, Int.ofNat 4979401268616, Int.ofNat 413614302708, Int.negSucc 2759909116686, Int.ofNat 2074140790096, Int.negSucc 1142412402411, Int.ofNat 1109921770063, Int.negSucc 611696278729,
    Int.negSucc 1060771063921, Int.ofNat 2302627283432, Int.negSucc 1727976910698, Int.negSucc 205066598135, Int.ofNat 1991881232810, Int.negSucc 1937829621147, Int.ofNat 188649736299, Int.ofNat 1254248791268,
    Int.negSucc 1248003691371, Int.ofNat 382126689380, Int.ofNat 343142030871, Int.negSucc 630335902512, Int.ofNat 624832420347, Int.negSucc 235351810424, Int.negSucc 360056791541, Int.ofNat 638694814838,
    Int.negSucc 355788389855, Int.negSucc 181886112741, Int.ofNat 450420791195, Int.negSucc 322981058334, Int.ofNat 144545643780, Int.ofNat 92355867321, Int.negSucc 185800259878, Int.ofNat 128025583860,
    Int.negSucc 120428533834, Int.ofNat 40601830374, Int.negSucc 30490790571, Int.ofNat 6348434739, Int.negSucc 4167126974, Int.ofNat 566071758, Int.negSucc 337382974, Int.ofNat 30173034
]
]

private def bx_HH_4_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 411243425558533811, Int.negSucc 812844091477463668, Int.ofNat 783151141927298705, Int.negSucc 731591266923183254, Int.ofNat 656634264729852381, Int.negSucc 558908249828504774, Int.ofNat 442980128905580441, Int.negSucc 318173778910288872,
    Int.ofNat 197623453219824277, Int.negSucc 95344365361691053, Int.ofNat 22112454884189414, Int.ofNat 18139784395202369, Int.negSucc 29572670370573347, Int.ofNat 22475902070169428, Int.negSucc 8912873027860741, Int.negSucc 1867452480167137,
    Int.ofNat 6002682697475114, Int.negSucc 4607925384001728, Int.ofNat 1189872742787538, Int.ofNat 1224916594646808, Int.negSucc 1612488719971767, Int.ofNat 704357320157296, Int.ofNat 248035894666065, Int.negSucc 541047842761258,
    Int.ofNat 271394643792312, Int.ofNat 87243874009662, Int.negSucc 206708769929642, Int.ofNat 97728165305867, Int.ofNat 46021217192023, Int.negSucc 86885332054583, Int.ofNat 35502800608272, Int.ofNat 20959608634609,
    Int.negSucc 29528423408525, Int.ofNat 4697373547322, Int.ofNat 13090344492946, Int.negSucc 7146517869172, Int.negSucc 7584003050520, Int.ofNat 11890518639616, Int.negSucc 3375206886152, Int.negSucc 6518929636779,
    Int.ofNat 8239434359042, Int.negSucc 3175193899820, Int.negSucc 1654579510742, Int.ofNat 2859126711517, Int.negSucc 1793627651320, Int.ofNat 1030355942598, Int.negSucc 1073015814148, Int.ofNat 197369790552,
    Int.ofNat 1585023230550, Int.negSucc 2361536245804, Int.ofNat 1285338153281, Int.ofNat 848303657714, Int.negSucc 2198485949021, Int.ofNat 1556871925747, Int.ofNat 288753873584, Int.negSucc 1405279074178,
    Int.ofNat 1030932853556, Int.negSucc 171869555732, Int.negSucc 380635501760, Int.ofNat 689146757242, Int.negSucc 615495611168, Int.ofNat 84232772090, Int.ofNat 500672973840, Int.negSucc 609337261412,
    Int.ofNat 210738524672, Int.ofNat 239761922828, Int.negSucc 429664302074, Int.ofNat 357655228496, Int.negSucc 39711497280, Int.negSucc 120019555359, Int.ofNat 153288763976, Int.negSucc 167897618485,
    Int.ofNat 70779339927, Int.negSucc 56891064771, Int.ofNat 13980865146, Int.negSucc 9580813306, Int.ofNat 1502128490, Int.negSucc 923540199, Int.ofNat 94222780, Int.negSucc 53354544
],
  [
    Int.negSucc 229181051385917227, Int.ofNat 448896759377906574, Int.negSucc 420823418977680754, Int.ofNat 375310657107339266, Int.negSucc 314883736804063773, Int.ofNat 243966564777491311, Int.negSucc 169060229290706313, Int.ofNat 98168992001720533,
    Int.negSucc 39329524308783753, Int.negSucc 1459849199022032, Int.ofNat 22132861660183880, Int.negSucc 25321053154168466, Int.ofNat 17397274146563114, Int.negSucc 6033770403432200, Int.negSucc 2643147070734217, Int.ofNat 5929971853352718,
    Int.negSucc 4607925384001728, Int.ofNat 1400268366587940, Int.ofNat 1090547190261716, Int.negSucc 1739498133102124, Int.ofNat 980719291435365, Int.ofNat 63128627389076, Int.negSucc 564618645055604, Int.ofNat 420265676628950,
    Int.negSucc 26932961000290, Int.negSucc 207733757754669, Int.ofNat 171333240152536, Int.negSucc 11439689134156, Int.negSucc 88355260761230, Int.ofNat 71708568536712, Int.negSucc 3876538086921, Int.negSucc 33713327353072,
    Int.ofNat 21635050270277, Int.ofNat 5787893387885, Int.negSucc 14039558255416, Int.ofNat 1333805669341, Int.ofNat 11358371429733, Int.negSucc 9999407262407, Int.negSucc 824427824387, Int.ofNat 8589711488641,
    Int.negSucc 7110990761214, Int.ofNat 1118322685286, Int.ofNat 2712403107027, Int.negSucc 2811647959692, Int.ofNat 1409133237762, Int.negSucc 886194860305, Int.ofNat 820187456308, Int.ofNat 293168076912,
    Int.negSucc 1913739742707, Int.ofNat 2204770931671, Int.negSucc 700828141572, Int.negSucc 1298031022387, Int.ofNat 2209902238359, Int.negSucc 1186964769039, Int.negSucc 689024634048, Int.ofNat 1470155403623,
    Int.negSucc 895600971815, Int.negSucc 14103024392, Int.ofNat 580663772382, Int.negSucc 694026779639, Int.ofNat 463522024306, Int.ofNat 57413720069, Int.negSucc 539042606638, Int.ofNat 565060669018,
    Int.negSucc 143513593795, Int.negSucc 339523731632, Int.ofNat 479000986508, Int.negSucc 229858000473, Int.ofNat 32151576990, Int.ofNat 137109551091, Int.negSucc 196743817164, Int.ofNat 109431910834,
    Int.negSucc 95760410786, Int.ofNat 28152849600, Int.negSucc 20261547011, Int.ofNat 3686304252, Int.negSucc 2344543162, Int.ofNat 273519922, Int.negSucc 158883352, Int.ofNat 11797557
],
  [
    Int.ofNat 90276651144294425, Int.negSucc 174686466976850759, Int.ofNat 157669272627476588, Int.negSucc 131266401272687028, Int.ofNat 98421872327998573, Int.negSucc 63108324283089409, Int.ofNat 29887006040896570, Int.negSucc 3113495382762655,
    Int.negSucc 14087834331753674, Int.ofNat 20751252579692255, Int.negSucc 18451591839559524, Int.ofNat 10821149146879366, Int.negSucc 2249019807030303, Int.negSucc 3730802598604005, Int.ofNat 5614528283949517, Int.negSucc 4094201235203649,
    Int.ofNat 1189872742787538, Int.ofNat 1090547190261716, Int.negSucc 1775462284697522, Int.ofNat 1126649527275863, Int.negSucc 80255973554247, Int.negSucc 546630533192536, Int.ofNat 524005432715059, Int.negSucc 143627989329069,
    Int.negSucc 173438288896085, Int.ofNat 222064890793584, Int.negSucc 78362648139307, Int.negSucc 65779409343540, Int.ofNat 96504087920765, Int.negSucc 37363322211022, Int.negSucc 24236273729272, Int.ofNat 34949834507911,
    Int.negSucc 8543399889891, Int.negSucc 13680455087126, Int.ofNat 10863300633674, Int.ofNat 5189619406472, Int.negSucc 12935798046068, Int.ofNat 6293016279614, Int.ofNat 4940977818264, Int.negSucc 9259226301550,
    Int.ofNat 5064094117616, Int.ofNat 897920630914, Int.negSucc 3245281914661, Int.ofNat 2343880484133, Int.negSucc 1049702590193, Int.ofNat 807865314048, Int.negSucc 637164293872, Int.negSucc 791497494197,
    Int.ofNat 2262049241610, Int.negSucc 1940730180104, Int.ofNat 94385488901, Int.ofNat 1818547117691, Int.negSucc 2162175827734, Int.ofNat 627027457239, Int.ofNat 1125254668682, Int.negSucc 1469129942215,
    Int.ofNat 580354402194, Int.ofNat 268419929379, Int.negSucc 579923498988, Int.ofNat 655394050170, Int.negSucc 402587469583, Int.negSucc 195170485714, Int.ofNat 639866492101, Int.negSucc 502607210327,
    Int.negSucc 29541706750, Int.ofNat 402573428446, Int.negSucc 401417068290, Int.ofNat 244275527573, Int.ofNat 52030390610, Int.negSucc 176414072760, Int.ofNat 146567051342, Int.negSucc 143718493014,
    Int.ofNat 51588450469, Int.negSucc 39309137590, Int.ofNat 8360172296, Int.negSucc 5519625767, Int.ofNat 738742522, Int.negSucc 440991929, Int.ofNat 37180726, Int.negSucc 20537456
],
  [
    Int.negSucc 19719253211853009, Int.ofNat 36984225477885857, Int.negSucc 30042827640207180, Int.ofNat 19826255310471178, Int.negSucc 8172390350874485, Int.negSucc 2758953856075899, Int.ofNat 10924257410273947, Int.negSucc 14909168956522954,
    Int.ofNat 14366158606739796, Int.negSucc 10187364214633732, Int.ofNat 4258675481120679, Int.ofNat 1192246535424804, Int.negSucc 4430653471661942, Int.ofNat 4854219261001396, Int.negSucc 3110373889219474, Int.ofNat 620385203958343,
    Int.ofNat 1224916594646808, Int.negSucc 1739498133102124, Int.ofNat 1126649527275863, Int.negSucc 133513206755863, Int.negSucc 525232762986193, Int.ofNat 581066975619910, Int.negSucc 234889290985494, Int.negSucc 125559844631945,
    Int.ofNat 247336699091700, Int.negSucc 139279296409789, Int.negSucc 27943583019319, Int.ofNat 105138134905891, Int.negSucc 70087776176040, Int.negSucc 3233724901242, Int.ofNat 39511355944439, Int.negSucc 24601336091496,
    Int.negSucc 5719487626931, Int.ofNat 16373366400739, Int.negSucc 4049518817629, Int.negSucc 10905730794526, Int.ofNat 11910069866304, Int.negSucc 1302597382461, Int.negSucc 8191279573360, Int.ofNat 8646534396034,
    Int.negSucc 2540274641605, Int.negSucc 2529696060591, Int.ofNat 3332100186978, Int.negSucc 1892568242473, Int.ofNat 780763395454, Int.negSucc 721179541777, Int.ofNat 194349835690, Int.ofNat 1403505175608,
    Int.negSucc 2344701999922, Int.ofNat 1408486287819, Int.ofNat 652511685634, Int.negSucc 2094464428259, Int.ofNat 1797453125125, Int.negSucc 70478940068, Int.negSucc 1387743767200, Int.ofNat 1291824407318,
    Int.negSucc 337102798803, Int.negSucc 380506572134, Int.ofNat 700759189179, Int.negSucc 639924262194, Int.ofNat 208352663541, Int.ofNat 365023085812, Int.negSucc 628298429913, Int.ofNat 373801183632,
    Int.ofNat 111068460860, Int.negSucc 442504600982, Int.ofNat 435828831725, Int.negSucc 108036295097, Int.negSucc 79207434862, Int.ofNat 161771288673, Int.negSucc 188336382372, Int.ofNat 85352828923,
    Int.negSucc 69658071930, Int.ofNat 17493822105, Int.negSucc 12042476568, Int.ofNat 1857161106, Int.negSucc 1141708832, Int.ofNat 109518464, Int.negSucc 61855397, Int.ofNat 3564832
],
  [
    Int.negSucc 1634061972133498, Int.ofNat 3831429909627179, Int.negSucc 5331443962962857, Int.ofNat 7246368226420044, Int.negSucc 8857871213100051, Int.ofNat 9458937209274635, Int.negSucc 8588675110519101, Int.ofNat 6228807864787506,
    Int.negSucc 2873548069766772, Int.negSucc 586767352170324, Int.ofNat 3169668585551694, Int.negSucc 4187691771563345, Int.ofNat 3549103675132634, Int.negSucc 1801163208880397, Int.negSucc 131389364894626, Int.ofNat 1397166711026975,
    Int.negSucc 1612488719971767, Int.ofNat 980719291435365, Int.negSucc 80255973554247, Int.negSucc 525232762986193, Int.ofNat 598595199702737, Int.negSucc 283938820429999, Int.negSucc 86263184775179, Int.ofNat 254732611169482,
    Int.negSucc 184299521553545, Int.ofNat 12851876389209, Int.ofNat 100250090129844, Int.negSucc 95436434157529, Int.ofNat 22966040194496, Int.ofNat 34443005729981, Int.negSucc 37769094149766, Int.ofNat 7227704577071,
    Int.ofNat 15785329714873, Int.negSucc 12718957893891, Int.negSucc 4380900740150, Int.ofNat 13853396120608, Int.negSucc 7867477634145, Int.negSucc 4029298297511, Int.ofNat 9915543707512, Int.negSucc 6506172616849,
    Int.negSucc 244615349281, Int.ofNat 3619265063672, Int.negSucc 2957057425512, Int.ofNat 1216545622762, Int.negSucc 543875651257, Int.ofNat 560268477703, Int.ofNat 240422872004, Int.negSucc 1817922704338,
    Int.ofNat 2264020931861, Int.negSucc 778545281623, Int.negSucc 1236735783208, Int.ofNat 2245093928482, Int.negSucc 1422642668588, Int.negSucc 514835579632, Int.ofNat 1604583624244, Int.negSucc 1106181244041,
    Int.ofNat 12956391308, Int.ofNat 614373925373, Int.negSucc 664905156076, Int.ofNat 496822457168, Int.negSucc 84354142714, Int.negSucc 455766727937, Int.ofNat 642556554336, Int.negSucc 279623544856,
    Int.negSucc 271882486558, Int.ofNat 497503383006, Int.negSucc 305130737808, Int.ofNat 98220466899, Int.ofNat 127417803723, Int.negSucc 206464072799, Int.ofNat 125824897982, Int.negSucc 111959508529,
    Int.ofNat 33681212558, Int.negSucc 24313297702, Int.ofNat 4345353931, Int.negSucc 2758097941, Int.ofNat 301831861, Int.negSucc 174534588, Int.ofNat 11371508, Int.negSucc 6113431
],
  [
    Int.ofNat 2162642664996046, Int.negSucc 4282174896031361, Int.ofNat 4106555527721473, Int.negSucc 3683259690443443, Int.ofNat 2890454563398471, Int.negSucc 1682169445752100, Int.ofNat 157159595316849, Int.ofNat 1419765445626557,
    Int.negSucc 2672779435654780, Int.ofNat 3242006130518416, Int.negSucc 2943173357665362, Int.ofNat 1882128516481058, Int.negSucc 453105867190362, Int.negSucc 808077723655927, Int.ofNat 1458668853505344, Int.negSucc 1354413936144510,
    Int.ofNat 704357320157296, Int.ofNat 63128627389076, Int.negSucc 546630533192536, Int.ofNat 581066975619910, Int.negSucc 283938820429999, Int.negSucc 71179104835248, Int.ofNat 254812010468579, Int.negSucc 210808833134871,
    Int.ofNat 45769420108139, Int.ofNat 88360392936922, Int.negSucc 111242283439887, Int.ofNat 47890690509337, Int.ofNat 22683252315038, Int.negSucc 45120024449009, Int.ofNat 21367821842499, Int.ofNat 9949905111497,
    Int.negSucc 18186151671283, Int.ofNat 4151408549209, Int.ofNat 11581277661487, Int.negSucc 12898060448237, Int.ofNat 1975239634016, Int.ofNat 8309846586002, Int.negSucc 9494897636170, Int.ofNat 3436196418191,
    Int.ofNat 2522444198655, Int.negSucc 3852838536802, Int.ofNat 2187948072259, Int.negSucc 770158114912, Int.ofNat 482455602246, Int.negSucc 372602420327, Int.negSucc 839646330415, Int.ofNat 2264610732994,
    Int.negSucc 1911628073791, Int.negSucc 20394004045, Int.ofNat 1861967369676, Int.negSucc 2167369089192, Int.ofNat 735941775850, Int.ofNat 1071870604397, Int.negSucc 1606760679944, Int.ofNat 713050868069,
    Int.ofNat 277381190273, Int.negSucc 618352729111, Int.ofNat 660224200142, Int.negSucc 443127308512, Int.negSucc 109177064827, Int.ofNat 603354461894, Int.negSucc 571478048274, Int.ofNat 83503075411,
    Int.ofNat 353920625817, Int.negSucc 452734832136, Int.ofNat 314834008662, Int.ofNat 21082672524, Int.negSucc 168820534774, Int.ofNat 161309576864, Int.negSucc 161335078295, Int.ofNat 59396861198,
    Int.negSucc 45311902256, Int.ofNat 9456600564, Int.negSucc 6216746903, Int.ofNat 778888554, Int.negSucc 461823739, Int.ofNat 34074216, Int.negSucc 18670485, Int.ofNat 740548
],
  [
    Int.ofNat 347910290852281, Int.negSucc 761895938055824, Int.ofNat 957165695710276, Int.negSucc 1266338523840970, Int.ofNat 1647852571529500, Int.negSucc 2020901656668175, Int.ofNat 2268097009306201, Int.negSucc 2261009228127384,
    Int.ofNat 1909833728074357, Int.negSucc 1217686503528348, Int.ofNat 313925596073242, Int.ofNat 566073437525289, Int.negSucc 1158757245107090, Int.ofNat 1287088263012667, Int.negSucc 950893683627501, Int.ofNat 341130564339708,
    Int.ofNat 248035894666065, Int.negSucc 564618645055604, Int.ofNat 524005432715059, Int.negSucc 234889290985494, Int.negSucc 86263184775179, Int.ofNat 254812010468579, Int.negSucc 219546107243001, Int.ofNat 63867637362123,
    Int.ofNat 77473551259274, Int.negSucc 119037954591133, Int.ofNat 67563022784487, Int.ofNat 8727871429635, Int.negSucc 46791996024264, Int.ofNat 33490452629177, Int.ofNat 779856542588, Int.negSucc 19566922641943,
    Int.ofNat 11980066345872, Int.ofNat 6223951681508, Int.negSucc 14911455120926, Int.ofNat 8089773304125, Int.ofNat 4503801469161, Int.negSucc 10539376207616, Int.ofNat 7222210720038, Int.negSucc 35296244250,
    Int.negSucc 4071358700653, Int.ofNat 3447937779421, Int.negSucc 1415717214567, Int.ofNat 383630695546, Int.negSucc 354133160659, Int.negSucc 56712424204, Int.ofNat 1444368007216, Int.negSucc 2296893270527,
    Int.ofNat 1264331359406, Int.ofNat 838709908434, Int.negSucc 2138465318969, Int.ofNat 1781436331024, Int.negSucc 114488176946, Int.negSucc 1443076175324, Int.ofNat 1465042615672, Int.negSucc 386781620867,
    Int.negSucc 486319957633, Int.ofNat 755421350062, Int.negSucc 601461469307, Int.ofNat 222967769636, Int.ofNat 281914476927, Int.negSucc 614919525517, Int.ofNat 466477858914, Int.ofNat 28842679840,
    Int.negSucc 447835549972, Int.ofNat 484875399003, Int.negSucc 154370622689, Int.negSucc 53372748207, Int.ofNat 170723171239, Int.negSucc 204185890392, Int.ofNat 95251083282, Int.negSucc 77642794490,
    Int.ofNat 19115303207, Int.negSucc 13066746161, Int.ofNat 1882759983, Int.negSucc 1146719455, Int.ofNat 96027899, Int.negSucc 53674610, Int.ofNat 2397059, Int.negSucc 1251606
],
  [
    Int.negSucc 736914861744493, Int.ofNat 1467417612094329, Int.negSucc 1442312915915130, Int.ofNat 1381777398897532, Int.negSucc 1259642667151153, Int.ofNat 1046906080465385, Int.negSucc 723234833366919, Int.ofNat 293795133183619,
    Int.ofNat 196358056992568, Int.negSucc 659102636595421, Int.ofNat 981098512652642, Int.negSucc 1063237165879607, Int.ofNat 868754646203163, Int.negSucc 456308619613545, Int.negSucc 27836101552163, Int.ofNat 404016112019387,
    Int.negSucc 541047842761258, Int.ofNat 420265676628950, Int.negSucc 143627989329069, Int.negSucc 125559844631945, Int.ofNat 254732611169482, Int.negSucc 210808833134871, Int.ofNat 63867637362123, Int.ofNat 73296927171653,
    Int.negSucc 121894039182346, Int.ofNat 79639127879109, Int.negSucc 3132738345390, Int.negSucc 45287472964460, Int.ofNat 42139566114678, Int.negSucc 9031032846569, Int.negSucc 17540920022988, Int.ofNat 17898441100924,
    Int.negSucc 454925573910, Int.negSucc 13776272428656, Int.ofNat 12788574005534, Int.negSucc 694184877325, Int.negSucc 9409240623159, Int.ofNat 9926198032469, Int.negSucc 3413588183695, Int.negSucc 2934535049890,
    Int.ofNat 4438222911675, Int.negSucc 2427860178415, Int.ofNat 582834837849, Int.negSucc 227022087331, Int.ofNat 262284042370, Int.ofNat 506664817300, Int.negSucc 1911037169961, Int.ofNat 2180338259551,
    Int.negSucc 474476616766, Int.negSucc 1548180267806, Int.ofNat 2276766995616, Int.negSucc 1294280910280, Int.negSucc 628275053758, Int.ofNat 1727524895672, Int.negSucc 1176418454054, Int.negSucc 67494161253,
    Int.ofNat 726103785996, Int.negSucc 662793312564, Int.ofNat 458259048946, Int.negSucc 113732887882, Int.negSucc 416402406383, Int.ofNat 669918304578, Int.negSucc 343046297985, Int.negSucc 235780972135,
    Int.ofNat 510681873029, Int.negSucc 353408241363, Int.ofNat 135417959592, Int.ofNat 127829888441, Int.negSucc 217613021951, Int.ofNat 137246012588, Int.negSucc 121564391012, Int.ofNat 35805492724,
    Int.negSucc 25580331934, Int.ofNat 4263231373, Int.negSucc 2672955179, Int.ofNat 254780476, Int.negSucc 145416021, Int.ofNat 7322548, Int.negSucc 3884509, Int.ofNat 79366
]
]

private def bx_HH_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 29303059859867, Int.negSucc 37009363857122, Int.negSucc 27696756052884, Int.ofNat 134133383349513, Int.negSucc 277657509455347, Int.ofNat 446574378739304, Int.negSucc 618828288607234, Int.ofNat 760510268768074,
    Int.negSucc 829747360040384, Int.ofNat 787761327602951, Int.negSucc 615583821280385, Int.ofNat 331172625858196, Int.ofNat 4522468569528, Int.negSucc 299187675323678, Int.ofNat 462496946912316, Int.negSucc 445794105514237,
    Int.ofNat 271394643792312, Int.negSucc 26932961000290, Int.negSucc 173438288896085, Int.ofNat 247336699091700, Int.negSucc 184299521553545, Int.ofNat 45769420108139, Int.ofNat 77473551259274, Int.negSucc 121894039182346,
    Int.ofNat 83551493603920, Int.negSucc 9777557821134, Int.negSucc 42948970269439, Int.ofNat 47293167821546, Int.negSucc 17009920213139, Int.negSucc 13842346721386, Int.ofNat 21425786569001, Int.negSucc 6890217082949,
    Int.negSucc 10786134003514, Int.ofNat 15454269570212, Int.negSucc 6061807659732, Int.negSucc 6497362023301, Int.ofNat 11289046105974, Int.negSucc 6812349015517, Int.negSucc 561917198232, Int.ofNat 4595259017121,
    Int.negSucc 3780020649554, Int.ofNat 1285159103860, Int.negSucc 210496355164, Int.ofNat 212173293313, Int.ofNat 29384994034, Int.negSucc 1167521043841, Int.ofNat 2281204728341, Int.negSucc 1593895553007,
    Int.negSucc 522250434952, Int.ofNat 2130109971389, Int.negSucc 2021671614508, Int.ofNat 471319328365, Int.ofNat 1222079775686, Int.negSucc 1680949726396, Int.ofNat 700497461796, Int.ofNat 408818588608,
    Int.negSucc 730817823351, Int.ofNat 647343649147, Int.negSucc 383730611244, Int.negSucc 118001950238, Int.ofNat 582314100704, Int.negSucc 587260664974, Int.ofNat 130492643359, Int.ofNat 340521218465,
    Int.negSucc 490107849851, Int.ofNat 352089706556, Int.ofNat 13333574061, Int.negSucc 174562488140, Int.ofNat 173908036760, Int.negSucc 172169680079, Int.ofNat 61920626755, Int.negSucc 46549366901,
    Int.ofNat 9039303053, Int.negSucc 5849353485, Int.ofNat 636890110, Int.negSucc 371607446, Int.ofNat 21139316, Int.negSucc 11398964, Int.ofNat 261249, Int.negSucc 132221
],
  [
    Int.ofNat 300435424617516, Int.negSucc 603851406448537, Int.ofNat 611400050564505, Int.negSucc 617908628322174, Int.ofNat 615003305187590, Int.negSucc 590713659463671, Int.ofNat 532508726748164, Int.negSucc 429355968872893,
    Int.ofNat 278111233497198, Int.negSucc 87999866568758, Int.negSucc 114714371534770, Int.ofNat 289722011974751, Int.negSucc 391965956160586, Int.ofNat 389182725019292, Int.negSucc 279161410450264, Int.ofNat 98252427027381,
    Int.ofNat 87243874009662, Int.negSucc 207733757754669, Int.ofNat 222064890793584, Int.negSucc 139279296409789, Int.ofNat 12851876389209, Int.ofNat 88360392936922, Int.negSucc 119037954591133, Int.ofNat 79639127879109,
    Int.negSucc 9777557821134, Int.negSucc 41801317439316, Int.ofNat 49547931478621, Int.negSucc 22230539581082, Int.negSucc 10262303493549, Int.ofNat 22777827938650, Int.negSucc 11979216312239, Int.negSucc 7039819987474,
    Int.ofNat 16303439415960, Int.negSucc 10340398724087, Int.negSucc 2706695354593, Int.ofNat 11203543419159, Int.negSucc 9619231951303, Int.ofNat 2239086700010, Int.ofNat 3791216889550, Int.negSucc 4914906404550,
    Int.ofNat 2452162963718, Int.negSucc 338382542674, Int.negSucc 30299911034, Int.negSucc 93134822662, Int.negSucc 490276505168, Int.ofNat 1707635342264, Int.negSucc 2133493435613, Int.ofNat 748786686805,
    Int.ofNat 1387526145431, Int.negSucc 2282590641466, Int.ofNat 1480547486964, Int.ofNat 232190332164, Int.negSucc 1621630002110, Int.ofNat 1491336678061, Int.negSucc 247632536274, Int.negSucc 692068103863,
    Int.ofNat 828328811941, Int.negSucc 516651328519, Int.ofNat 141564318166, Int.ofNat 279234452571, Int.negSucc 604105892278, Int.ofNat 492152485295, Int.ofNat 16095076249, Int.negSucc 472200207644,
    Int.ofNat 515020056063, Int.negSucc 167522177150, Int.negSucc 56091929388, Int.ofNat 185349098960, Int.negSucc 216768501459, Int.ofNat 98293869977, Int.negSucc 78494569351, Int.ofNat 17930115698,
    Int.negSucc 12013660795, Int.ofNat 1500794241, Int.negSucc 896388896, Int.ofNat 57740222, Int.negSucc 31665974, Int.ofNat 815098, Int.negSucc 417819, Int.ofNat 0
],
  [
    Int.negSucc 116869483428961, Int.ofNat 226220669379683, Int.negSucc 203412029473342, Int.ofNat 164160505208557, Int.negSucc 107688954089706, Int.ofNat 34101486542174, Int.ofNat 53495422187675, Int.negSucc 148052207128230,
    Int.ofNat 236990459660036, Int.negSucc 303420908596962, Int.ofNat 328720875078389, Int.negSucc 298944611927749, Int.ofNat 211732287412324, Int.negSucc 82255856649981, Int.negSucc 57021442358954, Int.ofNat 164881368585640,
    Int.negSucc 206708769929642, Int.ofNat 171333240152536, Int.negSucc 78362648139307, Int.negSucc 27943583019319, Int.ofNat 100250090129844, Int.negSucc 111242283439887, Int.ofNat 67563022784487, Int.negSucc 3132738345390,
    Int.negSucc 42948970269439, Int.ofNat 49547931478621, Int.negSucc 24130914636522, Int.negSucc 8086679374908, Int.ofNat 23176122215193, Int.negSucc 15322443978877, Int.negSucc 3422253369435, Int.ofNat 15918376246244,
    Int.negSucc 13364711141493, Int.ofNat 1052652319792, Int.ofNat 9779326269126, Int.negSucc 11434888163808, Int.ofNat 5063728939899, Int.ofNat 2248765066140, Int.negSucc 5268491609128, Int.ofNat 3736891115947,
    Int.negSucc 919693235882, Int.negSucc 228537770989, Int.negSucc 64515569443, Int.negSucc 55254959089, Int.ofNat 1052549860469, Int.negSucc 2080419338532, Int.ofNat 1760091328635, Int.ofNat 278987202867,
    Int.negSucc 2101092793426, Int.ofNat 2177569839518, Int.negSucc 764281127692, Int.negSucc 1049355911377, Int.ofNat 1827438595829, Int.negSucc 1032837714209, Int.negSucc 310338085391, Int.ofNat 897891928706,
    Int.negSucc 652506762929, Int.ofNat 346131151877, Int.negSucc 40676395256, Int.negSucc 433963903816, Int.ofNat 671029947672, Int.negSucc 333079940167, Int.negSucc 258359248955, Int.ofNat 538507321566,
    Int.negSucc 371092994189, Int.ofNat 132431250613, Int.ofNat 146996936224, Int.negSucc 234516432943, Int.ofNat 141902437869, Int.negSucc 122070429315, Int.ofNat 33219285941, Int.negSucc 23140596283,
    Int.ofNat 3334677547, Int.negSucc 2042068589, Int.ofNat 149371860, Int.negSucc 83366472, Int.ofNat 2413946, Int.negSucc 1253459, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90399288981219, Int.ofNat 184648965550572, Int.negSucc 195382083660135, Int.ofNat 211691358336002, Int.negSucc 230380316143898, Int.ofNat 247445097178713, Int.negSucc 256823945823591, Int.ofNat 252197027453019,
    Int.negSucc 226837046276179, Int.ofNat 176999111306483, Int.negSucc 103076000194816, Int.ofNat 13203532036778, Int.ofNat 77526346941244, Int.negSucc 148324734523264, Int.ofNat 179807722130176, Int.negSucc 161205607428477,
    Int.ofNat 97728165305867, Int.negSucc 11439689134156, Int.negSucc 65779409343540, Int.ofNat 105138134905891, Int.negSucc 95436434157529, Int.ofNat 47890690509337, Int.ofNat 8727871429635, Int.negSucc 45287472964460,
    Int.ofNat 47293167821546, Int.negSucc 22230539581082, Int.negSucc 8086679374908, Int.ofNat 23324384794643, Int.negSucc 16981227768663, Int.negSucc 1068991551017, Int.ofNat 15096161216199, Int.negSucc 15378655538232,
    Int.ofNat 4225038725718, Int.ofNat 7894297417612, Int.negSucc 12255991018523, Int.ofNat 7700528260305, Int.ofNat 263406492549, Int.negSucc 5021392604710, Int.ofNat 4809408397313, Int.negSucc 2015707489053,
    Int.negSucc 125365812789, Int.ofNat 203925245798, Int.ofNat 76970401093, Int.ofNat 582300088447, Int.negSucc 1686964547566, Int.ofNat 2116437079426, Int.negSucc 799915825256, Int.negSucc 1387187508378,
    Int.ofNat 2415925073617, Int.negSucc 1573262002505, Int.negSucc 197453903501, Int.ofNat 1553459210822, Int.negSucc 1613370903526, Int.ofNat 442616041991, Int.ofNat 681978032537, Int.negSucc 853820569608,
    Int.ofNat 572154165557, Int.negSucc 237570809931, Int.negSucc 208133465420, Int.ofNat 592867756235, Int.negSucc 560389508030, Int.ofNat 96019385093, Int.ofNat 381599411815, Int.negSucc 518725245360,
    Int.ofNat 350051652238, Int.ofNat 39713795015, Int.negSucc 200647077455, Int.ofNat 183372129449, Int.negSucc 173774441248, Int.ofNat 57340798236, Int.negSucc 41749202796, Int.ofNat 6986456286,
    Int.negSucc 4394748017, Int.ofNat 366301804, Int.negSucc 208196261, Int.ofNat 6794812, Int.negSucc 3574680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 84692434409079, Int.negSucc 167533984458115, Int.ofNat 161660273129962, Int.negSucc 150823587145310, Int.ofNat 133648783098590, Int.negSucc 108694113728166, Int.ofNat 74879108422054, Int.negSucc 32388451731073,
    Int.negSucc 16802507334524, Int.ofNat 67862229647128, Int.negSucc 113527188949812, Int.ofNat 144352058315307, Int.negSucc 151706312347773, Int.ofNat 130174691819340, Int.negSucc 81863125819008, Int.ofNat 17138166301884,
    Int.ofNat 46021217192023, Int.negSucc 88355260761230, Int.ofNat 96504087920765, Int.negSucc 70087776176040, Int.ofNat 22966040194496, Int.ofNat 22683252315038, Int.negSucc 46791996024264, Int.ofNat 42139566114678,
    Int.negSucc 17009920213139, Int.negSucc 10262303493549, Int.ofNat 23176122215193, Int.negSucc 16981227768663, Int.negSucc 346062118122, Int.ofNat 14542711282891, Int.negSucc 16300950957929, Int.ofNat 6449979238406,
    Int.ofNat 6271842915000, Int.negSucc 12431826561860, Int.ofNat 9625450761852, Int.negSucc 1777067226695, Int.negSucc 4477711708862, Int.ofNat 5566117807454, Int.negSucc 3132873237476, Int.ofNat 320508970491,
    Int.ofNat 578558860142, Int.negSucc 95291971602, Int.ofNat 178725400831, Int.negSucc 1162842019876, Int.ofNat 1993952104934, Int.negSucc 1548190105146, Int.negSucc 296383972902, Int.ofNat 2126385166050,
    Int.negSucc 2205759696373, Int.ofNat 737544688861, Int.ofNat 924148327504, Int.negSucc 1798959029037, Int.ofNat 1250654642782, Int.ofNat 136490989067, Int.negSucc 958556391191, Int.ofNat 843978394007,
    Int.negSucc 355386343085, Int.negSucc 23478778585, Int.ofNat 345907075200, Int.negSucc 595165821621, Int.ofNat 447448180658, Int.ofNat 83865975173, Int.negSucc 526070620281, Int.ofNat 524986853176,
    Int.negSucc 135501524030, Int.negSucc 96320529413, Int.ofNat 205766254856, Int.negSucc 223687161636, Int.ofNat 91860585770, Int.negSucc 70408379486, Int.ofNat 13796896903, Int.negSucc 8935381085,
    Int.ofNat 852119616, Int.negSucc 493617939, Int.ofNat 18200390, Int.negSucc 9702703, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14649436497017, Int.negSucc 31639713718946, Int.ofNat 38563478719140, Int.negSucc 49749215290140, Int.ofNat 64525997776107, Int.negSucc 81665081009889, Int.ofNat 99269143496177, Int.negSucc 114529435573293,
    Int.ofNat 124040338547527, Int.negSucc 123922120385523, Int.ofNat 111095520076083, Int.negSucc 83979691158031, Int.ofNat 44445825117321, Int.ofNat 2106744154076, Int.negSucc 46265328904734, Int.ofNat 77511832858782,
    Int.negSucc 86885332054583, Int.ofNat 71708568536712, Int.negSucc 37363322211022, Int.negSucc 3233724901242, Int.ofNat 34443005729981, Int.negSucc 45120024449009, Int.ofNat 33490452629177, Int.negSucc 9031032846569,
    Int.negSucc 13842346721386, Int.ofNat 22777827938650, Int.negSucc 15322443978877, Int.negSucc 1068991551017, Int.ofNat 14542711282891, Int.negSucc 16473711810140, Int.ofNat 7542944641346, Int.ofNat 5009674411510,
    Int.negSucc 12296541349514, Int.ofNat 10739782863426, Int.negSucc 3481483330740, Int.negSucc 3582001716267, Int.ofNat 5974772630221, Int.negSucc 4003677004743, Int.ofNat 944222938497, Int.ofNat 648910427186,
    Int.negSucc 416426472255, Int.negSucc 69131750804, Int.negSucc 634729631088, Int.ofNat 1764308174840, Int.negSucc 1932186056374, Int.ofNat 691339075439, Int.ofNat 1436782165906, Int.negSucc 2524687939382,
    Int.ofNat 1605768128590, Int.ofNat 215256868282, Int.negSucc 1617895985524, Int.ofNat 1732717579995, Int.negSucc 571205509162, Int.negSucc 724514315579, Int.ofNat 1048823353616, Int.negSucc 546752181482,
    Int.ofNat 138425579260, Int.ofNat 106924202559, Int.negSucc 484120313782, Int.ofNat 641056755435, Int.negSucc 243508002859, Int.negSucc 350841703863, Int.ofNat 580815292203, Int.negSucc 345138980359,
    Int.ofNat 78229672355, Int.ofNat 186721453612, Int.negSucc 254681406277, Int.ofNat 135769760279, Int.negSucc 110659648599, Int.ofNat 25662779566, Int.negSucc 17160003435, Int.ofNat 1881473694,
    Int.negSucc 1111840126, Int.ofNat 46442375, Int.negSucc 25093198, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 50537318916024, Int.ofNat 101139581569936, Int.negSucc 100927499652341, Int.ofNat 100147430405367, Int.negSucc 97741243369593, Int.ofNat 92816131448240, Int.negSucc 83965271967731, Int.ofNat 70235070624517,
    Int.negSucc 50850989778857, Int.ofNat 26151147905809, Int.ofNat 2305855809913, Int.negSucc 31360773848702, Int.ofNat 56335906323154, Int.negSucc 72180959460629, Int.ofNat 74333129355025, Int.negSucc 61393839787824,
    Int.ofNat 35502800608272, Int.negSucc 3876538086921, Int.negSucc 24236273729272, Int.ofNat 39511355944439, Int.negSucc 37769094149766, Int.ofNat 21367821842499, Int.ofNat 779856542588, Int.negSucc 17540920022988,
    Int.ofNat 21425786569001, Int.negSucc 11979216312239, Int.negSucc 3422253369435, Int.ofNat 15096161216199, Int.negSucc 16300950957929, Int.ofNat 7542944641346, Int.ofNat 4466322389667, Int.negSucc 12109539914334,
    Int.ofNat 11464753699548, Int.negSucc 4685260424149, Int.negSucc 2590189026709, Int.ofNat 6058116283815, Int.negSucc 4817394580135, Int.ofNat 1623254535563, Int.ofNat 417785592153, Int.negSucc 691255975966,
    Int.ofNat 57978281099, Int.negSucc 249701522972, Int.ofNat 1444672016157, Int.negSucc 2037870771813, Int.ofNat 1286767925783, Int.ofNat 622922749212, Int.negSucc 2323879264855, Int.ofNat 2230653100472,
    Int.negSucc 550376375076, Int.negSucc 1170338154186, Int.ofNat 1804275540297, Int.negSucc 1203782091498, Int.negSucc 119724683595, Int.ofNat 1022921876248, Int.negSucc 863091541398, Int.ofNat 363950476619,
    Int.negSucc 16875358492, Int.negSucc 340212653993, Int.ofNat 612973351638, Int.negSucc 476898753540, Int.negSucc 31969408002, Int.ofNat 475757377744, Int.negSucc 523403217352, Int.ofNat 293637917055,
    Int.ofNat 105497735112, Int.negSucc 244850087573, Int.ofNat 183378389603, Int.negSucc 161349385924, Int.ofNat 44903196936, Int.negSucc 31111427171, Int.ofNat 3944641613, Int.negSucc 2380497480,
    Int.ofNat 113009780, Int.negSucc 61896557, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14154622673969, Int.negSucc 27225568327700, Int.ofNat 23681211250611, Int.negSucc 17886652462657, Int.ofNat 9541255597651, Int.ofNat 990747401282, Int.negSucc 13636160622438, Int.ofNat 27388916664738,
    Int.negSucc 41274371647624, Int.ofNat 53267364910378, Int.negSucc 61440245187453, Int.ofNat 63374992059897, Int.negSucc 57604638912495, Int.ofNat 43638797304548, Int.negSucc 23150072463009, Int.negSucc 148824634725,
    Int.ofNat 20959608634609, Int.negSucc 33713327353072, Int.ofNat 34949834507911, Int.negSucc 24601336091496, Int.ofNat 7227704577071, Int.ofNat 9949905111497, Int.negSucc 19566922641943, Int.ofNat 17898441100924,
    Int.negSucc 6890217082949, Int.negSucc 7039819987474, Int.ofNat 15918376246244, Int.negSucc 15378655538232, Int.ofNat 6449979238406, Int.ofNat 5009674411510, Int.negSucc 12109539914334, Int.ofNat 11782349872686,
    Int.negSucc 5336279327466, Int.negSucc 2037437796808, Int.ofNat 5997966705699, Int.negSucc 5491035047774, Int.ofNat 2279054506677, Int.ofNat 241063675491, Int.negSucc 883022202183, Int.ofNat 372135572529,
    Int.negSucc 85260632509, Int.ofNat 945522201676, Int.negSucc 1911993380261, Int.ofNat 1654142530393, Int.negSucc 118008655674, Int.negSucc 1715759051652, Int.ofNat 2485301960206, Int.negSucc 1392664818246,
    Int.negSucc 519851405571, Int.ofNat 1656880489939, Int.negSucc 1637962347911, Int.ofNat 600952742410, Int.ofNat 713431395307, Int.negSucc 1145288008675, Int.ofNat 682728131600, Int.negSucc 85179718079,
    Int.negSucc 238804669281, Int.ofNat 438423523681, Int.negSucc 554820020444, Int.ofNat 313119759007, Int.ofNat 232820062782, Int.negSucc 592530462560, Int.ofNat 492692972515, Int.negSucc 45662336328,
    Int.negSucc 174186579814, Int.ofNat 222666371070, Int.negSucc 216726541891, Int.ofNat 73765942667, Int.negSucc 53201725619, Int.ofNat 7854712034, Int.negSucc 4846747854, Int.ofNat 262474327,
    Int.negSucc 145756408, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 20932958947310, Int.negSucc 42329475447204, Int.ofNat 43825696255821, Int.negSucc 45965444675219, Int.ofNat 48558605575939, Int.negSucc 50883849116321, Int.ofNat 52425269226794, Int.negSucc 52162721058449,
    Int.ofNat 49427997172996, Int.negSucc 43309083175821, Int.ofNat 33639499973422, Int.negSucc 20551337982912, Int.ofNat 5350736538503, Int.ofNat 9979929765070, Int.negSucc 22625176367653, Int.ofNat 29766167813920,
    Int.negSucc 29528423408525, Int.ofNat 21635050270277, Int.negSucc 8543399889891, Int.negSucc 5719487626931, Int.ofNat 15785329714873, Int.negSucc 18186151671283, Int.ofNat 11980066345872, Int.negSucc 454925573910,
    Int.negSucc 10786134003514, Int.ofNat 16303439415960, Int.negSucc 13364711141493, Int.ofNat 4225038725718, Int.ofNat 6271842915000, Int.negSucc 12296541349514, Int.ofNat 11464753699548, Int.negSucc 5336279327466,
    Int.negSucc 1923165605274, Int.ofNat 5962061607006, Int.negSucc 5739057108472, Int.ofNat 2764222621824, Int.ofNat 118579320454, Int.negSucc 1026052977266, Int.ofNat 524712666053, Int.negSucc 57137805200,
    Int.ofNat 502352918689, Int.negSucc 1630889698101, Int.ofNat 1967701306400, Int.negSucc 744532947111, Int.negSucc 1087480916112, Int.ofNat 2416314506820, Int.negSucc 2106141846690, Int.ofNat 248530667725,
    Int.ofNat 1419121636460, Int.negSucc 1877714464646, Int.ofNat 1149600336829, Int.ofNat 225496458301, Int.negSucc 1160752823666, Int.ofNat 1004963363514, Int.negSucc 254510856055, Int.negSucc 155458920241,
    Int.ofNat 272976436053, Int.negSucc 512080651994, Int.ofNat 546000649830, Int.negSucc 63053964047, Int.negSucc 499888689145, Int.ofNat 607823938428, Int.negSucc 249969154236, Int.negSucc 34509164249,
    Int.ofNat 235469452759, Int.negSucc 265138377179, Int.ofNat 113440309596, Int.negSucc 85688650037, Int.ofNat 14855430030, Int.negSucc 9386727015, Int.ofNat 582364915, Int.negSucc 327951919,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17929320206866, Int.ofNat 35487339230731, Int.negSucc 34494296397622, Int.ofNat 32597713618599, Int.negSucc 29805979931162, Int.ofNat 25737394766755, Int.negSucc 20456810980458, Int.ofNat 13687101561660,
    Int.negSucc 5859820117111, Int.negSucc 2869514021437, Int.ofNat 11384539429854, Int.negSucc 18919592478048, Int.ofNat 23812075082125, Int.negSucc 25224988310606, Int.ofNat 22075614505792, Int.negSucc 14875751655252,
    Int.ofNat 4697373547322, Int.ofNat 5787893387885, Int.negSucc 13680455087126, Int.ofNat 16373366400739, Int.negSucc 12718957893891, Int.ofNat 4151408549209, Int.ofNat 6223951681508, Int.negSucc 13776272428656,
    Int.ofNat 15454269570212, Int.negSucc 10340398724087, Int.ofNat 1052652319792, Int.ofNat 7894297417612, Int.negSucc 12431826561860, Int.ofNat 10739782863426, Int.negSucc 4685260424149, Int.negSucc 2037437796808,
    Int.ofNat 5962061607006, Int.negSucc 5737696224152, Int.ofNat 2988235896117, Int.negSucc 135481741326, Int.negSucc 1090079359181, Int.ofNat 592314136549, Int.negSucc 67093636233, Int.ofNat 353789113153,
    Int.negSucc 1344262146830, Int.ofNat 2089208748183, Int.negSucc 1236673950935, Int.negSucc 619481449151, Int.ofNat 2180789492639, Int.negSucc 2440140157841, Int.ofNat 977278419966, Int.ofNat 1007514574537,
    Int.negSucc 1937348160486, Int.ofNat 1480866579976, Int.negSucc 291907357224, Int.negSucc 848680613194, Int.ofNat 1193103336976, Int.negSucc 598123047099, Int.negSucc 4929518032, Int.ofNat 221721979148,
    Int.negSucc 442588515997, Int.ofNat 591700275275, Int.negSucc 307081158129, Int.negSucc 254142255352, Int.ofNat 590621610769, Int.negSucc 461425132771, Int.ofNat 161166209843, Int.ofNat 200909654526,
    Int.negSucc 289501186279, Int.ofNat 162590485205, Int.negSucc 129720613580, Int.ofNat 26680627053, Int.negSucc 17294938315, Int.ofNat 1235319517, Int.negSucc 705593524, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1183805165610, Int.ofNat 2693877084418, Int.negSucc 3853126344369, Int.ofNat 5606036455835, Int.negSucc 8039024951769, Int.ofNat 10820665958326, Int.negSucc 13851343401229, Int.ofNat 16651664440184,
    Int.negSucc 18868042107283, Int.ofNat 19920235163057, Int.negSucc 19325758933391, Int.ofNat 16731268973897, Int.negSucc 11989102001031, Int.ofNat 5571991378994, Int.ofNat 1769452891397, Int.negSucc 8465962294713,
    Int.ofNat 13090344492946, Int.negSucc 14039558255416, Int.ofNat 10863300633674, Int.negSucc 4049518817629, Int.negSucc 4380900740150, Int.ofNat 11581277661487, Int.negSucc 14911455120926, Int.ofNat 12788574005534,
    Int.negSucc 6061807659732, Int.negSucc 2706695354593, Int.ofNat 9779326269126, Int.negSucc 12255991018523, Int.ofNat 9625450761852, Int.negSucc 3481483330740, Int.negSucc 2590189026709, Int.ofNat 5997966705699,
    Int.negSucc 5739057108472, Int.ofNat 2988235896117, Int.negSucc 301613639847, Int.negSucc 1081046047456, Int.ofNat 785725541840, Int.negSucc 113660305447, Int.ofNat 317572514157, Int.negSucc 1137818852629,
    Int.ofNat 1934074117588, Int.negSucc 1544294320917, Int.negSucc 160555277219, Int.ofNat 1878171556096, Int.negSucc 2452974947630, Int.ofNat 1533739720193, Int.ofNat 367175678711, Int.negSucc 1797909271741,
    Int.ofNat 1744551140200, Int.negSucc 769560454287, Int.negSucc 387900810663, Int.ofNat 1186385731020, Int.negSucc 1001745137490, Int.ofNat 259018378320, Int.ofNat 246505548872, Int.negSucc 418054319020,
    Int.ofNat 490999360557, Int.negSucc 433629023755, Int.ofNat 64745416887, Int.ofNat 439050974489, Int.negSucc 613894271726, Int.ofNat 375495606779, Int.ofNat 102563877712, Int.negSucc 270573038408,
    Int.ofNat 215711131077, Int.negSucc 184019009501, Int.ofNat 45485380520, Int.negSucc 30314809981, Int.ofNat 2506971961, Int.negSucc 1452692550, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7528338355373, Int.negSucc 15020205216278, Int.ofNat 15012412916456, Int.negSucc 14842470598604, Int.ofNat 14518370840017, Int.negSucc 13786370689575, Int.ofNat 12585513750067, Int.negSucc 10679720724887,
    Int.ofNat 8031605455097, Int.negSucc 4598666475623, Int.ofNat 542054386711, Int.ofNat 3757347131064, Int.negSucc 7805878103431, Int.ofNat 10758924484976, Int.negSucc 12016558701785, Int.ofNat 10784935974926,
    Int.negSucc 7146517869172, Int.ofNat 1333805669341, Int.ofNat 5189619406472, Int.negSucc 10905730794526, Int.ofNat 13853396120608, Int.negSucc 12898060448237, Int.ofNat 8089773304125, Int.negSucc 694184877325,
    Int.negSucc 6497362023301, Int.ofNat 11203543419159, Int.negSucc 11434888163808, Int.ofNat 7700528260305, Int.negSucc 1777067226695, Int.negSucc 3582001716267, Int.ofNat 6058116283815, Int.negSucc 5491035047774,
    Int.ofNat 2764222621824, Int.negSucc 135481741326, Int.negSucc 1081046047456, Int.ofNat 920790606599, Int.negSucc 176437269506, Int.ofNat 162119462461, Int.negSucc 983446020553, Int.ofNat 1763046921273,
    Int.negSucc 1689766294876, Int.ofNat 352199006147, Int.ofNat 1533893663790, Int.negSucc 2432092351336, Int.ofNat 1914637619441, Int.negSucc 309359684604, Int.negSucc 1485244747985, Int.ofNat 2003913844550,
    Int.negSucc 1208934414789, Int.ofNat 1206042642, Int.ofNat 1038136048784, Int.negSucc 1257910164412, Int.ofNat 586747760211, Int.ofNat 202641544152, Int.negSucc 431234549691, Int.ofNat 372863608189,
    Int.negSucc 452044586729, Int.ofNat 337443536945, Int.ofNat 204489875324, Int.negSucc 645222753875, Int.ofNat 554606902401, Int.negSucc 62087803576, Int.negSucc 193129498808, Int.ofNat 261973251581,
    Int.negSucc 243519358422, Int.ofNat 73549323375, Int.negSucc 50539662312, Int.ofNat 4870688382, Int.negSucc 2863879599, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 696705472939, Int.ofNat 1144644284219, Int.negSucc 742770535082, Int.negSucc 157787769285, Int.ofNat 1201849252235, Int.negSucc 2709333671327, Int.ofNat 4270781392783, Int.negSucc 6117877034662,
    Int.ofNat 7736570233243, Int.negSucc 9205796769556, Int.ofNat 9920288690019, Int.negSucc 9830334403830, Int.ofNat 8432165281209, Int.negSucc 5764456385802, Int.ofNat 1834481616272, Int.ofNat 2897466314716,
    Int.negSucc 7584003050520, Int.ofNat 11358371429733, Int.negSucc 12935798046068, Int.ofNat 11910069866304, Int.negSucc 7867477634145, Int.ofNat 1975239634016, Int.ofNat 4503801469161, Int.negSucc 9409240623159,
    Int.ofNat 11289046105974, Int.negSucc 9619231951303, Int.ofNat 5063728939899, Int.ofNat 263406492549, Int.negSucc 4477711708862, Int.ofNat 5974772630221, Int.negSucc 4817394580135, Int.ofNat 2279054506677,
    Int.ofNat 118579320454, Int.negSucc 1090079359181, Int.ofNat 785725541840, Int.negSucc 176437269506, Int.ofNat 48128596150, Int.negSucc 877046961843, Int.ofNat 1792110963062, Int.negSucc 1771696021893,
    Int.ofNat 699582191853, Int.ofNat 1207610521846, Int.negSucc 2480798075122, Int.ofNat 2188079426975, Int.negSucc 764437599093, Int.negSucc 1110613232249, Int.ofNat 2127275103069, Int.negSucc 1592146257659,
    Int.ofNat 284243367976, Int.ofNat 835489876836, Int.negSucc 1269282155602, Int.ofNat 876609454548, Int.negSucc 18681487494, Int.negSucc 413234090483, Int.ofNat 356834664452, Int.negSucc 431297069862,
    Int.ofNat 468861816030, Int.negSucc 30493827757, Int.negSucc 528242862056, Int.ofNat 646747515975, Int.negSucc 273732217385, Int.negSucc 53533475881, Int.ofNat 285501570139, Int.negSucc 298567404860,
    Int.ofNat 112666795340, Int.negSucc 80106865442, Int.ofNat 9064892266, Int.negSucc 5409550355, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4183241432379, Int.ofNat 8402849572378, Int.negSucc 8431364046630, Int.ofNat 8492966849211, Int.negSucc 8445542278358, Int.ofNat 8309940722371, Int.negSucc 7865746429943, Int.ofNat 7144336168906,
    Int.negSucc 5864033351926, Int.ofNat 4136207351478, Int.negSucc 1706281096674, Int.negSucc 1112874934131, Int.ofNat 4391755950650, Int.negSucc 7511584125616, Int.ofNat 10256956813836, Int.negSucc 11819427225377,
    Int.ofNat 11890518639616, Int.negSucc 9999407262407, Int.ofNat 6293016279614, Int.negSucc 1302597382461, Int.negSucc 4029298297511, Int.ofNat 8309846586002, Int.negSucc 10539376207616, Int.ofNat 9926198032469,
    Int.negSucc 6812349015517, Int.ofNat 2239086700010, Int.ofNat 2248765066140, Int.negSucc 5021392604710, Int.ofNat 5566117807454, Int.negSucc 4003677004743, Int.ofNat 1623254535563, Int.ofNat 241063675491,
    Int.negSucc 1026052977266, Int.ofNat 592314136549, Int.negSucc 113660305447, Int.ofNat 162119462461, Int.negSucc 877046961843, Int.ofNat 1858967170808, Int.negSucc 1831008287968, Int.ofNat 754558824772,
    Int.ofNat 991609594489, Int.negSucc 2440330008758, Int.ofNat 2374295582472, Int.negSucc 995139394661, Int.negSucc 784292738106, Int.ofNat 2004010477125, Int.negSucc 1862096680914, Int.ofNat 592229962351,
    Int.ofNat 611792686082, Int.negSucc 1140159648149, Int.ofNat 1067742144736, Int.negSucc 375133222219, Int.negSucc 306220847888, Int.ofNat 457709119059, Int.negSucc 443276535944, Int.ofNat 446190471040,
    Int.negSucc 194385359661, Int.negSucc 292306786056, Int.ofNat 624846571434, Int.negSucc 489928123228, Int.ofNat 134438307286, Int.ofNat 267951808733, Int.negSucc 335407264022, Int.ofNat 163210523124,
    Int.negSucc 120635304999, Int.ofNat 16169807826, Int.negSucc 9795672265, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 690906310930, Int.negSucc 1255959445046, Int.ofNat 924399086330, Int.negSucc 332652627271, Int.negSucc 491142421039, Int.ofNat 1581155606947, Int.negSucc 2917113353583, Int.ofNat 4462606377713,
    Int.negSucc 6176025547358, Int.ofNat 7887184724257, Int.negSucc 9501315766738, Int.ofNat 10681244755351, Int.negSucc 11297188059203, Int.ofNat 10928807609420, Int.negSucc 9550532290237, Int.ofNat 6926918818305,
    Int.negSucc 3375206886152, Int.negSucc 824427824387, Int.ofNat 4940977818264, Int.negSucc 8191279573360, Int.ofNat 9915543707512, Int.negSucc 9494897636170, Int.ofNat 7222210720038, Int.negSucc 3413588183695,
    Int.negSucc 561917198232, Int.ofNat 3791216889550, Int.negSucc 5268491609128, Int.ofNat 4809408397313, Int.negSucc 3132873237476, Int.ofNat 944222938497, Int.ofNat 417785592153, Int.negSucc 883022202183,
    Int.ofNat 524712666053, Int.negSucc 67093636233, Int.ofNat 317572514157, Int.negSucc 983446020553, Int.ofNat 1792110963062, Int.negSucc 1831008287968, Int.ofNat 716765994554, Int.ofNat 906172225566,
    Int.negSucc 2255689979162, Int.ofNat 2455400315879, Int.negSucc 1207653962703, Int.negSucc 529775639568, Int.ofNat 1757574793090, Int.negSucc 1996807585225, Int.ofNat 991712515098, Int.ofNat 355383669551,
    Int.negSucc 1051140290118, Int.ofNat 1179778243575, Int.negSucc 703162600413, Int.negSucc 120187226375, Int.ofNat 573917870723, Int.negSucc 508914476485, Int.ofNat 348942257475, Int.negSucc 263861187636,
    Int.negSucc 19073871694, Int.ofNat 501288302953, Int.negSucc 654311646114, Int.ofNat 339203350323, Int.ofNat 193627073991, Int.negSucc 338521773232, Int.ofNat 222994673888, Int.negSucc 172431492418,
    Int.ofNat 27658881809, Int.negSucc 17013536039, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4433581934353, Int.negSucc 8978864777789, Int.ofNat 9111465491087, Int.negSucc 9437225577475, Int.ofNat 9735635946722, Int.negSucc 10127438364966, Int.ofNat 10383441784910, Int.negSucc 10546901454442,
    Int.ofNat 10402713794159, Int.negSucc 9903906908124, Int.ofNat 8911147021479, Int.negSucc 7316797399012, Int.ofNat 5175704988537, Int.negSucc 2405974954791, Int.negSucc 605312762047, Int.ofNat 3824730464971,
    Int.negSucc 6518929636779, Int.ofNat 8589711488641, Int.negSucc 9259226301550, Int.ofNat 8646534396034, Int.negSucc 6506172616849, Int.ofNat 3436196418191, Int.negSucc 35296244250, Int.negSucc 2934535049890,
    Int.ofNat 4595259017121, Int.negSucc 4914906404550, Int.ofNat 3736891115947, Int.negSucc 2015707489053, Int.ofNat 320508970491, Int.ofNat 648910427186, Int.negSucc 691255975966, Int.ofNat 372135572529,
    Int.negSucc 57137805200, Int.ofNat 353789113153, Int.negSucc 1137818852629, Int.ofNat 1763046921273, Int.negSucc 1771696021893, Int.ofNat 754558824772, Int.ofNat 906172225566, Int.negSucc 2141680329105,
    Int.ofNat 2463376280286, Int.negSucc 1468979554479, Int.negSucc 326577901028, Int.ofNat 1625295319761, Int.negSucc 2051274872991, Int.ofNat 1357282331265, Int.ofNat 81017833900, Int.negSucc 1059438263143,
    Int.ofNat 1264438390518, Int.negSucc 870299398990, Int.ofNat 79768387574, Int.ofNat 576416932745, Int.negSucc 590290761429, Int.ofNat 296405849184, Int.negSucc 270831628976, Int.ofNat 191924781795,
    Int.ofNat 324823223238, Int.negSucc 715798635669, Int.ofNat 518652981779, Int.ofNat 56201899890, Int.negSucc 294787604299, Int.ofNat 286246379161, Int.negSucc 233609995136, Int.ofNat 45388934250,
    Int.negSucc 28355893399, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 4124460877288, Int.ofNat 8271803827743, Int.negSucc 8013636507542, Int.ofNat 7781563295991, Int.negSucc 7220717099076, Int.ofNat 6634041144810, Int.negSucc 5643623435175, Int.ofNat 4569979000674,
    Int.negSucc 3041427134060, Int.ofNat 1423728709311, Int.ofNat 588411318800, Int.negSucc 2562595179627, Int.ofNat 4662984884514, Int.negSucc 6414245642333, Int.ofNat 7806432807675, Int.negSucc 8448485055998,
    Int.ofNat 8239434359042, Int.negSucc 7110990761214, Int.ofNat 5064094117616, Int.negSucc 2540274641605, Int.negSucc 244615349281, Int.ofNat 2522444198655, Int.negSucc 4071358700653, Int.ofNat 4438222911675,
    Int.negSucc 3780020649554, Int.ofNat 2452162963718, Int.negSucc 919693235882, Int.negSucc 125365812789, Int.ofNat 578558860142, Int.negSucc 416426472255, Int.ofNat 57978281099, Int.negSucc 85260632509,
    Int.ofNat 502352918689, Int.negSucc 1344262146830, Int.ofNat 1934074117588, Int.negSucc 1689766294876, Int.ofNat 699582191853, Int.ofNat 991609594489, Int.negSucc 2255689979162, Int.ofNat 2463376280286,
    Int.negSucc 1599806723902, Int.negSucc 198458539517, Int.ofNat 1665601277662, Int.negSucc 2094035683907, Int.ofNat 1520017826014, Int.negSucc 148820572585, Int.negSucc 1057246249726, Int.ofNat 1337370939936,
    Int.negSucc 897464962994, Int.ofNat 236877628987, Int.ofNat 425276138340, Int.negSucc 632585399143, Int.ofNat 363909558052, Int.negSucc 273840775245, Int.ofNat 273483708806, Int.ofNat 158512253025,
    Int.negSucc 651238394572, Int.ofNat 633908664060, Int.negSucc 135207837720, Int.negSucc 198494664203, Int.ofNat 343155985517, Int.negSucc 299408219833, Int.ofNat 71487571444, Int.negSucc 45369429439,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 168845196915, Int.ofNat 432545103578, Int.negSucc 693345143966, Int.ofNat 1135033202072, Int.negSucc 1739585565079, Int.ofNat 2489310946234, Int.negSucc 3376972509330, Int.ofNat 4322791694787,
    Int.negSucc 5328537662653, Int.ofNat 6228708437925, Int.negSucc 7034148534276, Int.ofNat 7499833749037, Int.negSucc 7663129887152, Int.ofNat 7266172501088, Int.negSucc 6417425372517, Int.ofNat 4979401268616,
    Int.negSucc 3175193899820, Int.ofNat 1118322685286, Int.ofNat 897920630914, Int.negSucc 2529696060591, Int.ofNat 3619265063672, Int.negSucc 3852838536802, Int.ofNat 3447937779421, Int.negSucc 2427860178415,
    Int.ofNat 1285159103860, Int.negSucc 338382542674, Int.negSucc 228537770989, Int.ofNat 203925245798, Int.negSucc 95291971602, Int.negSucc 69131750804, Int.negSucc 249701522972, Int.ofNat 945522201676,
    Int.negSucc 1630889698101, Int.ofNat 2089208748183, Int.negSucc 1544294320917, Int.ofNat 352199006147, Int.ofNat 1207610521846, Int.negSucc 2440330008758, Int.ofNat 2455400315879, Int.negSucc 1468979554479,
    Int.negSucc 198458539517, Int.ofNat 1716784349486, Int.negSucc 2131889467113, Int.ofNat 1489868853112, Int.negSucc 282897499062, Int.negSucc 933619069392, Int.ofNat 1373358279571, Int.negSucc 923454189329,
    Int.ofNat 347360631394, Int.ofNat 209489255160, Int.negSucc 615802034930, Int.ofNat 528286281538, Int.negSucc 314333358431, Int.ofNat 228159925224, Int.ofNat 49429873446, Int.negSucc 480600384297,
    Int.ofNat 664392088264, Int.negSucc 353671929107, Int.negSucc 55418279091, Int.ofNat 380516356323, Int.negSucc 362063308052, Int.ofNat 108103156819, Int.negSucc 69714001333, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3136690036430, Int.negSucc 6310040927782, Int.ofNat 6387369511582, Int.negSucc 6517055792552, Int.ofNat 6660629778578, Int.negSucc 6792531798048, Int.ofNat 6885161679937, Int.negSucc 6860616897360,
    Int.ofNat 6726396174521, Int.negSucc 6346276372524, Int.ofNat 5800025094358, Int.negSucc 4906980222163, Int.ofNat 3864642287355, Int.negSucc 2485485250025, Int.ofNat 1109459912580, Int.ofNat 413614302708,
    Int.negSucc 1654579510742, Int.ofNat 2712403107027, Int.negSucc 3245281914661, Int.ofNat 3332100186978, Int.negSucc 2957057425512, Int.ofNat 2187948072259, Int.negSucc 1415717214567, Int.ofNat 582834837849,
    Int.negSucc 210496355164, Int.negSucc 30299911034, Int.negSucc 64515569443, Int.ofNat 76970401093, Int.ofNat 178725400831, Int.negSucc 634729631088, Int.ofNat 1444672016157, Int.negSucc 1911993380261,
    Int.ofNat 1967701306400, Int.negSucc 1236673950935, Int.negSucc 160555277219, Int.ofNat 1533893663790, Int.negSucc 2480798075122, Int.ofNat 2374295582472, Int.negSucc 1207653962703, Int.negSucc 326577901028,
    Int.ofNat 1665601277662, Int.negSucc 2131889467113, Int.ofNat 1444088531202, Int.negSucc 331043342276, Int.negSucc 738232283592, Int.ofNat 1360212470170, Int.negSucc 1048186247930, Int.ofNat 442351714930,
    Int.ofNat 70257562506, Int.negSucc 569033989773, Int.ofNat 686689699970, Int.negSucc 390228227840, Int.ofNat 127271469419, Int.ofNat 7560970169, Int.negSucc 264649118794, Int.ofNat 616938631344,
    Int.negSucc 558308632736, Int.ofNat 116150329647, Int.ofNat 383787329566, Int.negSucc 411586972464, Int.ofNat 157006965856, Int.negSucc 102911144825, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2582601656250, Int.ofNat 5220101529860, Int.negSucc 5040657304126, Int.ofNat 4960676940028, Int.negSucc 4632083622793, Int.ofNat 4375378917647, Int.negSucc 3853568204510, Int.ofNat 3370198662293,
    Int.negSucc 2628249907263, Int.ofNat 1905643397164, Int.negSucc 989104702762, Int.ofNat 110190304113, Int.ofNat 812102515330, Int.negSucc 1635185940491, Int.ofNat 2279873285684, Int.negSucc 2759909116686,
    Int.ofNat 2859126711517, Int.negSucc 2811647959692, Int.ofNat 2343880484133, Int.negSucc 1892568242473, Int.ofNat 1216545622762, Int.negSucc 770158114912, Int.ofNat 383630695546, Int.negSucc 227022087331,
    Int.ofNat 212173293313, Int.negSucc 93134822662, Int.negSucc 55254959089, Int.ofNat 582300088447, Int.negSucc 1162842019876, Int.ofNat 1764308174840, Int.negSucc 2037870771813, Int.ofNat 1654142530393,
    Int.negSucc 744532947111, Int.negSucc 619481449151, Int.ofNat 1878171556096, Int.negSucc 2432092351336, Int.ofNat 2188079426975, Int.negSucc 995139394661, Int.negSucc 529775639568, Int.ofNat 1625295319761,
    Int.negSucc 2094035683907, Int.ofNat 1489868853112, Int.negSucc 331043342276, Int.negSucc 641700314826, Int.ofNat 1331483049182, Int.negSucc 1222909436108, Int.ofNat 535311503048, Int.ofNat 76006237019,
    Int.negSucc 537601860221, Int.ofNat 737859658701, Int.negSucc 465605194906, Int.ofNat 67588915202, Int.ofNat 6957916884, Int.negSucc 82418654114, Int.ofNat 523390276582, Int.negSucc 704849467671,
    Int.ofNat 288800861991, Int.ofNat 340504043115, Int.negSucc 437572877172, Int.ofNat 219079487241, Int.negSucc 145990228705, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 480175038848, Int.negSucc 954562567684, Int.ofNat 809740830174, Int.negSucc 660833026783, Int.ofNat 368676037991, Int.negSucc 97299200811, Int.negSucc 318630150102, Int.ofNat 666338357153,
    Int.negSucc 1145588375544, Int.ofNat 1485195160091, Int.negSucc 1920423205761, Int.ofNat 2134102539474, Int.negSucc 2389622589145, Int.ofNat 2369448836529, Int.negSucc 2345046985732, Int.ofNat 2074140790096,
    Int.negSucc 1793627651320, Int.ofNat 1409133237762, Int.negSucc 1049702590193, Int.ofNat 780763395454, Int.negSucc 543875651257, Int.ofNat 482455602246, Int.negSucc 354133160659, Int.ofNat 262284042370,
    Int.ofNat 29384994034, Int.negSucc 490276505168, Int.ofNat 1052549860469, Int.negSucc 1686964547566, Int.ofNat 1993952104934, Int.negSucc 1932186056374, Int.ofNat 1286767925783, Int.negSucc 118008655674,
    Int.negSucc 1087480916112, Int.ofNat 2180789492639, Int.negSucc 2452974947630, Int.ofNat 1914637619441, Int.negSucc 764437599093, Int.negSucc 784292738106, Int.ofNat 1757574793090, Int.negSucc 2051274872991,
    Int.ofNat 1520017826014, Int.negSucc 282897499062, Int.negSucc 738232283592, Int.ofNat 1331483049182, Int.negSucc 1306232106663, Int.ofNat 599426326086, Int.ofNat 166017533471, Int.negSucc 539249872742,
    Int.ofNat 663167919430, Int.negSucc 505853242660, Int.ofNat 110256860562, Int.ofNat 8207337002, Int.ofNat 3226748638, Int.ofNat 426553262000, Int.negSucc 760288470330, Int.ofNat 433532361754,
    Int.ofNat 244373527332, Int.negSucc 431815824458, Int.ofNat 293765676073, Int.negSucc 199077584598, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 683263430449, Int.negSucc 1406705361064, Int.ofNat 1421392595691, Int.negSucc 1508273345334, Int.ofNat 1566788462893, Int.negSucc 1672915537580, Int.ofNat 1746440553903, Int.negSucc 1827824469052,
    Int.ofNat 1875462508895, Int.negSucc 1882437995006, Int.ofNat 1866087766521, Int.negSucc 1766607229425, Int.ofNat 1675038937865, Int.negSucc 1484314667400, Int.ofNat 1351762282609, Int.negSucc 1142412402411,
    Int.ofNat 1030355942598, Int.negSucc 886194860305, Int.ofNat 807865314048, Int.negSucc 721179541777, Int.ofNat 560268477703, Int.negSucc 372602420327, Int.negSucc 56712424204, Int.ofNat 506664817300,
    Int.negSucc 1167521043841, Int.ofNat 1707635342264, Int.negSucc 2080419338532, Int.ofNat 2116437079426, Int.negSucc 1548190105146, Int.ofNat 691339075439, Int.ofNat 622922749212, Int.negSucc 1715759051652,
    Int.ofNat 2416314506820, Int.negSucc 2440140157841, Int.ofNat 1533739720193, Int.negSucc 309359684604, Int.negSucc 1110613232249, Int.ofNat 2004010477125, Int.negSucc 1996807585225, Int.ofNat 1357282331265,
    Int.negSucc 148820572585, Int.negSucc 933619069392, Int.ofNat 1360212470170, Int.negSucc 1222909436108, Int.ofNat 599426326086, Int.ofNat 216623545356, Int.negSucc 553857034962, Int.ofNat 541423619618,
    Int.negSucc 506988282646, Int.ofNat 241368095635, Int.negSucc 13231884803, Int.negSucc 24750789202, Int.ofNat 360942930344, Int.negSucc 716280345333, Int.ofNat 529076950456, Int.ofNat 98880130458,
    Int.negSucc 391115570033, Int.ofNat 378631315828, Int.negSucc 261012833140, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 735439229809, Int.ofNat 1514395497969, Int.negSucc 1475538815896, Int.ofNat 1520104981254, Int.negSucc 1483548624775, Int.ofNat 1519569618274, Int.negSucc 1480447136140, Int.ofNat 1495765210673,
    Int.negSucc 1452789459037, Int.ofNat 1438321448223, Int.negSucc 1399184760645, Int.ofNat 1352539149516, Int.negSucc 1331025481552, Int.ofNat 1250414260644, Int.negSucc 1246075419697, Int.ofNat 1109921770063,
    Int.negSucc 1073015814148, Int.ofNat 820187456308, Int.negSucc 637164293872, Int.ofNat 194349835690, Int.ofNat 240422872004, Int.negSucc 839646330415, Int.ofNat 1444368007216, Int.negSucc 1911037169961,
    Int.ofNat 2281204728341, Int.negSucc 2133493435613, Int.ofNat 1760091328635, Int.negSucc 799915825256, Int.negSucc 296383972902, Int.ofNat 1436782165906, Int.negSucc 2323879264855, Int.ofNat 2485301960206,
    Int.negSucc 2106141846690, Int.ofNat 977278419966, Int.ofNat 367175678711, Int.negSucc 1485244747985, Int.ofNat 2127275103069, Int.negSucc 1862096680914, Int.ofNat 991712515098, Int.ofNat 81017833900,
    Int.negSucc 1057246249726, Int.ofNat 1373358279571, Int.negSucc 1048186247930, Int.ofNat 535311503048, Int.ofNat 166017533471, Int.negSucc 553857034962, Int.ofNat 483756736554, Int.negSucc 494375535419,
    Int.ofNat 381865865696, Int.negSucc 52403489538, Int.negSucc 129250135792, Int.ofNat 338361585661, Int.negSucc 595212290321, Int.ofNat 569308562095, Int.negSucc 80988073836, Int.negSucc 319352427737,
    Int.ofNat 469173587004, Int.negSucc 329103137437, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 774562523636, Int.negSucc 1621081749796, Int.ofNat 1552710711256, Int.negSucc 1631090414815, Int.ofNat 1560631788621, Int.negSucc 1644381842135, Int.ofNat 1563940095627, Int.negSucc 1646074019519,
    Int.ofNat 1545160874810, Int.negSucc 1608458425443, Int.ofNat 1471489192468, Int.negSucc 1481577516854, Int.ofNat 1283560197189, Int.negSucc 1183722140835, Int.ofNat 890144099271, Int.negSucc 611696278729,
    Int.ofNat 197369790552, Int.ofNat 293168076912, Int.negSucc 791497494197, Int.ofNat 1403505175608, Int.negSucc 1817922704338, Int.ofNat 2264610732994, Int.negSucc 2296893270527, Int.ofNat 2180338259551,
    Int.negSucc 1593895553007, Int.ofNat 748786686805, Int.ofNat 278987202867, Int.negSucc 1387187508378, Int.ofNat 2126385166050, Int.negSucc 2524687939382, Int.ofNat 2230653100472, Int.negSucc 1392664818246,
    Int.ofNat 248530667725, Int.ofNat 1007514574537, Int.negSucc 1797909271741, Int.ofNat 2003913844550, Int.negSucc 1592146257659, Int.ofNat 592229962351, Int.ofNat 355383669551, Int.negSucc 1059438263143,
    Int.ofNat 1337370939936, Int.negSucc 923454189329, Int.ofNat 442351714930, Int.ofNat 76006237019, Int.negSucc 539249872742, Int.ofNat 541423619618, Int.negSucc 494375535419, Int.ofNat 441700639630,
    Int.negSucc 83431738678, Int.negSucc 238455089435, Int.ofNat 346271984381, Int.negSucc 445030379562, Int.ofNat 565242178727, Int.negSucc 269972534799, Int.negSucc 227930559401, Int.ofNat 559015337707,
    Int.negSucc 399125081573, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 865833192283, Int.ofNat 1682921705230, Int.negSucc 1710742443860, Int.ofNat 1644201859966, Int.negSucc 1639722895774, Int.ofNat 1550667704131, Int.negSucc 1493702525652, Int.ofNat 1369676156613,
    Int.negSucc 1231797843839, Int.ofNat 1053591551548, Int.negSucc 802844490279, Int.ofNat 549569806051, Int.negSucc 164425258812, Int.negSucc 171936247212, Int.ofNat 674297117374, Int.negSucc 1060771063921,
    Int.ofNat 1585023230550, Int.negSucc 1913739742707, Int.ofNat 2262049241610, Int.negSucc 2344701999922, Int.ofNat 2264020931861, Int.negSucc 1911628073791, Int.ofNat 1264331359406, Int.negSucc 474476616766,
    Int.negSucc 522250434952, Int.ofNat 1387526145431, Int.negSucc 2101092793426, Int.ofNat 2415925073617, Int.negSucc 2205759696373, Int.ofNat 1605768128590, Int.negSucc 550376375076, Int.negSucc 519851405571,
    Int.ofNat 1419121636460, Int.negSucc 1937348160486, Int.ofNat 1744551140200, Int.negSucc 1208934414789, Int.ofNat 284243367976, Int.ofNat 611792686082, Int.negSucc 1051140290118, Int.ofNat 1264438390518,
    Int.negSucc 897464962994, Int.ofNat 347360631394, Int.ofNat 70257562506, Int.negSucc 537601860221, Int.ofNat 663167919430, Int.negSucc 506988282646, Int.ofNat 381865865696, Int.negSucc 83431738678,
    Int.negSucc 284119952346, Int.ofNat 359761306048, Int.negSucc 323430908511, Int.ofNat 540157647118, Int.negSucc 436986930632, Int.negSucc 134071035867, Int.ofNat 640538407789, Int.negSucc 465645928502,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 341751857215, Int.negSucc 616732595904, Int.ofNat 623434424932, Int.negSucc 494777645445, Int.ofNat 438221918596, Int.negSucc 242586288959, Int.ofNat 116007715486, Int.ofNat 149843798628,
    Int.negSucc 351346755582, Int.ofNat 679292793542, Int.negSucc 947815185915, Int.ofNat 1304251856819, Int.negSucc 1602464015869, Int.ofNat 1913098940467, Int.negSucc 2157289558015, Int.ofNat 2302627283432,
    Int.negSucc 2361536245804, Int.ofNat 2204770931671, Int.negSucc 1940730180104, Int.ofNat 1408486287819, Int.negSucc 778545281623, Int.negSucc 20394004045, Int.ofNat 838709908434, Int.negSucc 1548180267806,
    Int.ofNat 2130109971389, Int.negSucc 2282590641466, Int.ofNat 2177569839518, Int.negSucc 1573262002505, Int.ofNat 737544688861, Int.ofNat 215256868282, Int.negSucc 1170338154186, Int.ofNat 1656880489939,
    Int.negSucc 1877714464646, Int.ofNat 1480866579976, Int.negSucc 769560454287, Int.ofNat 1206042642, Int.ofNat 835489876836, Int.negSucc 1140159648149, Int.ofNat 1179778243575, Int.negSucc 870299398990,
    Int.ofNat 236877628987, Int.ofNat 209489255160, Int.negSucc 569033989773, Int.ofNat 737859658701, Int.negSucc 505853242660, Int.ofNat 241368095635, Int.negSucc 52403489538, Int.negSucc 238455089435,
    Int.ofNat 359761306048, Int.negSucc 276963781188, Int.ofNat 519452471808, Int.negSucc 551906635675, Int.negSucc 57122759413, Int.ofNat 705899469809, Int.negSucc 522663797298, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 608717528404, Int.negSucc 1260473480174, Int.ofNat 1277153842394, Int.negSucc 1380935743518, Int.ofNat 1449621221182, Int.negSucc 1607031486351, Int.ofNat 1711143189650, Int.negSucc 1901805140865,
    Int.ofNat 2011077250009, Int.negSucc 2193847680267, Int.ofNat 2259454919775, Int.negSucc 2366593163742, Int.ofNat 2321700332752, Int.negSucc 2263201752225, Int.ofNat 2037646317752, Int.negSucc 1727976910698,
    Int.ofNat 1285338153281, Int.negSucc 700828141572, Int.ofNat 94385488901, Int.ofNat 652511685634, Int.negSucc 1236735783208, Int.ofNat 1861967369676, Int.negSucc 2138465318969, Int.ofNat 2276766995616,
    Int.negSucc 2021671614508, Int.ofNat 1480547486964, Int.negSucc 764281127692, Int.negSucc 197453903501, Int.ofNat 924148327504, Int.negSucc 1617895985524, Int.ofNat 1804275540297, Int.negSucc 1637962347911,
    Int.ofNat 1149600336829, Int.negSucc 291907357224, Int.negSucc 387900810663, Int.ofNat 1038136048784, Int.negSucc 1269282155602, Int.ofNat 1067742144736, Int.negSucc 703162600413, Int.ofNat 79768387574,
    Int.ofNat 425276138340, Int.negSucc 615802034930, Int.ofNat 686689699970, Int.negSucc 465605194906, Int.ofNat 110256860562, Int.negSucc 13231884803, Int.negSucc 129250135792, Int.ofNat 346271984381,
    Int.negSucc 323430908511, Int.ofNat 519452471808, Int.negSucc 592874905909, Int.negSucc 13806790721, Int.ofNat 748253437997, Int.negSucc 564476901082, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1191722188217, Int.ofNat 2369206683356, Int.negSucc 2388122158673, Int.ofNat 2379678667688, Int.negSucc 2387974866811, Int.ofNat 2372633395715, Int.negSucc 2340439405471, Int.ofNat 2292229944054,
    Int.negSucc 2176612626843, Int.ofNat 2059168736685, Int.negSucc 1811542603289, Int.ofNat 1587185552168, Int.negSucc 1171666467881, Int.ofNat 820583498161, Int.negSucc 245772266847, Int.negSucc 205066598135,
    Int.ofNat 848303657714, Int.negSucc 1298031022387, Int.ofNat 1818547117691, Int.negSucc 2094464428259, Int.ofNat 2245093928482, Int.negSucc 2167369089192, Int.ofNat 1781436331024, Int.negSucc 1294280910280,
    Int.ofNat 471319328365, Int.ofNat 232190332164, Int.negSucc 1049355911377, Int.ofNat 1553459210822, Int.negSucc 1798959029037, Int.ofNat 1732717579995, Int.negSucc 1203782091498, Int.ofNat 600952742410,
    Int.ofNat 225496458301, Int.negSucc 848680613194, Int.ofNat 1186385731020, Int.negSucc 1257910164412, Int.ofNat 876609454548, Int.negSucc 375133222219, Int.negSucc 120187226375, Int.ofNat 576416932745,
    Int.negSucc 632585399143, Int.ofNat 528286281538, Int.negSucc 390228227840, Int.ofNat 67588915202, Int.ofNat 8207337002, Int.negSucc 24750789202, Int.ofNat 338361585661, Int.negSucc 445030379562,
    Int.ofNat 540157647118, Int.negSucc 551906635675, Int.negSucc 13806790721, Int.ofNat 762925074036, Int.negSucc 586613250144, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 801396802482, Int.negSucc 1499040374366, Int.ofNat 1544189442871, Int.negSucc 1378431781865, Int.ofNat 1359794003518, Int.negSucc 1122169780679, Int.ofNat 1027713850530, Int.negSucc 708210039434,
    Int.ofNat 525312053034, Int.negSucc 125117546794, Int.negSucc 147659321263, Int.ofNat 600105282237, Int.negSucc 936358396776, Int.ofNat 1369152421064, Int.negSucc 1698650461614, Int.ofNat 1991881232810,
    Int.negSucc 2198485949021, Int.ofNat 2209902238359, Int.negSucc 2162175827734, Int.ofNat 1797453125125, Int.negSucc 1422642668588, Int.ofNat 735941775850, Int.negSucc 114488176946, Int.negSucc 628275053758,
    Int.ofNat 1222079775686, Int.negSucc 1621630002110, Int.ofNat 1827438595829, Int.negSucc 1613370903526, Int.ofNat 1250654642782, Int.negSucc 571205509162, Int.negSucc 119724683595, Int.ofNat 713431395307,
    Int.negSucc 1160752823666, Int.ofNat 1193103336976, Int.negSucc 1001745137490, Int.ofNat 586747760211, Int.negSucc 18681487494, Int.negSucc 306220847888, Int.ofNat 573917870723, Int.negSucc 590290761429,
    Int.ofNat 363909558052, Int.negSucc 314333358431, Int.ofNat 127271469419, Int.ofNat 6957916884, Int.ofNat 3226748638, Int.ofNat 360942930344, Int.negSucc 595212290321, Int.ofNat 565242178727,
    Int.negSucc 436986930632, Int.negSucc 57122759413, Int.ofNat 748253437997, Int.negSucc 586613250144, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 340293465910, Int.negSucc 678209745497, Int.ofNat 747701246348, Int.negSucc 816508947761, Int.ofNat 943431148605, Int.negSucc 1081000195359, Int.ofNat 1247211685316, Int.negSucc 1439897694486,
    Int.ofNat 1613488575321, Int.negSucc 1829110314816, Int.ofNat 1959616107676, Int.negSucc 2141210077528, Int.ofNat 2160871133699, Int.negSucc 2228584761190, Int.ofNat 2067220462495, Int.negSucc 1937829621147,
    Int.ofNat 1556871925747, Int.negSucc 1186964769039, Int.ofNat 627027457239, Int.negSucc 70478940068, Int.negSucc 514835579632, Int.ofNat 1071870604397, Int.negSucc 1443076175324, Int.ofNat 1727524895672,
    Int.negSucc 1680949726396, Int.ofNat 1491336678061, Int.negSucc 1032837714209, Int.ofNat 442616041991, Int.ofNat 136490989067, Int.negSucc 724514315579, Int.ofNat 1022921876248, Int.negSucc 1145288008675,
    Int.ofNat 1004963363514, Int.negSucc 598123047099, Int.ofNat 259018378320, Int.ofNat 202641544152, Int.negSucc 413234090483, Int.ofNat 457709119059, Int.negSucc 508914476485, Int.ofNat 296405849184,
    Int.negSucc 273840775245, Int.ofNat 228159925224, Int.ofNat 7560970169, Int.negSucc 82418654114, Int.ofNat 426553262000, Int.negSucc 716280345333, Int.ofNat 569308562095, Int.negSucc 269972534799,
    Int.negSucc 134071035867, Int.ofNat 705899469809, Int.negSucc 564476901082, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1054261898892, Int.ofNat 2058018295575, Int.negSucc 2120739417107, Int.ofNat 2079463157995, Int.negSucc 2144715027159, Int.ofNat 2097903908463, Int.negSucc 2142547391753, Int.ofNat 2065029270601,
    Int.negSucc 2053221556655, Int.ofNat 1913189032628, Int.negSucc 1801788063633, Int.ofNat 1569788589440, Int.negSucc 1322263249618, Int.ofNat 987345838463, Int.negSucc 597934574308, Int.ofNat 188649736299,
    Int.ofNat 288753873584, Int.negSucc 689024634048, Int.ofNat 1125254668682, Int.negSucc 1387743767200, Int.ofNat 1604583624244, Int.negSucc 1606760679944, Int.ofNat 1465042615672, Int.negSucc 1176418454054,
    Int.ofNat 700497461796, Int.negSucc 247632536274, Int.negSucc 310338085391, Int.ofNat 681978032537, Int.negSucc 958556391191, Int.ofNat 1048823353616, Int.negSucc 863091541398, Int.ofNat 682728131600,
    Int.negSucc 254510856055, Int.negSucc 4929518032, Int.ofNat 246505548872, Int.negSucc 431234549691, Int.ofNat 356834664452, Int.negSucc 443276535944, Int.ofNat 348942257475, Int.negSucc 270831628976,
    Int.ofNat 273483708806, Int.ofNat 49429873446, Int.negSucc 264649118794, Int.ofNat 523390276582, Int.negSucc 760288470330, Int.ofNat 529076950456, Int.negSucc 80988073836, Int.negSucc 227930559401,
    Int.ofNat 640538407789, Int.negSucc 522663797298, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 684740427884, Int.negSucc 1337853188941, Int.ofNat 1326712531689, Int.negSucc 1248069928691, Int.ofNat 1192381279930, Int.negSucc 1057589732976, Int.ofNat 951339944556, Int.negSucc 750812680874,
    Int.ofNat 588566969003, Int.negSucc 320509356687, Int.ofNat 105253714463, Int.ofNat 212820827640, Int.negSucc 460121245696, Int.ofNat 780165120864, Int.negSucc 1013464502994, Int.ofNat 1254248791268,
    Int.negSucc 1405279074178, Int.ofNat 1470155403623, Int.negSucc 1469129942215, Int.ofNat 1291824407318, Int.negSucc 1106181244041, Int.ofNat 713050868069, Int.negSucc 386781620867, Int.negSucc 67494161253,
    Int.ofNat 408818588608, Int.negSucc 692068103863, Int.ofNat 897891928706, Int.negSucc 853820569608, Int.ofNat 843978394007, Int.negSucc 546752181482, Int.ofNat 363950476619, Int.negSucc 85179718079,
    Int.negSucc 155458920241, Int.ofNat 221721979148, Int.negSucc 418054319020, Int.ofNat 372863608189, Int.negSucc 431297069862, Int.ofNat 446190471040, Int.negSucc 263861187636, Int.ofNat 191924781795,
    Int.ofNat 158512253025, Int.negSucc 480600384297, Int.ofNat 616938631344, Int.negSucc 704849467671, Int.ofNat 433532361754, Int.ofNat 98880130458, Int.negSucc 319352427737, Int.ofNat 559015337707,
    Int.negSucc 465645928502, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_4_r3_e0_M : List (List Int) := bx_HH_4_r3_e0_p0 ++ bx_HH_4_r3_e0_p1 ++ bx_HH_4_r3_e0_p2 ++ bx_HH_4_r3_e0_p3 ++ bx_HH_4_r3_e0_p4 ++ bx_HH_4_r3_e0_p5 ++ bx_HH_4_r3_e0_p6
private def bx_HH_4_r3_e0 : List (List Int) × Nat := (bx_HH_4_r3_e0_M, 9861115611749768)
private def bx_HH_4_r3 : List (List (List Int) × Nat) := [bx_HH_4_r3_e0]

private def bx_HH_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x44caad5e6f7a6b71da 0xd2ee99aa3f491d83262 true 0xce710f913bd3938aef1b26eb134aaa9f296082e87c9612877a29d3c24ea6bf3c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8a97c7bba5237b5e1ab39b5e51d155e76e2303bd992a7f9f7089920e3b332400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008699849e5ab63a08a740bef54967d1c231a0b2b0f58de88ff97e60ee7a238772f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec2754398a292e0b39c1c5ca2e554c3e20fb92397bf971baa33ccc551c202ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001950dca3d3ac8058fce9ed3d432d38f6ce2444bc9f6d5d9403379fc069604614d880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa4a065af1648e697d7d7381909b89b06300d345e1c49a064d10e7ca0fdc34c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022cd458133170cad656661082a2fa9eb285a7255340dfbef259d325a7730a9c642000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040f734b95ebe164abad9d043aa04c9a5c1b44c499500fb75e9dd3a36f26915d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab41a0892b0e7a8bec7dc7e14437a4cbf101548bd50d626f4f63aa395ba49ced000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004476fe562ca73d5a7bbd5a189bd75039f3c9d27568011018b251076705ca6d94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccbd5dc9807289e8edbd89ba5a4fe20736552014e35516b27913592c1e2da99c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4e6661d9348ed48d08742855fba18a968a9cccdba213c52adf2ed22cb24c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ccef96e3261abe8ef639fde8eb7dc9863aff586a3761c32a0daf46ea7e70c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011736b7f0dc34a5350a0b78ff7683f7d58654b8fe0831b176abed9eb94e534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee3dd5984bbe5108676eb1c5ba92300e1b24997771e5c69952caf60066921400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2fffbde64b39d733efcda502a8b0d0e6ccb2653f527191b8ae340ca421f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274cbd304398e49e37ded702b7873918d53f11e170f466ca757062d76f702000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb1d4020debb6e9bbf4efb81c639624405472ea6b4048f1917e5f50b7eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8d92df2801d68f41be3453c4e035ffffbbc5291cc62cc68e9c77c27e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000253425d448db23de6c0b526bbeb6c6ab584ec038de8f10e48864d3194c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074960356a21a0ecb9ec1cb9f9a70304c0ff1fffcf6428c4f4950ce88ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000427e04bbd616c4e736b57a6d1631fef3d2d8f8effab5ecb496c9742bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000875ad30582dd3a42b4bdd66f0654d9e79b7d65b6bca2a59ab957931a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afe22c4ae8db02dba5071d4a7b1b9fb98d2bf1d6b7a7dbdabd13a240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8acee5e348e9fd9c93332a3780f73ea14cbdd0e805f85016fb7c740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606122a527c2dee63e04f29630167e7ef3fad7ea8a20c091f4c0530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057105d02f1c1214c3434af0098b0643eb6a6fe80fe0b5397169c8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f903010cc1c575dc85ff6704385ce447db1a1fa5c1b02a656d3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b5d6014fdf09e1338a1fe1a5ab474fb69c23885be887202de880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000335e47452323b79c39a8819427dfee927a20b37cdc3c16f82ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157a2f43c3c41872c92cac3e76e545907cfc463eef804beaf2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f11ac5932ecc6cd68ccef132611c09c0dfa88429f32d6fb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007736d7f4b16c0e898a763d859fa641057018ec044ff52e92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a36fe4cd26e261ac2085a7641ae1ae55c5f127c48747f60800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206a9bed8c2808801465b38fd93ffface137a66ae36518a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d50bd1889dbf4d5ff715487217d139ac786469115b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006de99b70769a615e66cadccadbdf62b8c41bf73e71940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba27b2cf6bb2432e2891894757866946ec7d3a07d7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205ad4672e9e9e34d8ea3d8fd635ff3c21e54056140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020bdf47fa0479f1675a699b19ba0ce306fd9f266ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024469f380f7eb8915169340bf8d42148847fa2c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043d609deac06aa06a8f4a9b74e353e16363afbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000376b852204322b30b451d8e2d0d5a80f25bf880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643b50969896b113293aa430afcc21fc5f986000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f17b489e463d05a42587e9dffef54c542b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000650feff031f87b6c1adb13654e7aef5a170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033801f3f50229a9d40a71bafe96a0c5580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004153206dfa8904044975c25aba019bd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bddbf0165a43181323ffcb25e87fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189afed8ced8a355acce147bfd404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ad99134a246560f649114c9f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004836258fa84a1af3ccfebe536c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133b5f65ebb9cbf80ef0178d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e588f59a55bcae2ae4350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001342c0deffaf4bd2c071 0x19bb0cbbf5bdb1297d88ab5324dca53e01458fb76b03c93f3ca1c860055f6bcbc2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334872d1f4fddaaf58f9b4e569e7f4cdae90e1bae6482273805317ca0009486673400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017551db1adc3ef4d53ff24af225160f509f4d520e2c02d918eb98f58b691e76e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001065fff7b6e27e361931765aa96b7007716a3bacf09e7e462a84bc1117862a99c5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe26d6d989adb198ff77766a3a64438ee5c93239a89a663976514e2fd939bccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203b826864b0af6df74296e8a6b3e435e518ce49a78d0f8a7f50f523233a30cc31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031ecce5832cb95aa8c01b7c6abfcb57a5f281f76e8bcabfff25e6cded4cf0bdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002084be27a2e11e2e1f91bc1920fd298e45537d0d777bff33e99c611bee2301e9fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047b0f0a34030f5e0a294e5710b5e25e7fd92f158f5b8ccbbe4c2786132bd297a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013815b49d771173ca38f36f5f2c3e0656ea91aebf7ca65f45d88b4fcd2777552e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003975e17cc17708cf5ff16591541d2fe5a258862c624c0e9a6316deb76fbb52800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007997ad4cfa6ca506553e13a100d92525b58f2d5dd0192c68b6329ea58afc83ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc1c1a9583cdb9196c65e40501e86199b6a1ae2f9216d543dc586ed8423eac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a010af767e11d01120cd3d26176819f14ea3eb1ac054654ad3e1c23023ca680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a5f9bfa8e8a39365e81aa27cc05ca792f6f9d57b48db41cd6752d497b1a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000647c061fe736f3a392c02c367f986652e41670138dd1ad1a0dc05bacef56fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002471c232cfad9c9633f45e81d9b9279bfa78884ffdcac84cd172ddc0badec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4b44bdea54c0b16b1508b650337fb33d48660414bad1d47b85e41fdb962000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643f27ce2e21d84556580ab1a38b0c0e409313354843680b4f21932c39c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189215725185561d91f5f791760974ac06203f333ccccf9873ea420f02160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cddf6ecb11acd532fa3b28d6d323544674b1b75c5d5722694430c9a2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002069e538f21dbe36160d5b8bfa3fdd58cee085f4e6ca36d44dadcdbb6d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014171f4fc0e61c87f78463a3e12477fd84e3e05d1664e0a2f46209170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002132ce2f8bf636dc17963dca24fb613a6339c4dd2f4f2a9e78da99db58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001829428451f4635f9f93172b3f58ee9289654eaa4326a7712e0cf2c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9c0ea51ba4079611a859027bcf936a5d35831f5f8869ffca27d888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016940cde95f7000edda66075b8ec46c90c65a5528b76850bede3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c5b7925488677162cb802f12143b34367f08ea207b75520b5f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107acd18b5b18792c0a2503aceeb8e34952b57df3500361ce4fd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000854b1a07e11574ae5e23e5828eb6323756821a930fe17ec62e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009696e06a1a40176bcef2157d0855d7a48e44ef4689c670ffb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000342659da28bd82dc9512590d3f6baffe50a63f4e2e2c8e7fd700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004331bce200dfe6af3045fa663d68382947cd39f08a2305e4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001006e0aacc1a836be1d628e1f2b2746187fca677bf5ed731800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174ee9de451595a84232fe8923cd924eab08d7f165ea9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d9b24fdc0a3189c2b228d094aaf76e5c8a39133c39a220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063aba63e9bf0837e58e7c03e2d58a07bc6136453ae5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7eb70e1ab62eaaa1aa30856364b50c3da421589b840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143f26d37946719d2d44fa880e4d330d7ce6e10c110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a720b6cdbe891dd98c0c88dd1070950d65adc3101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310d9bad0b443568a4c7ffb02a0be4c943f5a038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e73439e05c66a368ddbc7d5a5cad8ac8d5221a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056399abab4a2490a64a877f39db2c5707ac4e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d73e118e0d9714c151464dd9a3b447d10eca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069ed4a06ecd613d5fc96d6b240055a06ddb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba4dadf5e62f738a9b00ae6f928b6788c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005651561fe00e1a359d69584bdec0171d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002829ea3a201bbd275e828a7099d36b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3d8b8b943f0fe8cff3f6afc79eea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010dd65595309d097bd83313260caa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbd6d780392b12f56abb0f45bf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa88005175d19e97c06bfb450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d45279deebeeb7625dd48c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045421683f72f2000bdf01e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001162b0ed4e1ec63e31e5 0xd6f7550a1b40ebb6efe809f330b675591fce179a727e24d77c26b838b57049e9f363dd9f7479f6542e3cfcbc231240d01fb936751 0x1d00329b8f48097b17b9bdd1fda302a87d7dff4b477f091a049ca8a23133a8b797b66630d29e11416c33c6749a8674d4dbb1bfc7c3,
  BSMonomPM.mk 56 0x104ddc3c06a26caeda 0xc5bc06118760d35648b true 0xdc562577871a71c8d614e993908138c7df7fbbea325acf239424cbd002752591d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf3079ce9f08e65ff09be2cf5da89dbf8b0105e489253477650c0cefb509b6b9c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004870360b407b2ef9320006fa51f121550a0710a3fe102a3f143479845f1240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091bda27456920fabc023a1ede9b3aab1c7c0cdf828166c431c0fe234e57af2991c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b698d736f66e4c1bc4c2e2697fc1256becc751901722d3e1b4ff863ef196a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001243afb3980f4cdc4984ac4bc7416a80576ee600920beeca98452ed9a34bc16ab700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047dc7af1d260fa887cd57ab4e4e6032f9ce91ed031caffdf870baf68a2c9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d0a3fc44c4dd565fefb84d81f7ed61ddf61700c1d63cfb3155d49889b1df7b59800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa59a594cc255c2aa5767eb1f17ca6897e4d2cef82fe2b0f7c6f0c866d9e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b88eaa63c02ee2f54f6fe939f4afbbf7881d0dfdf0bdd2425d908a90d30a6e1ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0021f9e2617679be32efbc74cbb55bbdb7a6177de0398f5c5b148e2867b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499177a31c06832003923a580ea28c8386f9bb0ddc04bd97de48c9d8aa2568d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f5e5a765abcbafddf178512acd42cde1668832a61054437081ad2e36a8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143792d5b972bb058ecd3eb38b51bd50c1e72eb7ada5254c100a106cf01a5fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040b9b44e696dfd2bcecccb1e3580c97c041031b7f9ebe917a41f537bdc2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd7f0d0dc0a7bfe2c07633d2c9d0bdd3ec73600871137bec1e24a1bf987e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ed4f0bdbb9d340e874704bb79bd1d8fef30a9dd0a38b392fd1732280f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000952740a1830c1faef498bef53f7b6980e56dfb4eff3a511e4e345219b5b1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045c96024bb65e778437e44dc34c0d72398ee170c1c6b5589c068b71412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077922cf1c2e905b868a5240bd73aab9ce4796eebfc61514997fe248ccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b30b37a7336477d1efe5de21f3d24cefd474e82952a07ee1b15f095f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016599ab7e067d0c9226d4c786538fc0f97dc79bae805390a3eaaa48075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157edbfce6de33457514c5eef4fe817eec0a0607d1278144dae0d3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179435a4b1ba10db60c3b6a9151f0e11569b1a13ef576037a02d044a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f67c6d6e0a1933a28fd85584306102f09d8cba4fb93e0d81c5d09e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137d282ba34011cf48d347078592234e72e1fbd42157a1641a595bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002347e8bb62b758c7ca9caddaf95caff1857b074abeee6b5ed55ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cae0cb18f9235453a51069bbdbe16eb2a48b1295857c72f1dcc6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eaf5bcf6bab2630e407986ad829722c9e1698003e9bdf347658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068176c985c8b0d22828277917562b5d6dfdc138124381ef04ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ba410ac0464440d7454b188a47db310bad03bb63cdc45f2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a13469126ad9d0dd3e7ec863d7d03ea12711e37db83ed026c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adeee2a1da7c2194c73f201d5943fcc375e360d0f4aaa95c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d595d07771ddd37b1890edef6b2a4d38dc6414a7d94fc520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468ba3865556c6aeae5ad44616c4df6cbadf858ae6bf46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d744f612f5756dc079c9dcffea7b3235e1ae0cb8f6d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f3a96b29b03c7b7274a2ced163cfae85bd334511770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a194f2bfac4c9dc6bb3a580092b9b3be5d5a2f3a5b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052cbcdcdd1e011a57bb19fc6529a73b332e541bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179135b8efa337ae71e5637b84b3ee727ca2ff8e630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e83f2f06e8e3e5d83d15c556e65eeeb9869d021c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295a1d2bb44adfefa76d2471580b1f70f1cf9de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d80e9be4deb3a74241d2424582e57a3631170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035967af658e1ec2e73b3592d7d6e912e312680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e8037514dc7f47ca354c9a1a1a96df1f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003214eafa8d1161b28599feaba71fcf1335000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002787b4a6a35a4e7e950243ea59a8924cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002067457e70e091de2470b0412740c260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016fe3e4ca5ad6b83affe4ca5a322558000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5088a2f195db8f01b207a2c384c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074e3732293d00a80b8afca45cec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e11381a2fa582dfe8e728dbec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f972286aed51c51fc968c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003563ef50aa8b5af975e8ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113ab873aa62734a1081 0x6f7b968bf8c8d6ba5ff879927d234707196dea76d7a73e46963a9f01f8f83127a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0cc2de59ad2dea072d8fa6d9423c6673b3d2a8c10c5d1122b06a4e7dae48a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290376201ff06825c03899df496d03df4873e68174bfe2653957049c316b2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e338841417899f2f7c4763737df25b49e9bb7b57c2e3b05b49b66c37b1689bced800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000215388c9d71f354994caa47d4be31666d8f8c6ad432638fd6eef17ad005bb18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ecbc9a537054a1116a48bbcbbb3fd8711b70b71f005133371402bcec5df81a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a1a694d079ce1baefa572d952623045a2e6e0d78ddc8425e3684e9d602f4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9e4171ede841eb0135843d16a59c610997303aa215f641b0341edf83a08bbf9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8bf53e6b0e8cc5f62414e00d20834e0cf963c9209c0e2b73532ea462a9c9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a73ce5ae9fea4252fba5828a84f311a6bcbe2090b54e5dba418f8333d84e2b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b599907033da370ca0937d80b5686c4278d3c0ee5f532e88ec1423bc08e0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002849027e2415e10ec3a0e50ecd5019549ae9f11a0aec8126490f03d82c3c50e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006560774606e9031f6612b9fccb7700c3a635e2b9b200313abbc5e69a80998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009577d9ed1056d4367cc53fea8ed39a85fd7a5b47829f087b7663e3c06512140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025903e278b750385f2b015dab96d98a5f17ed3607c36a4de38d1e5ea5953000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194b3f2566da2f213f6d7dcbb512b0384678048f5d46245d94f6dfb3561df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b565f6a65bd554ced8eedbf5c6252bf78058e0848f616250129eddd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003343a77d6cea39e1006fc7a768d1a7ffe6ee9c65da2080aa502a26ac25c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d025f7b35f90649cdaa8d4cfbccd9d62d3df6ba06e2c0fe3039e074380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3e0cb39c02457904d7fd41949d5d340d970d6544bc647dcf9bb119c580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040405f74abc702c783175695122e8ac82c00439f22e4d3f006ccc8dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eb562b765a15f9a6d52fed1842a1519d94a587e6919e7f1d8e39a34800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b7622d8fde20f7b4308d52096c7e5bf1fa67648fefb50c42a445f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000585ebb00d2d759f49f4d13027e6d45082f94e19909f0c9766a21bb98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008985a88f3c54274919762f3195a6a000c706cc07609dfcd01ed688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c7141c09a14085d590795416537386890dfb78bebeb8f6d23c78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087d9f1cea241b75053e23d95ea9d0dd5ad02245274b7e7c03d45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256cb16b467b9caddc762b20fd025e9207f6c88931619272c10c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000681c0d93e08aab551f9b529eae0bc727650bcb03187adeb63280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110c5b374366db094999059cc5bc3d5903e59e0e5145b788f6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dfba8e79b0d0789e149643fa679c161fbded2ec5fdc0a49c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061bed028793775c9f5496e4c7024331ad197e62e6a4857524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9bb887c847bd825f58e59f88f147aa20cb77c0b0db2d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6972fe62c39f0bd0d6b0d65254a5c76c9cec56001455400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d1cba6ca833cba487a9954d8579a187be54cda0de9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7f960754e956002f2145cee253cd355be97095ed9780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2ea5e06872217788ad3139ee3d37e36f10d687a5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8a7d94db4135b81041133a5ef8d781edf18eb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901a59184247512ee1be191116e1e50418a25bae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020625afb4421d837daae640fb06038dbf46738f2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001596629be10e6109dfc3ac9b47030d708321b0980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f43fe112d5228a69efdf06b5fd52d59c6922000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e00e4b8df72ff03e24982a8e69eed52c7c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003611deb13f89ddae331f69848c3c4898ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b01a8456505fa87e3f9285527f0dc5f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5762133183ab8dd5301fcd87f74fe3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002037f2b9f8fc248367884a831bc33a3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162b919f21c5207adf425b635b058e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e21b6292d34ac7b6be6e883d2fc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d5230b6a565b3d3119ce8cc87c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030fb3d49d619f2b37e0067442000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef93d8b14f6291bdb2f1c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ee3c4e6ba06f9c99a74a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b04c22be5bd0dd620f 0xf8dc1073c5fe476d9b108ae89e5a54d5e891950a149ddd0973f57e782756bf0ad95adb1972627fa61673cadca4ecc14ea4f0da49d 0x742aaa69a2879443fa990dc4685009c3c68522d25264f74beb99984173c5b6e495ad96d80ae9cf9570036d079b1ef2f09462be859,
  BSMonomPM.mk 56 0x133bdadf1c1734d6ed 0xa85f4dff0b53ee54c8c true 0xa2a79cf7157a34c35f291f88d1d82fcafce12cdc4e6fdf66f7394048531c3f97d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014645106a98907af0f996713a94e500a2c53339e10dbfb681813644a83f468cfe3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000473d5c43f273521e13e83654eb241202a3e046a7b45eb17caee791f5b92da1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000690395169987a88d9c6684982f46597153acf954b3b1ad8795b6ddd9675a30be9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003261ebc6680d3ea2283b18eb8f73e2d8a8c7113afca523213e44f189de47760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfcb797d70227ccbcc6662d8e011f3ac095125bdfcedf4a041954eb476377318c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a46f4b229cab0b163604c2e160945264963083ccd7044c5f0e270827984a248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d311d0d6e5f04b7f6a1833b09bfb855a31cf07a27924a707a4832cf7940e9471080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5189f29b1b6616ab5605b54763ac5d0450d6917535f8b5c495c3db023b9e920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7c3429cf4f4ec92e958a593b5944fb4f066ade7407be1c048ba930d5bbcaf7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbd3d1c24d909cffad63139c2c692f1a07622f745081e2dc5bed6004bbeabe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003205cbbffc2bf8e96393a32c3d6cb445d6d6065d277b3315036a8c76881403bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069cc82421f0594aa807f24679fc71ef04fc42640bd677519d9867430b6e4d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d84e665af61d10ef857ea5266e46b6527eb942ab330a4492f140dcddac7da4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ccf6bf1a3a8cec2509670a8bbf1ba49136af7c808e13499c66930b6df0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f243f18ebe8c25479c6d91bda451527f2a7605c655598d36aa25dabd0ef100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900c0b81535fcf0bc67571f741a52779131589c848342d5355f42d538950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060310cb299ac7cd2b562be9413751c72b0c7cabb02a9f19eb127ea98e61900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a67a7a830d54895925d67c9a1fc3e08ecd85104c733b13e10d8dd39bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a69fd8b8b0ab7a855e8bddd53bc5f2adc66cdfce50642a8b27bb48f340e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003688f64b496e09756c4a9e4b25d3c3466a73402f41a2184514af7012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd8c498dea495133ee11e711f70227a9fc0aea283daa45cd245fa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000581b6e665ce0deda1367abcdea5e2f50566a1772982e91aa131d6620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4c099ecda3887fa9dc36d82b2d59c310eef059c98b6c115b739c29c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d94afbea244ed3161de714059144d978fa55a3263c2e01be19b8360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8e2dfb71fbe597067ba203df84ba34c98f9cab8aa96854b0902fd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069d7af8fda06d34c757e5d6ee73df3e723014e6181ab5574082ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000758cfa25b737fbb0e34a2e8d77c560630f499ab0248301f6c7cb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fce46dfa125fc01568ca02c168a9465d5b8d0bf7e1f039596c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aec9a60af889366aeb12c741382676d5f447620bb0336db1d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0fa54abf11d130fad0857a957efb9b2a96ca5c37930cefd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017482ff54440d35a962b847eaae753c7d90a780da59fd005d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ac892351cd921ad3e9160acce6daf61a5245dd9b1ed44400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073bd57dd9288e8779b54db67c3bd59a64c86fc7e621464400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c235984a05c2259f23250617c6e2d2e9ce4633d99310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c280dacdf5f426e880b6e23ae68630fb66bfaf753ac4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223f1097fba68b8221fc1de65f1bb0ebf15cd1d10714000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055513abb98b984d74b9a8cc3c4626e659450aa0bf7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072ffd9f199961005410ca7191b8c4c52a30995c28c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7df3a239cad7e94c3760c359c9d76ad9ab53ad4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012077b3a4da8effde57604318f3ed4f993d72e5f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001670fd9b5d6315c20dac932df7b0022af066a8e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f2a6aa5a4ac9400e8a38099945b743c71cfa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8be9ba6e69729cd4c8a8d61e356893759d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6782bb93774f82bbbdc9fd633a2f1c74780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec4b4cd87d117dd9b0799124e9421605d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b465bfd36f3acf4b32f1a3cfaf6196c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ca3d6784d8cd41c3e35eac588f7b62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014046a33f82e8bc4fadb1eee6652d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c8050d3ae715755782e2da13ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062df5696289f462cce9e5cbeb2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024604ee61f90e5d11acff8e28800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d96574badb6f11602306fc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf239995c7dc8b6f42520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0b7b7e661b1f448089 0x51d2ec9ea160e4fa156e5dd05ce45b8bb615bca0c15c7ccf804eb5d6afd7a6690e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088674cbe61327d4cd387c1fb5509e400032c43df9e6584042e0626420936cfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b227f46733576ba0082fe31a7604f676c15a2b04d92b0bfefd5622889e9ed9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126e73e8b0550228a873c26a460795d6c213b92d173fe4d3cf6f1c63f155879600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2a8c54229f66d996f93d681010550cca9a781c9e39067ec9657f7f9d510b88e9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006647b8e3f7dcafb567132cf832747b40864752233476971a8d218a8b6c58500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e11e95649e338ae694de4528dac6dc575973f23fe97ff34a47722c673cf09f8ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da02d0925a1b3651a79b221652f330d499122222e5da00600e031977aae8358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adeccd4c86a403a09568fe5473166122f148756e99300ed3a622d67a4642a848c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee6f8d08d58353306f25bfcc728db6b4d36f316b28d1d8548dfa1168f3f5eec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053ee1ca937579dc9e8e4b481b76aedc5c42ea36d1e1c6325251ee10792d027aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009af75568b21b1460fe2df50e27110a5dc416bf9ac3398cbdaf5142f655236e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2ade6548ab3dafad43a135e8e586ad7ed63f7865a51dd52694f3ee31285c6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000415ffbde7dad53aa17929469d5d562f2512e1ab01ff89a51ff988cc1689c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063158ea0f7b395554d28171b4fb6cd9967a86d891d7aa62e03e2001ad4fb68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f995398aad1689ea7303b849065416885b0338d1d410c6b83a8c39fe54d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107782e754d091c89721537ab405c1916894792a3cf39bd9338dfe88585fb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2322b50add6a3de4be068e8ab6c1327c716549d4a751ac8448edf61fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020be465d778913f534b0dd342e0d8e176baccf4e3288e9e06eaf87ac573600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009afb90d3318729b1df5425f1b641bf51be4193562fab3decea51301fa2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000319b82764c3e2b5b8b9dc474cc5ece5ed2f22d05c44fbf8e01a3282d998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eb0464d56831c0a61e954d19d8bd1301aaafbfafab442a7dca0a488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a0dec9c475b312a70d9caa73ce07245b993e4caa25896f9ec18878a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195d789cb0b3f631913d00e768756e6f919d07f4fcdfb37770622dc180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fdd9a2ade0bf6ff4b83e8a1902f5d15414b968ba84b6b8074e179400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc6f01f0d69a96637de490cbc8a35c722552f64de02078d46438d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f86f770f465c9e232ab77a5dc06d71ebe733c19b3174f22fc73a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b1cbf238b16310051deea5e4378009a0ef6760bf6aea3e379b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156ee9eba6092352bf76cf1617fccb53b397687d6104d6af080d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcc9a9d76d1a59fb9fb60ff8407664f339242a477ec44beaa480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098a4c9ad9dac8dc9c3a84eee2a81ef92fb5cac4765032fd11c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083c9871801ea94d26d2152198ae303f495d156362217ea17300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003581647ea049a3f76ed32cd014469238f0f4f05ca0f67bf5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358dceb83536cf1eb6f786037e9517c2f0251e233b5a68e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb83520073a38494dc1d021d45129d47055d66fa201eb6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010da09343f487254717583f38a145ffbccb7a6f788c0c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329778381d27069472b034613158868af3abec22b37080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100c72a85136a6af95d62116922f40146c7762e2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086eab690394380f6e726ab8c73bef6d14bef7f6678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd295fb5f358432344689e256a82af72ead4d7472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115194b10cd1e95829ff54eac61d9176cf7eff490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019679403f4c0a492efe0b51842d0a1da381d6e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b228e416a9d6fa7718a3cb0ecf8671f41988600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002726f2850b7aec1d80fcc0afa010505e77b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe81bda08f28e967d2f2684266482873d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299a3627592583aead537f72a0e0d53815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b30e61baea551252d6c9a2862d4c4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cde1535eb9a0ee05beb617ec891637e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9a3ff3e39075faacc33c253e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0f446d93c0fa0b109b928cdd3a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000537e76ed465d91562ce4684beb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a6d06d023cf10746ed62f14400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c207dad90710cd09da4103f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b746988fa83936a92d62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea01a1016ff080fa9fe 0xb7760c9fb1ecab8d3c28b82d163c8c1882f5619abe96606248fe3f0a02a949884d116ab9792fd941345d0672e78b9acdc125bee89 0x5538e303ecac3e36733eb58fad34fdad052cee4ba084eb7411a5b9841257528a3a93cdbdaae1a4eba34f446a367253a54919fef90,
  BSMonomPM.mk 56 0x401beb0241e225ae29 0x9392675abaf4fc24f98 true 0x21d7866d9a1d5f55f31d37718c9e9183400340972384aee8496c53015bc2860122800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000442b9ab57c7a10589933922d531970dd8f0fc4be1b33e833b3b40f207d2948e8dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c67ed8492e46b2431ca1562a65aa93229810bf4c47953a4132a34b91e1d4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001609ca0c8a22f6e9b88757557c2d3914f548e37b501dee7782c5f6505f9525d26a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d18e9edc7dbf677af012c42c389b3c687d596651f3bb645a1cb160dfebfd9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcf08c86cbc2b8847fc463a782b8274b9c97d067c055273f23c68d1d4c30c889280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298b209ae784498b2edb7d2d6abaaf9678a89532799ca91ab526d97e06973a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb6a068701baa4725dbc9e5923597a8ab3d82f5f34904fc004a84d6265468ad878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054bf38e3fec7bb8c3fae07de00775898b8f22707998209c27e67bd44fc63d9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b248507cd854d2595b9110b5ee62492a2f6b72fe3c4d8008da5e5f56e7c9796dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058a7d20bc4460e710cdc8a5dd5d59dac16aeb74a2e1078fac8c292c192ce170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab4d15692941fc488c5d86e0f348ad9b1aa8ca72648c69070bbcd27003cf9e240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003713e7a2ab406cddc46f07ef8b9bb3ab37af4644e23a4d14bde3eb81d5521c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8d0f258c20babbe302254a1ea920978e4590a1accb22c856320a29b80158e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163197241d47c0e97b13bd8515c9e35c61a14fdc7c9938e23b33df34dfb980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009144b73c6026f0295f6daad95ed8c9eda075fd34128fcff37fd347e7288b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000625c9230c1277b31470c850b23da05cef4e86152d16dfbe696998b135c5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f2396aad3922f16c63829dac6d6a250def1714dc58f9565640989f3f0cf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001380a17df7b5578e429882800c937a826986c22cd76fe1f19f7bea530be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002482f3e996a196921462c5928c37aedd5d63486805e9f0a121ca8c41361800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d970652918adb66052da8cfb51dbcb8a84228a207003bfadc464a68c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dd1500e912c3961eaf3a0fa7018f75cb4ef29aaf1e707d6e3716c7da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503434d549ec197856dab9bc8d496cd46939d03e44d52d0d133612880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ca60023e40479712755f0c9b90161e63b271ef14300b3afcd7ce6ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bcea102b6e36f264d5842da7ef9018de7cd66466e711e7b7004f6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029539706e586b95d3cc3bcd32216fc19160d9f113b1d3f6e03599cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fe1e3b9cf3b3a4269617f1d990127e3b7b8a30a3293dfe686ea6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a71b73cf6a35d20d98459f2be2b0603d8388ec9462f33536a2ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a3abbe9c9e31c2012756d67aeed99f6787a537fd592339265f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d54375defa7ff6e231b2759347beed55f68de5676624f4288e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b58f9c26f087d6700beb7ab1a19831e9a1127477812667d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054901c8966fe067bbe4d4c493822faa7eb260afa46623fe60a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc254aceaa80b2530b2e2cffc2f8261c6af27a0265dee07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a435725f07c1e387abffef1e0282ba8edfbef9d136171fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a89a43b634c51c21b8d5b40c39e155a3c4169be9747ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000656f1444d3d19d82102974b2119a7563d382037e4cf70c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003138a7fb5ab91c719088fe6356242f40a5036dd5760980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d020f3ce9d32f5f031852ae499fc4986a10c09851b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7ad82771935d56ba633cd1c41479ef3f22be9be4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3846101b836b015a73d7f96736e6f5799ccebe150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc4b7d44dcdb90f7c7c8d34548b7dd78f96cc83c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000462d28cbd5b89dc8e3c41d9d99bf54a803faff280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ebea84953a953f776c87ee0d7ca1660fbca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000542a89b83a747bff5792cb711008415d0f7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e4302a39d51d78755ed011d49f558d4b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004696f367c0714652ffde6db3fc2e6da98d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7055ff78250c243a3585dd52a739dec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027d5ba5059f2a8afbbdb981b70aa135200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002130d809dc1abd24800c9e947ab0090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d4892a3765679cc2c99f5ad50100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000925178341610e51716d0cc635900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac4ec40e400f2971550071088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ffb4516ad75661cda9cffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f5184c9376c330f275aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db57b6146bb72193c2d 0x110f4e89e54c162e431b95cc5e52b6b1b7f1bc97d910c46e2596871dc4bc10cb3ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3e5c115d4ce31d783fd51dc52f67c377cc6fb0cd02291f39a6350b5a8315ea98c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee0d381843d639392ba5973490ccca25af418a6c0c52fa62d3b5345836f15a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022369e97d4c7790e8195dc6f6cdf1fdfd35bf95d346a9e9fa7d16c18d0b6721270c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ea0f9592420ca382d5ab47fd74f4b6f06402229de6e59aef7ccf50fc3c79b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f92f712a833841550a49635eb35fb8c37e52aec7c1f72562dac009879abd91a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004157dcb148d035821a8cc8b8c8f03ab41363d4f4257264811dde50a2921443a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024efaa44412021397ea2aae96b40b05ab642eff0fb3bf574e04052552aef108bda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d301d3d2fa68a79d385de0e36e4de3ec4de6982b818cc60c6fb318feaa1a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ea770ffcbfaa638e19db8218d81b8b23210d0383367cc34727c73bbaeb4cb1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a1a72214cb6753a2169f21e9646dba4b38582c86bf6938dad5551aefb56fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d4988a73230a8d67b52964b132621b11f7a08bb45a9ce573cf78fdd3cb76f1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c0fff6bf71bd15991c325422ebed1047352cd6e09dfea879745b71cdb8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015626e063e02ff72bb7b4245595d215de532f7752e47f193b606cac8c54c4a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c34c37bc4f7962a9ee24af9f00835af61f75edc32f4c041a8723a2fb616500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039329b58d13f83ac563411b1dddc7f10c1336cde4b0f347289823bacb34698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d93316917336ca15e7d2ea518ac2956303f34e22da359e98b4cf7f11be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000726f4a0a937f39c3d0f77568f137c56213c67c04b2bfe9f907965cebd05a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bbad49c51d20c1588fed0cd326180e1d015b1b058f6b702d09ce2a2b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7c59807b4aa38ab1976c0e4bf530635516be828a4ebf8d5b6ead9f04800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa5b6f468b008a5aa49c63099d48aed652b03e1bf9860c2132106fae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd8ca710b410e92c833c3537c72a2d44ad7ab07ba627d8aa93d3096d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018062060fb38b50e2a799bf2e089fe29a57f9f8d6ad82234377a3452800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bce32f400b4d28a85d9304958a391ad78cb900ef9c891e784968499800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c58445778c4e757d027d96f5c5fb9fe827ffc467e311bbdbbe4ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000883dc2a13646b42f8614040086211902f663639fefa78524d2465c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019ea9062ae6b269e6415e9f03390ead9352290eca0bc5a2ece03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d5f346ef4c4852255bc64a41c428e855a4ebefa05e20a877da7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001272c666175213aec4dbad09194e3788d91e8896f8ced0f84bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229a15ce77c435f412b09455435578fa275c50293a911b904b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c54cfc83f47b025a9f7f7bf88ccf17ecb116ce754160baa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26d7ed82ebc00d3453cc83ccad00c217364a2877a1105d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046a6ae3f0fe5174f732cb5d1aab0f1c4dbb339f911744ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354c72174c0888b68856490d07f3a5b23c0e8c0194a6a520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178d109e2b53313fd5c1dd5bddb89cbc2017b1d9786f5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4bf07ba7191e7d7a631d3a0710e7473e75010b8f9d780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006613e279bdf97098f0dc0e645f5ff9b78246658400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d38164387c8db385c0527bf8ca22ca59a3d64a61b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012680684f49fe5e9bcdf02eef9be8f7a43db6600de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000389945a9ea07c90cebccff2d7d33e8c9562a254840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000297aa37311fb0389165423c33b0644c76c254b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503366348fdd795024e9d1c000f9c1966c05be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000426bb6b2c8aa5ac37f8470410b9b86639df640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c779b3c713ba64ab52e7bb60b7d11f1df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004803d8f6f0afee8f458c7571e5288d2a290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037e2746054c42488fe05a073ee6143090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000313dd745f43682cd7f369634913212fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001956f0381f5d71ce0d26906637efe78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001314632c8a1a1cf348e1d9c5506bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cce50c818e95d19d8aee50868400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c29a1b0ea28ebaeeb4ecb48800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3cb80f43ec4b27c4057f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384963c7a6c4b68f75c0de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbe010914798ff38e67 0x263076233c6391635dd82edda65a46a98b7d4cdf89149a1c45325fc8c674e766b1bcb737c5ebab9232d79e4b1ca8e5e74950ba5a27 0x11c55ad097b8d4bd2219cdf8935dbe5c96b431a87649bc2f480a7ebad140d766a6d9b562ddace75c28c308ba2e1f06521040100b05
]

private theorem bx_HH_4_hne :
    (bsSlice 16 4 raw_sep_bH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_HH_4_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 16 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_4_r0) = true := by decide +kernel

private theorem bx_HH_4_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_4_r1) = true := by decide +kernel

private theorem bx_HH_4_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_4_r2) = true := by decide +kernel

private theorem bx_HH_4_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_4_r3) = true := by decide +kernel

private theorem bx_HH_4_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 16 4 raw_sep_bH_cH_2a_uvs) bx_HH_4_pms = true := by decide +kernel

private theorem bx_HH_4_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 6545989023527210 = true := by decide +kernel

private theorem bx_HH_4_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 1420310060173240 = true := by decide +kernel

private theorem bx_HH_4_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 83244013078284 = true := by decide +kernel

private theorem bx_HH_4_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 340061158910 = true := by decide +kernel

private theorem bx_HH_4_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 36849768483 = true := by decide +kernel

private theorem bx_HH_4_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 13198535390 = true := by decide +kernel

private theorem bx_HH_4_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 6799467438 = true := by decide +kernel

private theorem bx_HH_4_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 4534893758 = true := by decide +kernel

private theorem bx_HH_4_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 1402610614 = true := by decide +kernel

private theorem bx_HH_4_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4.1 124327555 = true := by decide +kernel

private theorem bx_HH_4_hj :
    bsCheckConv80JoinFast bx_HH_4_pms ((bx_HH_4_r0 ++ bx_HH_4_r1) ++ (bx_HH_4_r2 ++ bx_HH_4_r3)) st_HH_bxc4 (6545989023527210 + 1420310060173240) (83244013078284 + 340061158910) (36849768483 + 13198535390) (6799467438 + 4534893758) (1402610614 + 124327555) = true := by decide +kernel

theorem cert_HH_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_HH_bxc4 = true :=
  cert_fStageBCxChunk_v10 false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs lit_pURev_bpH_cH_2a
    bx_HH_4_r0 bx_HH_4_r1 bx_HH_4_r2 bx_HH_4_r3 bx_HH_4_pms st_HH_bxc4 6545989023527210 1420310060173240 83244013078284 340061158910 36849768483 13198535390 6799467438 4534893758 1402610614 124327555
    eq_pURev_bpH_cH_2a bx_HH_4_hne bx_HH_4_hp0 bx_HH_4_hp1 bx_HH_4_hp2 bx_HH_4_hp3 bx_HH_4_hpm bx_HH_4_hs0 bx_HH_4_hs1 bx_HH_4_hs2 bx_HH_4_hs3 bx_HH_4_hs4 bx_HH_4_hs5 bx_HH_4_hs6 bx_HH_4_hs7 bx_HH_4_hs8 bx_HH_4_hs9 bx_HH_4_hj

end TruthMines.UnconditionalPrimeGaps
