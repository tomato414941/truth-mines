import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc6_p0 : List (List Int) := [
  [
    Int.ofNat 324738546802, Int.negSucc 455936620043, Int.ofNat 16302539901, Int.ofNat 371257999166, Int.negSucc 498467864679, Int.ofNat 379123637294, Int.negSucc 174219330410, Int.ofNat 28095353544,
    Int.ofNat 20767319950, Int.negSucc 12290976485, Int.negSucc 5116015654, Int.ofNat 11384092058, Int.negSucc 8937022786, Int.ofNat 4755671918, Int.negSucc 1973472261, Int.ofNat 638127235,
    Int.negSucc 119090109, Int.negSucc 15766795, Int.ofNat 11544601, Int.ofNat 6397388, Int.negSucc 5771145, Int.negSucc 1136536, Int.ofNat 2721547, Int.negSucc 183034,
    Int.negSucc 1138738, Int.ofNat 219854, Int.ofNat 569751, Int.negSucc 310266, Int.negSucc 339614, Int.ofNat 406591, Int.ofNat 87348, Int.negSucc 303789,
    Int.ofNat 113756, Int.ofNat 169805, Int.negSucc 158437, Int.negSucc 90817, Int.ofNat 114022, Int.ofNat 48745, Int.negSucc 63169, Int.negSucc 33526,
    Int.ofNat 21080, Int.ofNat 21792, Int.ofNat 671, Int.negSucc 10174, Int.negSucc 4809, Int.ofNat 7086, Int.ofNat 10709, Int.negSucc 1044,
    Int.negSucc 14182, Int.negSucc 9996, Int.ofNat 4623, Int.ofNat 10512, Int.ofNat 5287, Int.negSucc 1382, Int.negSucc 3809, Int.negSucc 2610,
    Int.negSucc 598, Int.ofNat 520, Int.ofNat 696, Int.ofNat 433, Int.ofNat 151, Int.negSucc 1, Int.negSucc 48, Int.negSucc 42,
    Int.negSucc 24, Int.negSucc 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 890067562359, Int.negSucc 1467827285459, Int.ofNat 722232466235, Int.ofNat 36424923825, Int.negSucc 472597830210, Int.ofNat 527229148700, Int.negSucc 361808273006, Int.ofNat 171324759417,
    Int.negSucc 54465771519, Int.ofNat 10816279464, Int.negSucc 3188864809, Int.ofNat 4215102881, Int.negSucc 4555387191, Int.ofNat 3560139123, Int.negSucc 2127508868, Int.ofNat 899409136,
    Int.negSucc 191281086, Int.negSucc 33314339, Int.ofNat 23618334, Int.ofNat 12222553, Int.negSucc 11722215, Int.negSucc 2041587, Int.ofNat 5473466, Int.negSucc 445837,
    Int.negSucc 2269402, Int.ofNat 468214, Int.ofNat 1127546, Int.negSucc 637392, Int.negSucc 664363, Int.ofNat 822176, Int.ofNat 161294, Int.negSucc 606388,
    Int.ofNat 233887, Int.ofNat 333830, Int.negSucc 317816, Int.negSucc 177582, Int.ofNat 227934, Int.ofNat 95836, Int.negSucc 126892, Int.negSucc 66359,
    Int.ofNat 42669, Int.ofNat 43574, Int.ofNat 1312, Int.negSucc 21085, Int.negSucc 9414, Int.ofNat 15141, Int.ofNat 20737, Int.negSucc 2629,
    Int.negSucc 27804, Int.negSucc 20064, Int.ofNat 9220, Int.ofNat 21352, Int.ofNat 10353, Int.negSucc 2936, Int.negSucc 7513, Int.negSucc 5244,
    Int.negSucc 1178, Int.ofNat 1081, Int.ofNat 1370, Int.ofNat 869, Int.ofNat 301, Int.negSucc 8, Int.negSucc 94, Int.negSucc 85,
    Int.negSucc 49, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1212726974968, Int.negSucc 2233231421482, Int.ofNat 1715209004097, Int.negSucc 1028208662402, Int.ofNat 371389118042, Int.ofNat 91853468264, Int.negSucc 297622815279, Int.ofNat 292025487580,
    Int.negSucc 183054855176, Int.ofNat 71042904697, Int.negSucc 5279345597, Int.negSucc 14756523394, Int.ofNat 11555202188, Int.negSucc 4303187267, Int.ofNat 444346153, Int.ofNat 345476989,
    Int.negSucc 127567948, Int.negSucc 33670325, Int.ofNat 25462378, Int.ofNat 10634349, Int.negSucc 12174343, Int.negSucc 1381143, Int.ofNat 5507560, Int.negSucc 693671,
    Int.negSucc 2231006, Int.ofNat 562518, Int.ofNat 1090094, Int.negSucc 686155, Int.negSucc 621030, Int.ofNat 843795, Int.ofNat 123330, Int.negSucc 602251,
    Int.ofNat 253952, Int.ofNat 318622, Int.negSucc 324528, Int.negSucc 165746, Int.ofNat 230432, Int.ofNat 89860, Int.negSucc 129276, Int.negSucc 63692,
    Int.ofNat 44513, Int.ofNat 43066, Int.ofNat 635, Int.negSucc 22104, Int.negSucc 8804, Int.ofNat 16671, Int.ofNat 19658, Int.negSucc 3736,
    Int.negSucc 27220, Int.negSucc 19859, Int.ofNat 9559, Int.ofNat 21778, Int.ofNat 9851, Int.negSucc 3289, Int.negSucc 7392, Int.negSucc 5226,
    Int.negSucc 1105, Int.ofNat 1151, Int.ofNat 1341, Int.ofNat 863, Int.ofNat 292, Int.negSucc 18, Int.negSucc 91, Int.negSucc 86,
    Int.negSucc 48, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1381638132862, Int.negSucc 2697795502797, Int.ofNat 2446623841182, Int.negSucc 1929984203594, Int.ofNat 1193622967881, Int.negSucc 442424399995, Int.negSucc 89889528869, Int.ofNat 301912711880,
    Int.negSucc 265701773040, Int.ofNat 135239779284, Int.negSucc 29384442050, Int.negSucc 15411591787, Int.ofNat 18552053728, Int.negSucc 9188172612, Int.ofNat 2403025402, Int.negSucc 132599789,
    Int.negSucc 76731918, Int.negSucc 29954532, Int.ofNat 28221140, Int.ofNat 7908509, Int.negSucc 12709776, Int.negSucc 278037, Int.ofNat 5473480, Int.negSucc 1110748,
    Int.negSucc 2140530, Int.ofNat 720522, Int.ofNat 1019760, Int.negSucc 759632, Int.negSucc 547248, Int.ofNat 870697, Int.ofNat 61935, Int.negSucc 593310,
    Int.ofNat 287982, Int.ofNat 295173, Int.negSucc 340027, Int.negSucc 145403, Int.ofNat 237792, Int.ofNat 77393, Int.negSucc 133527, Int.negSucc 57965,
    Int.ofNat 47615, Int.ofNat 41630, Int.negSucc 1396, Int.negSucc 22218, Int.negSucc 7581, Int.ofNat 17286, Int.ofNat 19056, Int.negSucc 4880,
    Int.negSucc 27638, Int.negSucc 18944, Int.ofNat 10620, Int.ofNat 21770, Int.ofNat 9224, Int.negSucc 3680, Int.negSucc 7428, Int.negSucc 5087,
    Int.negSucc 960, Int.ofNat 1203, Int.ofNat 1333, Int.ofNat 842, Int.ofNat 273, Int.negSucc 26, Int.negSucc 92, Int.negSucc 85,
    Int.negSucc 46, Int.negSucc 20, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 921774946043, Int.negSucc 1931205880205, Int.ofNat 2072653183785, Int.negSucc 2018545137952, Int.ofNat 1625026758071, Int.negSucc 984855921001, Int.ofNat 349076221168, Int.ofNat 65913787401,
    Int.negSucc 207725240535, Int.ofNat 168885542562, Int.negSucc 78585154763, Int.ofNat 15413637443, Int.ofNat 7037190512, Int.negSucc 7144689108, Int.ofNat 2704785757, Int.negSucc 384833346,
    Int.negSucc 42413849, Int.negSucc 23090260, Int.ofNat 31437675, Int.ofNat 3912748, Int.negSucc 13033705, Int.ofNat 1247456, Int.ofNat 5255410, Int.negSucc 1675678,
    Int.negSucc 1957703, Int.ofNat 931574, Int.ofNat 903827, Int.negSucc 850668, Int.negSucc 439382, Int.ofNat 896471, Int.negSucc 23052, Int.negSucc 574510,
    Int.ofNat 334124, Int.ofNat 260229, Int.negSucc 361236, Int.negSucc 115589, Int.ofNat 247603, Int.ofNat 58783, Int.negSucc 138735, Int.negSucc 49271,
    Int.ofNat 51586, Int.ofNat 39108, Int.negSucc 4306, Int.negSucc 21604, Int.negSucc 5975, Int.ofNat 17343, Int.ofNat 18763, Int.negSucc 6231,
    Int.negSucc 28805, Int.negSucc 17311, Int.ofNat 12304, Int.ofNat 21343, Int.ofNat 8452, Int.negSucc 4111, Int.negSucc 7586, Int.negSucc 4827,
    Int.negSucc 751, Int.ofNat 1238, Int.ofNat 1342, Int.ofNat 804, Int.ofNat 246, Int.negSucc 32, Int.negSucc 97, Int.negSucc 83,
    Int.negSucc 45, Int.negSucc 19, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28994286104, Int.negSucc 99720154546, Int.ofNat 491184221642, Int.negSucc 909617090183, Int.ofNat 1129630461989, Int.negSucc 1037293827414, Int.ofNat 696901750935, Int.negSucc 295191365039,
    Int.ofNat 6123197054, Int.ofNat 109857524035, Int.negSucc 101763889811, Int.ofNat 52827401649, Int.negSucc 15887724124, Int.ofNat 1323820087, Int.ofNat 877765253, Int.negSucc 218369239,
    Int.negSucc 55261625, Int.negSucc 8272730, Int.ofNat 33396374, Int.negSucc 1689864, Int.negSucc 12750464, Int.ofNat 3165316, Int.ofNat 4751662, Int.negSucc 2328555,
    Int.negSucc 1645286, Int.ofNat 1161840, Int.ofNat 725911, Int.negSucc 944003, Int.negSucc 290973, Int.ofNat 912642, Int.negSucc 131709, Int.negSucc 539943,
    Int.ofNat 388143, Int.ofNat 210478, Int.negSucc 383142, Int.negSucc 75213, Int.ofNat 256655, Int.ofNat 33869, Int.negSucc 143531, Int.negSucc 37566,
    Int.ofNat 55951, Int.ofNat 35535, Int.negSucc 7858, Int.negSucc 20626, Int.negSucc 3966, Int.ofNat 17426, Int.ofNat 18291, Int.negSucc 8138,
    Int.negSucc 30041, Int.negSucc 15036, Int.ofNat 14266, Int.ofNat 20721, Int.ofNat 7477, Int.negSucc 4672, Int.negSucc 7736, Int.negSucc 4477,
    Int.negSucc 501, Int.ofNat 1280, Int.ofNat 1347, Int.ofNat 755, Int.ofNat 212, Int.negSucc 39, Int.negSucc 101, Int.negSucc 79,
    Int.negSucc 43, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 758718408663, Int.ofNat 1382826894480, Int.negSucc 983275646507, Int.ofNat 381248067851, Int.ofNat 242228073654, Int.negSucc 650370111127, Int.ofNat 712404205696, Int.negSucc 497960489124,
    Int.ofNat 204385395932, Int.ofNat 1154981975, Int.negSucc 73299516552, Int.ofNat 60966414810, Int.negSucc 28450782811, Int.ofNat 7856364350, Int.negSucc 980384522, Int.ofNat 31942241,
    Int.negSucc 77765181, Int.ofNat 13097413, Int.ofNat 31094611, Int.negSucc 8412391, Int.negSucc 11201536, Int.ofNat 5308125, Int.ofNat 3809503, Int.negSucc 2983043,
    Int.negSucc 1167704, Int.ofNat 1368102, Int.ofNat 477096, Int.negSucc 1019613, Int.negSucc 99812, Int.ofNat 908205, Int.negSucc 262484, Int.negSucc 481463,
    Int.ofNat 443729, Int.ofNat 140781, Int.negSucc 396660, Int.negSucc 23872, Int.ofNat 258434, Int.ofNat 4608, Int.negSucc 145671, Int.negSucc 23697,
    Int.ofNat 59896, Int.ofNat 30997, Int.negSucc 11002, Int.negSucc 20309, Int.negSucc 1818, Int.ofNat 19005, Int.ofNat 16548, Int.negSucc 11141,
    Int.negSucc 30032, Int.negSucc 12528, Int.ofNat 16022, Int.ofNat 20388, Int.ofNat 6105, Int.negSucc 5475, Int.negSucc 7651, Int.negSucc 4121,
    Int.negSucc 235, Int.ofNat 1374, Int.ofNat 1313, Int.ofNat 702, Int.ofNat 178, Int.negSucc 54, Int.negSucc 102, Int.negSucc 77,
    Int.negSucc 40, Int.negSucc 16, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1025418457889, Int.ofNat 1996624826176, Int.negSucc 1776093653008, Int.ofNat 1307736670006, Int.negSucc 646734191533, Int.ofNat 10185927127, Int.ofNat 374516919799, Int.negSucc 438464803486,
    Int.ofNat 293103999208, Int.negSucc 110831186286, Int.negSucc 1047589495, Int.ofNat 32451069344, Int.negSucc 23245527489, Int.ofNat 8914898391, Int.negSucc 1835449897, Int.ofNat 172811301,
    Int.negSucc 77367301, Int.ofNat 34405678, Int.ofNat 22776934, Int.negSucc 14870423, Int.negSucc 7920058, Int.ofNat 7248593, Int.ofNat 2322182, Int.negSucc 3485684,
    Int.negSucc 509730, Int.ofNat 1491029, Int.ofNat 156088, Int.negSucc 1046819, Int.ofNat 131251, Int.ofNat 863923, Int.negSucc 406988, Int.negSucc 392626,
    Int.ofNat 492263, Int.ofNat 53582, Int.negSucc 398035, Int.ofNat 35659, Int.ofNat 252317, Int.negSucc 28813, Int.negSucc 144538, Int.negSucc 7304,
    Int.ofNat 63101, Int.ofNat 25414, Int.negSucc 14440, Int.negSucc 19974, Int.ofNat 1211, Int.ofNat 20847, Int.ofNat 13585, Int.negSucc 14453,
    Int.negSucc 29233, Int.negSucc 9758, Int.ofNat 17841, Int.ofNat 19994, Int.ofNat 4335, Int.negSucc 6345, Int.negSucc 7398, Int.negSucc 3741,
    Int.ofNat 66, Int.ofNat 1484, Int.ofNat 1247, Int.ofNat 648, Int.ofNat 140, Int.negSucc 72, Int.negSucc 100, Int.negSucc 75,
    Int.negSucc 37, Int.negSucc 14, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p1 : List (List Int) := [
  [
    Int.negSucc 589551971591, Int.ofNat 1220319437595, Int.negSucc 1279144637462, Int.ofNat 1220559228694, Int.negSucc 963950719216, Int.ofNat 561257137437, Int.negSucc 162077666491, Int.negSucc 96685499926,
    Int.ofNat 176914467566, Int.negSucc 137054161824, Int.ofNat 64833477474, Int.negSucc 15347873733, Int.negSucc 2560964215, Int.ofNat 3514902198, Int.negSucc 1130488733, Int.ofNat 108433884,
    Int.negSucc 42454175, Int.ofNat 46207808, Int.ofNat 8330392, Int.negSucc 18625843, Int.negSucc 2734126, Int.ofNat 8336043, Int.ofNat 263816, Int.negSucc 3655966,
    Int.ofNat 302616, Int.ofNat 1471902, Int.negSucc 212911, Int.negSucc 992786, Int.ofNat 382399, Int.ofNat 759571, Int.negSucc 549160, Int.negSucc 268264,
    Int.ofNat 525441, Int.negSucc 49283, Int.negSucc 384406, Int.ofNat 102089, Int.ofNat 236290, Int.negSucc 66174, Int.negSucc 138236, Int.ofNat 11720,
    Int.ofNat 64636, Int.ofNat 18088, Int.negSucc 17873, Int.negSucc 18399, Int.ofNat 4609, Int.ofNat 21864, Int.ofNat 10235, Int.negSucc 17748,
    Int.negSucc 28277, Int.negSucc 6321, Int.ofNat 19847, Int.ofNat 19037, Int.ofNat 2334, Int.negSucc 7123, Int.negSucc 7101, Int.negSucc 3269,
    Int.ofNat 404, Int.ofNat 1564, Int.ofNat 1175, Int.ofNat 583, Int.ofNat 97, Int.negSucc 87, Int.negSucc 98, Int.negSucc 72,
    Int.negSucc 33, Int.negSucc 13, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 93816725137, Int.negSucc 112677057829, Int.negSucc 87860481916, Int.ofNat 337611301163, Int.negSucc 522660513877, Int.ofNat 550076045635, Int.negSucc 414243640876, Int.ofNat 202151451284,
    Int.negSucc 25017989655, Int.negSucc 58907631759, Int.ofNat 63462493795, Int.negSucc 36070001415, Int.ofNat 12500956874, Int.negSucc 2279121095, Int.ofNat 122639362, Int.negSucc 59390654,
    Int.ofNat 9409409, Int.ofNat 42219979, Int.negSucc 7491219, Int.negSucc 17303294, Int.ofNat 3230137, Int.ofNat 7737280, Int.negSucc 2085861, Int.negSucc 3238595,
    Int.ofNat 1180713, Int.ofNat 1241095, Int.negSucc 591511, Int.negSucc 831585, Int.ofNat 625862, Int.ofNat 582316, Int.negSucc 666074, Int.negSucc 108121,
    Int.ofNat 529531, Int.negSucc 161101, Int.negSucc 351156, Int.ofNat 170078, Int.ofNat 209616, Int.negSucc 105699, Int.negSucc 125895, Int.ofNat 32876,
    Int.ofNat 63760, Int.ofNat 9268, Int.negSucc 21513, Int.negSucc 14972, Int.ofNat 8592, Int.ofNat 20894, Int.ofNat 6974, Int.negSucc 20450,
    Int.negSucc 27725, Int.negSucc 1933, Int.ofNat 22131, Int.ofNat 17043, Int.ofNat 284, Int.negSucc 7648, Int.negSucc 6872, Int.negSucc 2647,
    Int.ofNat 773, Int.ofNat 1571, Int.ofNat 1118, Int.ofNat 502, Int.ofNat 48, Int.negSucc 95, Int.negSucc 99, Int.negSucc 67,
    Int.negSucc 29, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 460638390606, Int.negSucc 876307661409, Int.ofNat 725963624537, Int.negSucc 460055691784, Int.ofNat 131940905706, Int.ofNat 145597330474, Int.negSucc 276358001846, Int.ofNat 251220407381,
    Int.negSucc 143199493009, Int.ofNat 40655703909, Int.ofNat 11860216675, Int.negSucc 20529042186, Int.ofNat 11701099717, Int.negSucc 3707009704, Int.ofNat 665971978, Int.negSucc 141364197,
    Int.ofNat 51452082, Int.ofNat 24524272, Int.negSucc 19495459, Int.negSucc 11009642, Int.ofNat 8130195, Int.ofNat 5269350, Int.negSucc 4084799, Int.negSucc 2125740,
    Int.ofNat 1905328, Int.ofNat 756492, Int.negSucc 897652, Int.negSucc 548553, Int.ofNat 817116, Int.ofNat 332707, Int.negSucc 731960, Int.ofNat 80899,
    Int.ofNat 492654, Int.negSucc 276888, Int.negSucc 290959, Int.ofNat 236346, Int.ofNat 166289, Int.negSucc 143990, Int.negSucc 104320, Int.ofNat 54327,
    Int.ofNat 59012, Int.negSucc 1071, Int.negSucc 23610, Int.negSucc 9969, Int.ofNat 11630, Int.ofNat 19185, Int.ofNat 3801, Int.negSucc 23532,
    Int.negSucc 26462, Int.ofNat 3463, Int.ofNat 23826, Int.ofNat 14341, Int.negSucc 1688, Int.negSucc 8084, Int.negSucc 6541, Int.negSucc 1900,
    Int.ofNat 1104, Int.ofNat 1543, Int.ofNat 1057, Int.ofNat 406, Int.ofNat 2, Int.negSucc 99, Int.negSucc 100, Int.negSucc 59,
    Int.negSucc 25, Int.negSucc 9, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 370120341761, Int.negSucc 748711669376, Int.ofNat 749757425035, Int.negSucc 690936095294, Int.ofNat 538819026162, Int.negSucc 315740977520, Int.ofNat 93193640768, Int.ofNat 55951653082,
    Int.negSucc 105648930506, Int.ofNat 84337768049, Int.negSucc 41862070604, Int.ofNat 11879198921, Int.negSucc 508134169, Int.negSucc 879476458, Int.ofNat 243957229, Int.negSucc 55861405,
    Int.ofNat 57934211, Int.negSucc 1620154, Int.negSucc 22528083, Int.negSucc 1217121, Int.ofNat 10070754, Int.ofNat 1307641, Int.negSucc 5037907, Int.negSucc 422398,
    Int.ofNat 2230501, Int.ofNat 60240, Int.negSucc 1039118, Int.negSucc 169290, Int.ofNat 910245, Int.ofNat 31389, Int.negSucc 720442, Int.ofNat 282465,
    Int.ofNat 398607, Int.negSucc 382399, Int.negSucc 194173, Int.ofNat 288156, Int.ofNat 103005, Int.negSucc 172832, Int.negSucc 73155, Int.ofNat 72520,
    Int.ofNat 49726, Int.negSucc 10930, Int.negSucc 23582, Int.negSucc 5346, Int.ofNat 14397, Int.ofNat 17799, Int.negSucc 840, Int.negSucc 26660,
    Int.negSucc 23192, Int.ofNat 8977, Int.ofNat 24500, Int.ofNat 11438, Int.negSucc 3749, Int.negSucc 8437, Int.negSucc 5912, Int.negSucc 1152,
    Int.ofNat 1380, Int.ofNat 1515, Int.ofNat 959, Int.ofNat 310, Int.negSucc 36, Int.negSucc 106, Int.negSucc 97, Int.negSucc 53,
    Int.negSucc 22, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6173225644, Int.negSucc 26943828333, Int.ofNat 138901341850, Int.negSucc 292161773187, Int.ofNat 418523320071, Int.negSucc 444911221608, Int.ofNat 351080018834, Int.negSucc 190385357007,
    Int.ofNat 46655070764, Int.ofNat 28970920913, Int.negSucc 41328171344, Int.ofNat 25336173844, Int.negSucc 9468624375, Int.ofNat 2221210807, Int.negSucc 396933167, Int.ofNat 78906420,
    Int.ofNat 26417338, Int.negSucc 20158945, Int.negSucc 14422165, Int.ofNat 7186708, Int.ofNat 7758896, Int.negSucc 2661337, Int.negSucc 4310487, Int.ofNat 1412651,
    Int.ofNat 1900567, Int.negSucc 703033, Int.negSucc 921385, Int.ofNat 254094, Int.ofNat 860625, Int.negSucc 287218, Int.negSucc 610687, Int.ofNat 465213,
    Int.ofNat 245295, Int.negSucc 455338, Int.negSucc 65865, Int.ofNat 314041, Int.ofNat 23101, Int.negSucc 186895, Int.negSucc 33373, Int.ofNat 85124,
    Int.ofNat 36176, Int.negSucc 20048, Int.negSucc 21230, Int.negSucc 571, Int.ofNat 16334, Int.ofNat 16296, Int.negSucc 6656, Int.negSucc 29442,
    Int.negSucc 17738, Int.ofNat 14263, Int.ofNat 23887, Int.ofNat 8446, Int.negSucc 5821, Int.negSucc 8651, Int.negSucc 4952, Int.negSucc 455,
    Int.ofNat 1585, Int.ofNat 1490, Int.ofNat 817, Int.ofNat 220, Int.negSucc 67, Int.negSucc 114, Int.negSucc 89, Int.negSucc 47,
    Int.negSucc 18, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 277297898396, Int.ofNat 528763683946, Int.negSucc 437835686256, Int.ofNat 266637217160, Int.negSucc 42404066589, Int.negSucc 159238684976, Int.ofNat 262318827281, Int.negSucc 247091181845,
    Int.ofNat 159283588304, Int.negSucc 67032471628, Int.ofNat 11569128844, Int.ofNat 6252639456, Int.negSucc 5608334344, Int.ofNat 2064867940, Int.negSucc 471662683, Int.ofNat 113352754,
    Int.negSucc 7200466, Int.negSucc 22087883, Int.negSucc 2658708, Int.ofNat 10227937, Int.ofNat 2986535, Int.negSucc 4875378, Int.negSucc 2232188, Int.ofNat 2631271,
    Int.ofNat 937631, Int.negSucc 1238296, Int.negSucc 519285, Int.ofNat 604494, Int.ofNat 642887, Int.negSucc 563666, Int.negSucc 393929, Int.ofNat 591699,
    Int.ofNat 39123, Int.negSucc 471213, Int.ofNat 82312, Int.ofNat 299386, Int.negSucc 63723, Int.negSucc 179416, Int.ofNat 10641, Int.ofNat 89253,
    Int.ofNat 19009, Int.negSucc 26507, Int.negSucc 17012, Int.ofNat 3766, Int.ofNat 18244, Int.ofNat 13442, Int.negSucc 13534, Int.negSucc 30255,
    Int.negSucc 10929, Int.ofNat 18754, Int.ofNat 22462, Int.ofNat 5057, Int.negSucc 7817, Int.negSucc 8416, Int.negSucc 3847, Int.ofNat 175,
    Int.ofNat 1756, Int.ofNat 1414, Int.ofNat 657, Int.ofNat 139, Int.negSucc 96, Int.negSucc 118, Int.negSucc 79, Int.negSucc 41,
    Int.negSucc 14, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 227532211398, Int.ofNat 465003852655, Int.negSucc 482424959457, Int.ofNat 472319367156, Int.negSucc 394639118828, Int.ofNat 241082064383, Int.negSucc 57416992284, Int.negSucc 83177588834,
    Int.ofNat 136222821065, Int.negSucc 114556729839, Int.ofNat 64961385196, Int.negSucc 25567681829, Int.ofNat 6737859183, Int.negSucc 1136189845, Int.ofNat 121170836, Int.ofNat 27265472,
    Int.negSucc 20691056, Int.negSucc 14166505, Int.ofNat 6883421, Int.ofNat 8390949, Int.negSucc 1980356, Int.negSucc 4828607, Int.ofNat 336924, Int.ofNat 2808865,
    Int.negSucc 330555, Int.negSucc 1319417, Int.ofNat 51006, Int.ofNat 769449, Int.ofNat 290393, Int.negSucc 727893, Int.negSucc 90657, Int.ofNat 615186,
    Int.negSucc 189354, Int.negSucc 407205, Int.ofNat 220360, Int.ofNat 239355, Int.negSucc 140482, Int.negSucc 150772, Int.ofNat 52909, Int.ofNat 84368,
    Int.ofNat 567, Int.negSucc 30609, Int.negSucc 11862, Int.ofNat 9699, Int.ofNat 18825, Int.ofNat 7443, Int.negSucc 18989, Int.negSucc 28753,
    Int.negSucc 4256, Int.ofNat 22960, Int.ofNat 20191, Int.ofNat 829, Int.negSucc 9201, Int.negSucc 7665, Int.negSucc 2837, Int.ofNat 831,
    Int.ofNat 1865, Int.ofNat 1250, Int.ofNat 521, Int.ofNat 58, Int.negSucc 121, Int.negSucc 112, Int.negSucc 72, Int.negSucc 34,
    Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20784560895, Int.negSucc 9172472481, Int.negSucc 92350509014, Int.ofNat 247260348892, Int.negSucc 385422979699, Int.ofNat 416813636501, Int.negSucc 312518291785, Int.ofNat 136553897216,
    Int.ofNat 11112156063, Int.negSucc 75363967094, Int.ofNat 69798538865, Int.negSucc 39094038060, Int.ofNat 14890896337, Int.negSucc 3951997043, Int.ofNat 760267786, Int.negSucc 90711674,
    Int.negSucc 16984619, Int.negSucc 1118387, Int.ofNat 11153620, Int.ofNat 2533746, Int.negSucc 5027872, Int.negSucc 2496158, Int.ofNat 2327363, Int.ofNat 1786897,
    Int.negSucc 1418374, Int.negSucc 838638, Int.ofNat 597839, Int.ofNat 667395, Int.negSucc 117579, Int.negSucc 716144, Int.ofNat 240999, Int.ofNat 510814,
    Int.negSucc 394885, Int.negSucc 266268, Int.ofNat 324458, Int.ofNat 138918, Int.negSucc 196987, Int.negSucc 100691, Int.ofNat 88733, Int.ofNat 68878,
    Int.negSucc 18508, Int.negSucc 30505, Int.negSucc 4198, Int.ofNat 14529, Int.ofNat 16991, Int.ofNat 591, Int.negSucc 23163, Int.negSucc 25528,
    Int.ofNat 2953, Int.ofNat 26263, Int.ofNat 16550, Int.negSucc 3613, Int.negSucc 9819, Int.negSucc 6566, Int.negSucc 1864, Int.ofNat 1460,
    Int.ofNat 1867, Int.ofNat 1033, Int.ofNat 406, Int.negSucc 24, Int.negSucc 137, Int.negSucc 100, Int.negSucc 66, Int.negSucc 25,
    Int.negSucc 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc6_p2 : List (List Int) := [
  [
    Int.ofNat 221952500994, Int.negSucc 418314780356, Int.ofNat 322325518145, Int.negSucc 137437041265, Int.negSucc 92227547343, Int.ofNat 266386200183, Int.negSucc 307639973062, Int.ofNat 225795306448,
    Int.negSucc 100082991296, Int.ofNat 7254287632, Int.ofNat 27891111339, Int.negSucc 24975074657, Int.ofNat 12250474549, Int.negSucc 3913405585, Int.ofNat 868524834, Int.negSucc 143218698,
    Int.negSucc 951546, Int.ofNat 9382006, Int.ofNat 7165669, Int.negSucc 3396769, Int.negSucc 4168494, Int.ofNat 507424, Int.ofNat 2607199, Int.ofNat 137470,
    Int.negSucc 1730423, Int.ofNat 24624, Int.ofNat 837258, Int.ofNat 317463, Int.negSucc 434796, Int.negSucc 507144, Int.ofNat 511861, Int.ofNat 274605,
    Int.negSucc 524943, Int.negSucc 59479, Int.ofNat 366742, Int.ofNat 9006, Int.negSucc 218942, Int.negSucc 34051, Int.ofNat 110564, Int.ofNat 42974,
    Int.negSucc 33896, Int.negSucc 25238, Int.ofNat 3840, Int.ofNat 17507, Int.ofNat 13147, Int.negSucc 6418, Int.negSucc 25905, Int.negSucc 20692,
    Int.ofNat 10864, Int.ofNat 27945, Int.ofNat 11233, Int.negSucc 7500, Int.negSucc 9616, Int.negSucc 5354, Int.negSucc 826, Int.ofNat 1975,
    Int.ofNat 1727, Int.ofNat 824, Int.ofNat 289, Int.negSucc 97, Int.negSucc 138, Int.negSucc 89, Int.negSucc 59, Int.negSucc 17,
    Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 202951095776, Int.negSucc 403610902709, Int.ofNat 379448677002, Int.negSucc 302357639130, Int.ofNat 168064615609, Int.negSucc 16351451434, Int.negSucc 94357347092, Int.ofNat 130694528167,
    Int.negSucc 104740996993, Int.ofNat 55999723799, Int.negSucc 17989660099, Int.ofNat 840567378, Int.ofNat 2425552249, Int.negSucc 1324823024, Int.ofNat 376850376, Int.negSucc 85342355,
    Int.ofNat 11474780, Int.ofNat 9031327, Int.negSucc 18636, Int.negSucc 4827464, Int.negSucc 1142451, Int.ofNat 2010727, Int.ofNat 1519177, Int.negSucc 1116129,
    Int.negSucc 1207148, Int.ofNat 797261, Int.ofNat 657246, Int.negSucc 100449, Int.negSucc 546958, Int.negSucc 166190, Int.ofNat 623730, Int.negSucc 42185,
    Int.negSucc 522701, Int.ofNat 166510, Int.ofNat 327325, Int.negSucc 123724, Int.negSucc 199915, Int.ofNat 39309, Int.ofNat 113686, Int.ofNat 10129,
    Int.negSucc 43705, Int.negSucc 15169, Int.ofNat 12789, Int.ofNat 16218, Int.ofNat 7340, Int.negSucc 11148, Int.negSucc 28195, Int.negSucc 14345,
    Int.ofNat 20005, Int.ofNat 26582, Int.ofNat 4459, Int.negSucc 9816, Int.negSucc 8946, Int.negSucc 4146, Int.ofNat 401, Int.ofNat 2212,
    Int.ofNat 1474, Int.ofNat 671, Int.ofNat 142, Int.negSucc 145, Int.negSucc 125, Int.negSucc 84, Int.negSucc 46, Int.negSucc 12,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62503988739, Int.negSucc 137101380796, Int.ofNat 166415431763, Int.negSucc 192785304203, Int.ofNat 190555966078, Int.negSucc 146521524706, Int.ofNat 73947225234, Int.negSucc 5056101707,
    Int.negSucc 33576865019, Int.ofNat 38622795584, Int.negSucc 25502437007, Int.ofNat 11237004524, Int.negSucc 3257507332, Int.ofNat 572989793, Int.negSucc 55206540, Int.negSucc 8390212,
    Int.ofNat 11172326, Int.ofNat 2585338, Int.negSucc 3618276, Int.negSucc 2910317, Int.ofNat 1251649, Int.ofNat 1889515, Int.ofNat 87871, Int.negSucc 1556179,
    Int.negSucc 219588, Int.ofNat 1150389, Int.ofNat 162467, Int.negSucc 399433, Int.negSucc 427749, Int.ofNat 183092, Int.ofNat 534208, Int.negSucc 348253,
    Int.negSucc 373672, Int.ofNat 358352, Int.ofNat 200830, Int.negSucc 231553, Int.negSucc 132738, Int.ofNat 104049, Int.ofNat 92632, Int.negSucc 24095,
    Int.negSucc 43232, Int.negSucc 788, Int.ofNat 17146, Int.ofNat 12119, Int.ofNat 2817, Int.negSucc 16530, Int.negSucc 29010, Int.negSucc 4459,
    Int.ofNat 27481, Int.ofNat 21781, Int.negSucc 2051, Int.negSucc 10919, Int.negSucc 7937, Int.negSucc 2680, Int.ofNat 1505, Int.ofNat 2171,
    Int.ofNat 1207, Int.ofNat 519, Int.negSucc 4, Int.negSucc 160, Int.negSucc 111, Int.negSucc 79, Int.negSucc 31, Int.negSucc 9,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70457471496, Int.ofNat 131489597307, Int.negSucc 99590335041, Int.ofNat 43414458472, Int.ofNat 23025910244, Int.negSucc 72601115374, Int.ofNat 85190197298, Int.negSucc 63770371997,
    Int.ofNat 29688081678, Int.negSucc 3888380302, Int.negSucc 6414770331, Int.ofNat 6176022357, Int.negSucc 3032001290, Int.ofNat 941737882, Int.negSucc 204156004, Int.ofNat 34350102,
    Int.ofNat 2385685, Int.negSucc 2194058, Int.negSucc 3433300, Int.negSucc 162164, Int.ofNat 2277677, Int.ofNat 647426, Int.negSucc 1025328, Int.negSucc 1074193,
    Int.ofNat 775229, Int.ofNat 888720, Int.negSucc 413013, Int.negSucc 414642, Int.negSucc 152582, Int.ofNat 403683, Int.ofNat 264086, Int.negSucc 538191,
    Int.negSucc 93038, Int.ofNat 443938, Int.ofNat 2499, Int.negSucc 271012, Int.negSucc 28132, Int.ofNat 137959, Int.ofNat 50878, Int.negSucc 48704,
    Int.negSucc 32538, Int.ofNat 11561, Int.ofNat 18017, Int.ofNat 7915, Int.negSucc 2995, Int.negSucc 22043, Int.negSucc 25535, Int.ofNat 7284,
    Int.ofNat 31248, Int.ofNat 14633, Int.negSucc 7556, Int.negSucc 11074, Int.negSucc 6431, Int.negSucc 1048, Int.ofNat 2246, Int.ofNat 1960,
    Int.ofNat 951, Int.ofNat 343, Int.negSucc 114, Int.negSucc 157, Int.negSucc 100, Int.negSucc 68, Int.negSucc 20, Int.negSucc 6,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49612503944, Int.ofNat 101963128202, Int.negSucc 108725645339, Int.ofNat 113810939830, Int.negSucc 107631554873, Int.ofNat 83677977430, Int.negSucc 46530006416, Int.ofNat 10538378830,
    Int.ofNat 11190750369, Int.negSucc 16173117174, Int.ofNat 11420077104, Int.negSucc 5287021894, Int.ofNat 1676499206, Int.negSucc 373248649, Int.ofNat 58200207, Int.ofNat 1022763,
    Int.negSucc 1796233, Int.negSucc 2914309, Int.negSucc 1146968, Int.ofNat 1921694, Int.ofNat 1425306, Int.negSucc 896549, Int.negSucc 1024482, Int.negSucc 27225,
    Int.ofNat 1135843, Int.ofNat 146711, Int.negSucc 686698, Int.negSucc 150008, Int.ofNat 98378, Int.ofNat 411805, Int.negSucc 74397, Int.negSucc 518718,
    Int.ofNat 221227, Int.ofNat 369258, Int.negSucc 200343, Int.negSucc 218229, Int.ofNat 81409, Int.ofNat 128479, Int.ofNat 1375, Int.negSucc 58503,
    Int.negSucc 15284, Int.ofNat 21696, Int.ofNat 13975, Int.ofNat 3164, Int.negSucc 8195, Int.negSucc 27381, Int.negSucc 17303, Int.ofNat 19855,
    Int.ofNat 29578, Int.ofNat 6245, Int.negSucc 11093, Int.negSucc 10672, Int.negSucc 4408, Int.ofNat 649, Int.ofNat 2433, Int.ofNat 1698,
    Int.ofNat 723, Int.ofNat 124, Int.negSucc 157, Int.negSucc 147, Int.negSucc 92, Int.negSucc 49, Int.negSucc 14, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2663514300, Int.ofNat 8524255481, Int.negSucc 17534095557, Int.ofNat 31228278167, Int.negSucc 47820353406, Int.ofNat 62869870435, Int.negSucc 69354281393, Int.ofNat 62608038390,
    Int.negSucc 45274182749, Int.ofNat 25704180589, Int.negSucc 11226063386, Int.ofNat 3719094961, Int.negSucc 947087836, Int.ofNat 189809012, Int.negSucc 23798181, Int.ofNat 2605565,
    Int.negSucc 3563858, Int.negSucc 1048766, Int.ofNat 1102645, Int.ofNat 1902497, Int.negSucc 427728, Int.negSucc 1239158, Int.negSucc 125440, Int.ofNat 606530,
    Int.ofNat 759555, Int.negSucc 514917, Int.negSucc 510024, Int.ofNat 160861, Int.ofNat 184981, Int.ofNat 258570, Int.negSucc 333777, Int.negSucc 300540,
    Int.ofNat 444262, Int.ofNat 145170, Int.negSucc 324826, Int.negSucc 81105, Int.ofNat 151081, Int.ofNat 79429, Int.negSucc 39751, Int.negSucc 51393,
    Int.ofNat 5027, Int.ofNat 24116, Int.ofNat 8350, Int.negSucc 702, Int.negSucc 16031, Int.negSucc 28125, Int.negSucc 4110, Int.ofNat 28251,
    Int.ofNat 24007, Int.negSucc 1733, Int.negSucc 13555, Int.negSucc 9026, Int.negSucc 1961, Int.ofNat 1751, Int.ofNat 2372, Int.ofNat 1415,
    Int.ofNat 436, Int.negSucc 33, Int.negSucc 167, Int.negSucc 140, Int.negSucc 75, Int.negSucc 34, Int.negSucc 10, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 23594312016, Int.negSucc 52158662750, Int.ofNat 68846208436, Int.negSucc 92968610783, Int.ofNat 104279275610, Int.negSucc 81066488120, Int.ofNat 25955869964, Int.ofNat 31590425113,
    Int.negSucc 61660381003, Int.ofNat 58324882673, Int.negSucc 37490023835, Int.ofNat 17481591680, Int.negSucc 5994076851, Int.ofNat 1507173287, Int.negSucc 268286564, Int.ofNat 27310218,
    Int.negSucc 2666721, Int.ofNat 1341712, Int.ofNat 1492870, Int.ofNat 249901, Int.negSucc 1403150, Int.negSucc 363116, Int.ofNat 548126, Int.ofNat 584584,
    Int.ofNat 154188, Int.negSucc 787371, Int.negSucc 78088, Int.ofNat 313420, Int.ofNat 123974, Int.ofNat 50000, Int.negSucc 427091, Int.ofNat 32786,
    Int.ofNat 468051, Int.negSucc 146262, Int.negSucc 298487, Int.ofNat 82946, Int.ofNat 148217, Int.ofNat 13056, Int.negSucc 57594, Int.negSucc 32054,
    Int.ofNat 19984, Int.ofNat 22559, Int.ofNat 1762, Int.negSucc 7645, Int.negSucc 21003, Int.negSucc 22744, Int.ofNat 8907, Int.ofNat 32625,
    Int.ofNat 15794, Int.negSucc 9658, Int.negSucc 13886, Int.negSucc 6057, Int.ofNat 8, Int.ofNat 2384, Int.ofNat 2209, Int.ofNat 1001,
    Int.ofNat 188, Int.negSucc 120, Int.negSucc 179, Int.negSucc 118, Int.negSucc 58, Int.negSucc 23, Int.negSucc 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49404979419, Int.ofNat 82939334996, Int.negSucc 24451884547, Int.negSucc 81274493253, Int.ofNat 193516670994, Int.negSucc 243622227382, Int.ofNat 198240614018, Int.negSucc 92554868632,
    Int.negSucc 4657304235, Int.ofNat 50294116540, Int.negSucc 48758795837, Int.ofNat 28569931326, Int.negSucc 11570584742, Int.ofNat 3325222372, Int.negSucc 676404834, Int.ofNat 88511156,
    Int.negSucc 3546798, Int.ofNat 1592660, Int.negSucc 104624, Int.negSucc 1033617, Int.negSucc 886656, Int.ofNat 635409, Int.ofNat 577722, Int.ofNat 225860,
    Int.negSucc 376453, Int.negSucc 618982, Int.ofNat 379744, Int.ofNat 227358, Int.negSucc 16294, Int.negSucc 116121, Int.negSucc 315014, Int.ofNat 324785,
    Int.ofNat 264486, Int.negSucc 358643, Int.negSucc 124176, Int.ofNat 189544, Int.ofNat 76792, Int.negSucc 34712, Int.negSucc 52753, Int.negSucc 11060,
    Int.ofNat 31252, Int.ofNat 14614, Int.negSucc 6283, Int.negSucc 12603, Int.negSucc 23697, Int.negSucc 12466, Int.ofNat 21433, Int.ofNat 30950,
    Int.ofNat 5642, Int.negSucc 15540, Int.negSucc 12228, Int.negSucc 2393, Int.ofNat 1348, Int.ofNat 2484, Int.ofNat 2022, Int.ofNat 516,
    Int.negSucc 20, Int.negSucc 124, Int.negSucc 199, Int.negSucc 85, Int.negSucc 38, Int.negSucc 20, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p3 : List (List Int) := [
  [
    Int.negSucc 117837879450, Int.ofNat 224694621398, Int.negSucc 176272034417, Int.ofNat 70705435796, Int.ofNat 71404982508, Int.negSucc 187549270694, Int.ofNat 222479341187, Int.negSucc 174471010444,
    Int.ofNat 90654981771, Int.negSucc 22723787743, Int.negSucc 8491373482, Int.ofNat 12439528221, Int.negSucc 6978913235, Int.ofNat 2432768042, Int.negSucc 572376426, Int.ofNat 90776748,
    Int.negSucc 4369766, Int.negSucc 371980, Int.negSucc 1311975, Int.negSucc 774124, Int.ofNat 174697, Int.ofNat 947082, Int.ofNat 118949, Int.negSucc 183873,
    Int.negSucc 547721, Int.negSucc 100528, Int.ofNat 553095, Int.negSucc 67848, Int.negSucc 92394, Int.negSucc 151465, Int.negSucc 83124, Int.ofNat 420532,
    Int.negSucc 61572, Int.negSucc 367842, Int.ofNat 102312, Int.ofNat 178044, Int.negSucc 8787, Int.negSucc 49367, Int.negSucc 38702, Int.ofNat 11676,
    Int.ofNat 33892, Int.ofNat 2103, Int.negSucc 13525, Int.negSucc 16295, Int.negSucc 20061, Int.negSucc 293, Int.ofNat 29733, Int.ofNat 25566,
    Int.negSucc 6227, Int.negSucc 18729, Int.negSucc 7469, Int.ofNat 389, Int.ofNat 1756, Int.ofNat 2729, Int.ofNat 1495, Int.ofNat 32,
    Int.negSucc 37, Int.negSucc 172, Int.negSucc 190, Int.negSucc 40, Int.negSucc 37, Int.negSucc 10, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62962052984, Int.ofNat 131389468308, Int.negSucc 143175043801, Int.ofNat 145693187255, Int.negSucc 117460469852, Int.ofNat 51180384562, Int.ofNat 30796133584, Int.negSucc 89763176257,
    Int.ofNat 102694338360, Int.negSucc 78379565319, Int.ofNat 43269284877, Int.negSucc 17415449545, Int.ofNat 5002675764, Int.negSucc 986462723, Int.ofNat 118894064, Int.ofNat 322259,
    Int.negSucc 907015, Int.negSucc 1727098, Int.negSucc 811922, Int.ofNat 108129, Int.ofNat 729311, Int.ofNat 536294, Int.negSucc 408724, Int.negSucc 291691,
    Int.negSucc 313175, Int.ofNat 343809, Int.ofNat 312905, Int.negSucc 294412, Int.negSucc 13735, Int.negSucc 117914, Int.ofNat 125913, Int.ofNat 292509,
    Int.negSucc 320666, Int.negSucc 172980, Int.ofNat 244434, Int.ofNat 69791, Int.negSucc 60056, Int.negSucc 36050, Int.negSucc 21165, Int.ofNat 28770,
    Int.ofNat 28171, Int.negSucc 14072, Int.negSucc 17576, Int.negSucc 13336, Int.negSucc 15514, Int.ofNat 11698, Int.ofNat 36367, Int.ofNat 13383,
    Int.negSucc 18055, Int.negSucc 15709, Int.negSucc 2230, Int.ofNat 1284, Int.ofNat 2408, Int.ofNat 2631, Int.ofNat 624, Int.negSucc 109,
    Int.negSucc 57, Int.negSucc 242, Int.negSucc 115, Int.negSucc 28, Int.negSucc 33, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18275894531, Int.negSucc 19925436545, Int.negSucc 36393547355, Int.ofNat 128368817981, Int.negSucc 212246756406, Int.ofNat 227725795090, Int.negSucc 156459470839, Int.ofNat 43799791731,
    Int.ofNat 43375744039, Int.negSucc 72454866450, Int.ofNat 57592157873, Int.negSucc 30624050051, Int.ofNat 11561587209, Int.negSucc 3122721582, Int.ofNat 597428320, Int.negSucc 71820553,
    Int.ofNat 1681547, Int.negSucc 1499634, Int.ofNat 440722, Int.ofNat 672696, Int.ofNat 661641, Int.negSucc 191083, Int.negSucc 586380, Int.negSucc 75718,
    Int.negSucc 116, Int.ofNat 449919, Int.negSucc 68973, Int.negSucc 269736, Int.ofNat 86259, Int.negSucc 76809, Int.ofNat 241201, Int.ofNat 32914,
    Int.negSucc 381238, Int.ofNat 105364, Int.ofNat 224858, Int.negSucc 64477, Int.negSucc 44312, Int.negSucc 16171, Int.negSucc 11982, Int.ofNat 42497,
    Int.ofNat 11558, Int.negSucc 27009, Int.negSucc 13540, Int.negSucc 12496, Int.negSucc 7399, Int.ofNat 26404, Int.ofNat 33385, Int.negSucc 3472,
    Int.negSucc 23571, Int.negSucc 9037, Int.ofNat 1557, Int.ofNat 1407, Int.ofNat 2903, Int.ofNat 2106, Int.negSucc 164, Int.negSucc 72,
    Int.negSucc 89, Int.negSucc 280, Int.negSucc 30, Int.negSucc 32, Int.negSucc 25, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 156917505630, Int.negSucc 295844096306, Int.ofNat 220519832602, Int.negSucc 65087762795, Int.negSucc 130147971017, Int.ofNat 269634046819, Int.negSucc 283611106643, Int.ofNat 189246643803,
    Int.negSucc 66616013411, Int.negSucc 14488111984, Int.ofNat 38170782019, Int.negSucc 28555472992, Int.ofNat 13268453507, Int.negSucc 4204478476, Int.ofNat 926580783, Int.negSucc 138132443,
    Int.ofNat 7570397, Int.ofNat 488765, Int.ofNat 1399741, Int.ofNat 471893, Int.ofNat 20192, Int.negSucc 716334, Int.negSucc 236882, Int.ofNat 199549,
    Int.ofNat 154121, Int.ofNat 271623, Int.negSucc 333653, Int.negSucc 70695, Int.ofNat 119884, Int.negSucc 18704, Int.ofNat 211142, Int.negSucc 223487,
    Int.negSucc 203585, Int.ofNat 294495, Int.ofNat 56704, Int.negSucc 115531, Int.ofNat 5482, Int.negSucc 22110, Int.ofNat 8312, Int.ofNat 46836,
    Int.negSucc 15108, Int.negSucc 30570, Int.negSucc 6741, Int.negSucc 9516, Int.ofNat 4380, Int.ofNat 36490, Int.ofNat 21611, Int.negSucc 20490,
    Int.negSucc 21314, Int.negSucc 440, Int.ofNat 2331, Int.ofNat 1399, Int.ofNat 3485, Int.ofNat 884, Int.negSucc 572, Int.ofNat 140,
    Int.negSucc 250, Int.negSucc 220, Int.ofNat 36, Int.negSucc 57, Int.negSucc 1, Int.ofNat 13, Int.negSucc 9, Int.ofNat 5,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 93853861681, Int.negSucc 189094978219, Int.ofNat 183105109985, Int.negSucc 148721423105, Int.ofNat 75945351415, Int.ofNat 17823540493, Int.negSucc 94788985726, Int.ofNat 124445854506,
    Int.negSucc 106149197809, Int.ofNat 65007824552, Int.negSucc 28388231964, Int.ofNat 8085175341, Int.negSucc 1006850442, Int.negSucc 224773034, Int.ofNat 139639362, Int.negSucc 37193067,
    Int.ofNat 3859291, Int.ofNat 1507341, Int.ofNat 815401, Int.negSucc 224000, Int.negSucc 411500, Int.negSucc 528278, Int.ofNat 272354, Int.ofNat 193146,
    Int.ofNat 111842, Int.ofNat 3067, Int.negSucc 335804, Int.ofNat 168511, Int.ofNat 59964, Int.ofNat 8184, Int.ofNat 59978, Int.negSucc 289047,
    Int.ofNat 83247, Int.ofNat 257220, Int.negSucc 113338, Int.negSucc 66166, Int.ofNat 26771, Int.negSucc 25277, Int.ofNat 35956, Int.ofNat 26923,
    Int.negSucc 41770, Int.negSucc 18334, Int.ofNat 3272, Int.negSucc 11738, Int.ofNat 19890, Int.ofNat 42944, Int.negSucc 2917, Int.negSucc 31158,
    Int.negSucc 8499, Int.ofNat 3795, Int.ofNat 592, Int.ofNat 3286, Int.ofNat 2684, Int.negSucc 592, Int.negSucc 86, Int.ofNat 20,
    Int.negSucc 394, Int.negSucc 12, Int.negSucc 13, Int.negSucc 50, Int.ofNat 26, Int.negSucc 5, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11355697392, Int.negSucc 33892138192, Int.ofNat 68927453138, Int.negSucc 120004627699, Int.ofNat 156975688573, Int.negSucc 145684857030, Int.ofNat 83010973687, Int.negSucc 4328603542,
    Int.negSucc 47912373182, Int.ofNat 58392205361, Int.negSucc 41809038398, Int.ofNat 20792406838, Int.negSucc 7407615039, Int.ofNat 1886604948, Int.negSucc 338073439, Int.ofNat 36026955,
    Int.ofNat 166030, Int.ofNat 1145210, Int.negSucc 195087, Int.negSucc 558766, Int.negSucc 362201, Int.negSucc 44300, Int.ofNat 442124, Int.negSucc 10320,
    Int.ofNat 48693, Int.negSucc 173727, Int.negSucc 126436, Int.ofNat 265138, Int.negSucc 78385, Int.ofNat 21367, Int.negSucc 57814, Int.negSucc 169072,
    Int.ofNat 255410, Int.ofNat 69152, Int.negSucc 176644, Int.ofNat 30881, Int.ofNat 13022, Int.negSucc 26342, Int.ofNat 56396, Int.negSucc 8570,
    Int.negSucc 48941, Int.ofNat 4111, Int.negSucc 3731, Int.negSucc 3026, Int.ofNat 42834, Int.ofNat 24337, Int.negSucc 27827, Int.negSucc 23148,
    Int.ofNat 2014, Int.ofNat 2843, Int.ofNat 1389, Int.ofNat 3903, Int.ofNat 803, Int.negSucc 811, Int.ofNat 196, Int.negSucc 251,
    Int.negSucc 268, Int.ofNat 64, Int.negSucc 63, Int.negSucc 6, Int.ofNat 21, Int.negSucc 13, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98606193550, Int.ofNat 182817262907, Int.negSucc 125736839493, Int.ofNat 13729885315, Int.ofNat 119535178570, Int.negSucc 204548189276, Int.ofNat 196689219265, Int.negSucc 116605918906,
    Int.ofNat 26243316700, Int.ofNat 26581866445, Int.negSucc 36161168636, Int.ofNat 23926533359, Int.negSucc 10458636390, Int.ofNat 3180953592, Int.negSucc 678437100, Int.ofNat 97387833,
    Int.negSucc 4932394, Int.negSucc 116486, Int.negSucc 964403, Int.negSucc 393950, Int.negSucc 12091, Int.ofNat 334121, Int.ofNat 256690, Int.negSucc 173235,
    Int.ofNat 5579, Int.negSucc 200470, Int.ofNat 125168, Int.ofNat 149534, Int.negSucc 169954, Int.ofNat 71091, Int.negSucc 123979, Int.ofNat 15463,
    Int.ofNat 257146, Int.negSucc 143691, Int.negSucc 92875, Int.ofNat 95070, Int.negSucc 51739, Int.ofNat 12080, Int.ofNat 59722, Int.negSucc 53187,
    Int.negSucc 33631, Int.ofNat 14445, Int.negSucc 3142, Int.ofNat 18874, Int.ofNat 40834, Int.negSucc 3445, Int.negSucc 35706, Int.negSucc 10149,
    Int.ofNat 8189, Int.ofNat 1132, Int.ofNat 1902, Int.ofNat 3686, Int.negSucc 776, Int.negSucc 688, Int.ofNat 419, Int.negSucc 465,
    Int.negSucc 128, Int.ofNat 104, Int.negSucc 96, Int.ofNat 25, Int.ofNat 11, Int.negSucc 14, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 112103736613, Int.ofNat 220728425239, Int.negSucc 196748659630, Int.ofNat 130607919461, Int.negSucc 26825001210, Int.negSucc 75399295750, Int.ofNat 131069775983, Int.negSucc 125405173520,
    Int.ofNat 81015252193, Int.negSucc 33752377309, Int.ofNat 5296810110, Int.ofNat 3869196460, Int.negSucc 3487527378, Int.ofNat 1453026015, Int.negSucc 378993391, Int.ofNat 67490733,
    Int.negSucc 5741255, Int.negSucc 1105155, Int.negSucc 787433, Int.ofNat 165700, Int.ofNat 277968, Int.ofNat 318571, Int.negSucc 71017, Int.negSucc 182192,
    Int.ofNat 167, Int.negSucc 81004, Int.ofNat 219087, Int.negSucc 70989, Int.negSucc 97261, Int.ofNat 70171, Int.negSucc 113160, Int.ofNat 183361,
    Int.ofNat 66861, Int.negSucc 209231, Int.ofNat 55662, Int.ofNat 37633, Int.negSucc 57713, Int.ofNat 69503, Int.ofNat 3559, Int.negSucc 78753,
    Int.ofNat 4877, Int.ofNat 24185, Int.negSucc 6779, Int.ofNat 33821, Int.ofNat 31070, Int.negSucc 35054, Int.negSucc 29913, Int.ofNat 9932,
    Int.ofNat 4631, Int.negSucc 1336, Int.ofNat 5452, Int.ofNat 783, Int.negSucc 1879, Int.ofNat 712, Int.negSucc 224, Int.negSucc 496,
    Int.ofNat 219, Int.negSucc 84, Int.negSucc 40, Int.ofNat 55, Int.negSucc 26, Int.ofNat 5, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p4 : List (List Int) := [
  [
    Int.ofNat 5264993003, Int.negSucc 1754589054, Int.negSucc 27057885064, Int.ofNat 71964099979, Int.negSucc 109273088947, Int.ofNat 109240841327, Int.negSucc 65985050268, Int.ofNat 6048362547,
    Int.ofNat 35906176675, Int.negSucc 45672953788, Int.ofNat 33481421326, Int.negSucc 17009545396, Int.ofNat 6205925771, Int.negSucc 1625822518, Int.ofNat 301271860, Int.negSucc 34647005,
    Int.ofNat 474477, Int.negSucc 572674, Int.ofNat 42968, Int.ofNat 467231, Int.ofNat 127934, Int.ofNat 55678, Int.negSucc 223942, Int.negSucc 50448,
    Int.ofNat 40094, Int.ofNat 19872, Int.ofNat 111390, Int.negSucc 158952, Int.ofNat 23054, Int.ofNat 26889, Int.negSucc 8461, Int.ofNat 164079,
    Int.negSucc 117065, Int.negSucc 107589, Int.ofNat 113123, Int.negSucc 26296, Int.negSucc 12612, Int.ofNat 65538, Int.negSucc 64314, Int.negSucc 47546,
    Int.ofNat 47092, Int.negSucc 2569, Int.ofNat 6316, Int.ofNat 53853, Int.negSucc 14074, Int.negSucc 48681, Int.ofNat 1251, Int.ofNat 11645,
    Int.negSucc 2634, Int.ofNat 4034, Int.ofNat 3649, Int.negSucc 2245, Int.negSucc 51, Int.ofNat 456, Int.negSucc 743, Int.ofNat 58,
    Int.ofNat 86, Int.negSucc 138, Int.ofNat 64, Int.ofNat 0, Int.negSucc 17, Int.ofNat 14, Int.negSucc 5, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 36465785607, Int.negSucc 66104176566, Int.ofNat 40016341597, Int.ofNat 9646057927, Int.negSucc 67293026501, Int.ofNat 102305925024, Int.negSucc 95610087177, Int.ofNat 57072482536,
    Int.negSucc 14631936496, Int.negSucc 10333792878, Int.ofNat 15400452084, Int.negSucc 10339806996, Int.ofNat 4522980864, Int.negSucc 1368252079, Int.ofNat 289740092, Int.negSucc 41145568,
    Int.ofNat 1756616, Int.ofNat 23606, Int.ofNat 441022, Int.ofNat 321855, Int.negSucc 94965, Int.negSucc 61951, Int.negSucc 204999, Int.ofNat 93877,
    Int.ofNat 28397, Int.ofNat 19546, Int.ofNat 16847, Int.negSucc 132381, Int.ofNat 106194, Int.ofNat 3797, Int.ofNat 33341, Int.ofNat 63622,
    Int.negSucc 181697, Int.ofNat 36074, Int.ofNat 100858, Int.negSucc 89685, Int.ofNat 45471, Int.ofNat 27323, Int.negSucc 98959, Int.ofNat 14114,
    Int.ofNat 38830, Int.negSucc 7533, Int.ofNat 41151, Int.ofNat 15362, Int.negSucc 47141, Int.negSucc 19731, Int.ofNat 13182, Int.ofNat 4046,
    Int.ofNat 242, Int.ofNat 4094, Int.ofNat 341, Int.negSucc 1528, Int.ofNat 305, Int.negSucc 55, Int.negSucc 437, Int.ofNat 116,
    Int.negSucc 3, Int.negSucc 62, Int.ofNat 51, Int.negSucc 14, Int.negSucc 3, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 89190272553, Int.negSucc 174076843183, Int.ofNat 150292208971, Int.negSucc 91458921569, Int.ofNat 6261389762, Int.ofNat 69439461596, Int.negSucc 101325251644, Int.ofNat 85010234156,
    Int.negSucc 45087624493, Int.ofNat 10579160419, Int.ofNat 5621986571, Int.negSucc 7471224752, Int.ofNat 4221689295, Int.negSucc 1502891101, Int.ofNat 359972348, Int.negSucc 59417165,
    Int.ofNat 4817297, Int.ofNat 670766, Int.ofNat 545480, Int.negSucc 80695, Int.negSucc 227182, Int.negSucc 99106, Int.negSucc 73034, Int.ofNat 184959,
    Int.negSucc 61315, Int.ofNat 35381, Int.negSucc 57151, Int.negSucc 35977, Int.ofNat 144716, Int.negSucc 63957, Int.ofNat 63228, Int.negSucc 62117,
    Int.negSucc 117312, Int.ofNat 160852, Int.negSucc 34037, Int.negSucc 58665, Int.ofNat 101258, Int.negSucc 72102, Int.negSucc 72985, Int.ofNat 68740,
    Int.ofNat 26860, Int.ofNat 1683, Int.ofNat 25853, Int.negSucc 17139, Int.negSucc 41525, Int.negSucc 111, Int.ofNat 17641, Int.negSucc 683,
    Int.negSucc 429, Int.ofNat 4765, Int.negSucc 1733, Int.negSucc 1474, Int.ofNat 1176, Int.negSucc 589, Int.negSucc 331, Int.ofNat 329,
    Int.negSucc 153, Int.negSucc 2, Int.ofNat 56, Int.negSucc 38, Int.ofNat 13, Int.ofNat 0, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4181864998, Int.ofNat 2614858653, Int.ofNat 16124882500, Int.negSucc 45182768576, Int.ofNat 69400516317, Int.negSucc 69838345036, Int.ofNat 42690084912, Int.negSucc 4721831339,
    Int.negSucc 22064061460, Int.ofNat 28533599035, Int.negSucc 21033909112, Int.ofNat 10716362872, Int.negSucc 3913919077, Int.ofNat 1024036513, Int.negSucc 189119750, Int.ofNat 21680361,
    Int.negSucc 90441, Int.ofNat 217639, Int.negSucc 10543, Int.negSucc 348522, Int.negSucc 35549, Int.negSucc 5897, Int.ofNat 67127, Int.ofNat 79702,
    Int.negSucc 107620, Int.ofNat 57701, Int.negSucc 61970, Int.ofNat 87033, Int.ofNat 33231, Int.negSucc 64790, Int.ofNat 31958, Int.negSucc 112747,
    Int.ofNat 62397, Int.ofNat 78132, Int.negSucc 98775, Int.ofNat 60892, Int.ofNat 12416, Int.negSucc 128018, Int.ofNat 34865, Int.ofNat 94959,
    Int.negSucc 22782, Int.negSucc 2284, Int.ofNat 29728, Int.negSucc 47417, Int.negSucc 31761, Int.ofNat 32767, Int.ofNat 6012, Int.negSucc 10520,
    Int.ofNat 9282, Int.ofNat 734, Int.negSucc 5110, Int.ofNat 2507, Int.ofNat 47, Int.negSucc 1414, Int.ofNat 793, Int.negSucc 85,
    Int.negSucc 236, Int.ofNat 207, Int.negSucc 70, Int.negSucc 10, Int.ofNat 28, Int.negSucc 18, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 31550274012, Int.ofNat 60339363600, Int.negSucc 47671407897, Int.ofNat 19681829149, Int.ofNat 17532793928, Int.negSucc 46654015901, Int.ofNat 53491547913, Int.negSucc 39148203092,
    Int.ofNat 17237326944, Int.negSucc 1105403700, Int.negSucc 4978904347, Int.ofNat 4463223672, Int.negSucc 2234759176, Int.ofNat 742029483, Int.negSucc 169255293, Int.ofNat 26350699,
    Int.negSucc 1712332, Int.negSucc 270748, Int.negSucc 129885, Int.negSucc 190914, Int.ofNat 162976, Int.negSucc 31284, Int.ofNat 70465, Int.negSucc 13895,
    Int.negSucc 60600, Int.ofNat 85547, Int.negSucc 37487, Int.ofNat 56984, Int.negSucc 29993, Int.negSucc 53032, Int.ofNat 8065, Int.negSucc 18554,
    Int.ofNat 65212, Int.negSucc 7048, Int.negSucc 33734, Int.ofNat 44385, Int.negSucc 83011, Int.negSucc 46785, Int.ofNat 131099, Int.ofNat 10307,
    Int.negSucc 52604, Int.ofNat 53466, Int.negSucc 24966, Int.negSucc 64954, Int.ofNat 33554, Int.ofNat 20137, Int.negSucc 17530, Int.ofNat 8777,
    Int.ofNat 4493, Int.negSucc 7119, Int.ofNat 2289, Int.ofNat 955, Int.negSucc 1989, Int.ofNat 775, Int.ofNat 121, Int.negSucc 385,
    Int.ofNat 234, Int.negSucc 34, Int.negSucc 45, Int.ofNat 42, Int.negSucc 17, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17136800126, Int.ofNat 32692793135, Int.negSucc 25957041570, Int.ofNat 11856060725, Int.ofNat 6131940022, Int.negSucc 19476971552, Int.ofNat 21849166771, Int.negSucc 14598396616,
    Int.ofNat 4656858447, Int.ofNat 1894444156, Int.negSucc 3641088904, Int.ofNat 2630058131, Int.negSucc 1211627406, Int.ofNat 383483383, Int.negSucc 84587305, Int.ofNat 12870589,
    Int.negSucc 913239, Int.negSucc 54253, Int.negSucc 135100, Int.negSucc 83708, Int.ofNat 154455, Int.negSucc 104579, Int.ofNat 163250, Int.negSucc 97622,
    Int.ofNat 25651, Int.ofNat 65469, Int.negSucc 113209, Int.ofNat 106638, Int.negSucc 100934, Int.negSucc 11589, Int.ofNat 70372, Int.negSucc 60136,
    Int.ofNat 79370, Int.negSucc 27242, Int.negSucc 42966, Int.ofNat 13828, Int.negSucc 82237, Int.ofNat 80466, Int.ofNat 85103, Int.negSucc 71009,
    Int.ofNat 22904, Int.ofNat 10378, Int.negSucc 71566, Int.ofNat 12844, Int.ofNat 31526, Int.negSucc 12428, Int.ofNat 3000, Int.ofNat 5529,
    Int.negSucc 5153, Int.ofNat 937, Int.ofNat 844, Int.negSucc 1424, Int.ofNat 427, Int.ofNat 89, Int.negSucc 244, Int.ofNat 145,
    Int.negSucc 18, Int.negSucc 25, Int.ofNat 23, Int.negSucc 9, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 47912672519, Int.ofNat 94716428999, Int.negSucc 85496751586, Int.ofNat 58841423679, Int.negSucc 16784022955, Int.negSucc 24211899848, Int.ofNat 46031453369, Int.negSucc 43590481351,
    Int.ofNat 26691613102, Int.negSucc 9508489104, Int.negSucc 86669438, Int.ofNat 2509780322, Int.negSucc 1728808045, Int.ofNat 673073271, Int.negSucc 170437596, Int.ofNat 29659873,
    Int.negSucc 2925156, Int.negSucc 254171, Int.negSucc 320263, Int.ofNat 223840, Int.ofNat 65694, Int.ofNat 25901, Int.ofNat 105821, Int.negSucc 209286,
    Int.ofNat 175943, Int.negSucc 132803, Int.ofNat 28331, Int.ofNat 67281, Int.negSucc 169512, Int.ofNat 163526, Int.negSucc 63757, Int.ofNat 595,
    Int.ofNat 91946, Int.negSucc 138987, Int.ofNat 19675, Int.negSucc 8999, Int.negSucc 7920, Int.ofNat 119717, Int.negSucc 21990, Int.negSucc 41501,
    Int.ofNat 18919, Int.negSucc 33551, Int.negSucc 17581, Int.ofNat 21249, Int.ofNat 10992, Int.negSucc 1668, Int.negSucc 3691, Int.ofNat 2311,
    Int.ofNat 1197, Int.negSucc 2799, Int.ofNat 676, Int.ofNat 619, Int.negSucc 964, Int.ofNat 381, Int.ofNat 116, Int.negSucc 232,
    Int.ofNat 141, Int.negSucc 25, Int.negSucc 27, Int.ofNat 29, Int.negSucc 14, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 48145805434, Int.negSucc 89933585073, Int.ofNat 63954534368, Int.negSucc 12080090456, Int.negSucc 49766954636, Int.ofNat 88605008980, Int.negSucc 83863921890, Int.ofNat 46238620855,
    Int.negSucc 5306476498, Int.negSucc 17095595710, Int.ofNat 19372900795, Int.negSucc 12213213204, Int.ofNat 5229192469, Int.negSucc 1576150839, Int.ofNat 334405335, Int.negSucc 47893082,
    Int.ofNat 2792331, Int.ofNat 195972, Int.ofNat 178960, Int.ofNat 307973, Int.negSucc 203187, Int.ofNat 109704, Int.negSucc 168406, Int.ofNat 27711,
    Int.ofNat 88461, Int.negSucc 157505, Int.ofNat 176183, Int.negSucc 153738, Int.ofNat 55294, Int.ofNat 96805, Int.negSucc 125754, Int.ofNat 118986,
    Int.negSucc 92799, Int.negSucc 83219, Int.ofNat 86956, Int.negSucc 20671, Int.ofNat 61155, Int.ofNat 58189, Int.negSucc 73683, Int.negSucc 28643,
    Int.ofNat 30827, Int.negSucc 26046, Int.negSucc 23383, Int.ofNat 43902, Int.ofNat 8576, Int.negSucc 28323, Int.ofNat 11299, Int.ofNat 8572,
    Int.negSucc 11687, Int.ofNat 2724, Int.ofNat 3277, Int.negSucc 3623, Int.ofNat 1007, Int.ofNat 769, Int.negSucc 930, Int.ofNat 386,
    Int.ofNat 56, Int.negSucc 171, Int.ofNat 108, Int.negSucc 26, Int.negSucc 11, Int.ofNat 15, Int.negSucc 8, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p5 : List (List Int) := [
  [
    Int.ofNat 28559349452, Int.negSucc 57608878577, Int.ofNat 55813667649, Int.negSucc 45325731772, Int.ofNat 23776807599, Int.ofNat 2910952021, Int.negSucc 23803240896, Int.ofNat 31170999711,
    Int.negSucc 25869970906, Int.ofNat 15151555442, Int.negSucc 6105997996, Int.ofNat 1405549014, Int.ofNat 29225626, Int.negSucc 150690289, Int.ofNat 57390825, Int.negSucc 12972992,
    Int.ofNat 1670039, Int.ofNat 229295, Int.ofNat 198685, Int.negSucc 107253, Int.negSucc 121338, Int.ofNat 38598, Int.negSucc 122777, Int.ofNat 163489,
    Int.negSucc 106034, Int.ofNat 44130, Int.ofNat 41840, Int.negSucc 89282, Int.ofNat 147856, Int.negSucc 81560, Int.negSucc 26646, Int.ofNat 35008,
    Int.negSucc 130966, Int.ofNat 60752, Int.ofNat 82367, Int.negSucc 32650, Int.ofNat 72167, Int.negSucc 18183, Int.negSucc 109364, Int.ofNat 64850,
    Int.ofNat 13199, Int.negSucc 86210, Int.ofNat 63094, Int.ofNat 39588, Int.negSucc 61513, Int.ofNat 15402, Int.ofNat 24081, Int.negSucc 24081,
    Int.ofNat 3417, Int.ofNat 8550, Int.negSucc 7577, Int.ofNat 1443, Int.ofNat 2112, Int.negSucc 2064, Int.ofNat 680, Int.ofNat 270,
    Int.negSucc 435, Int.ofNat 230, Int.negSucc 32, Int.negSucc 45, Int.ofNat 42, Int.negSucc 19, Int.ofNat 4, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 11858731865, Int.ofNat 22061486535, Int.negSucc 14933252568, Int.ofNat 41952839, Int.ofNat 18517252475, Int.negSucc 31141275538, Int.ofNat 31002127841, Int.negSucc 20168529354,
    Int.ofNat 6972589867, Int.ofNat 1540968980, Int.negSucc 3964687777, Int.ofNat 2941335238, Int.negSucc 1359197666, Int.ofNat 429463786, Int.negSucc 94389972, Int.ofNat 13974750,
    Int.negSucc 827838, Int.negSucc 84796, Int.negSucc 46624, Int.negSucc 113415, Int.ofNat 30956, Int.negSucc 5117, Int.ofNat 6486, Int.ofNat 61514,
    Int.negSucc 58712, Int.ofNat 79755, Int.negSucc 20068, Int.negSucc 17215, Int.ofNat 59723, Int.negSucc 129360, Int.ofNat 29090, Int.negSucc 2634,
    Int.negSucc 67509, Int.ofNat 167640, Int.negSucc 25069, Int.negSucc 30701, Int.ofNat 81777, Int.negSucc 142516, Int.ofNat 20795, Int.ofNat 87652,
    Int.negSucc 124925, Int.ofNat 43852, Int.ofNat 83916, Int.negSucc 83755, Int.ofNat 4992, Int.ofNat 43916, Int.negSucc 32171, Int.negSucc 813,
    Int.ofNat 15035, Int.negSucc 10088, Int.ofNat 408, Int.ofNat 3807, Int.negSucc 2824, Int.ofNat 570, Int.ofNat 626, Int.negSucc 647,
    Int.ofNat 259, Int.ofNat 17, Int.negSucc 90, Int.ofNat 60, Int.negSucc 19, Int.negSucc 0, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6041817258, Int.ofNat 10680421789, Int.negSucc 6008978855, Int.negSucc 1591570771, Int.ofNat 8840593545, Int.negSucc 11249351688, Int.ofNat 7406317826, Int.negSucc 511102098,
    Int.negSucc 4722009625, Int.ofNat 6049131971, Int.negSucc 4514005880, Int.ofNat 2340873055, Int.negSucc 872961253, Int.ofNat 233502995, Int.negSucc 44215166, Int.ofNat 5351508,
    Int.negSucc 58841, Int.negSucc 34684, Int.negSucc 9182, Int.negSucc 102120, Int.ofNat 49176, Int.ofNat 11205, Int.ofNat 31722, Int.ofNat 61819,
    Int.negSucc 81259, Int.ofNat 94701, Int.negSucc 116446, Int.ofNat 35147, Int.negSucc 11140, Int.negSucc 115566, Int.ofNat 148580, Int.negSucc 102384,
    Int.ofNat 93694, Int.ofNat 101928, Int.negSucc 153780, Int.ofNat 108511, Int.negSucc 72752, Int.negSucc 80566, Int.ofNat 141246, Int.negSucc 98044,
    Int.negSucc 13912, Int.ofNat 114473, Int.negSucc 75821, Int.negSucc 16975, Int.ofNat 56405, Int.negSucc 30904, Int.negSucc 7416, Int.ofNat 19192,
    Int.negSucc 10293, Int.negSucc 1168, Int.ofNat 5017, Int.negSucc 3092, Int.ofNat 310, Int.ofNat 920, Int.negSucc 775, Int.ofNat 252,
    Int.ofNat 67, Int.negSucc 126, Int.ofNat 73, Int.negSucc 18, Int.negSucc 5, Int.ofNat 8, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 42265163527, Int.ofNat 82503857803, Int.negSucc 70907702763, Int.ofNat 41915382263, Int.negSucc 78375626, Int.negSucc 36464740309, Int.ofNat 50788612015, Int.negSucc 41338455046,
    Int.ofNat 20899383122, Int.negSucc 3914663838, Int.negSucc 3624374970, Int.ofNat 4091137843, Int.negSucc 2228008259, Int.ofNat 781096070, Int.negSucc 185505194, Int.ofNat 30282347,
    Int.negSucc 2482824, Int.negSucc 339505, Int.negSucc 101607, Int.negSucc 41331, Int.ofNat 222330, Int.negSucc 76138, Int.ofNat 121286, Int.negSucc 140219,
    Int.ofNat 9050, Int.ofNat 8851, Int.negSucc 118386, Int.ofNat 144761, Int.negSucc 168576, Int.ofNat 117691, Int.ofNat 31553, Int.negSucc 65642,
    Int.ofNat 194107, Int.negSucc 156998, Int.ofNat 7155, Int.ofNat 50551, Int.negSucc 138097, Int.ofNat 111259, Int.negSucc 14263, Int.negSucc 66488,
    Int.ofNat 98224, Int.negSucc 34269, Int.negSucc 33263, Int.ofNat 45472, Int.negSucc 18776, Int.negSucc 7900, Int.ofNat 14406, Int.negSucc 8421,
    Int.ofNat 305, Int.ofNat 3454, Int.negSucc 3014, Int.ofNat 1020, Int.ofNat 443, Int.negSucc 776, Int.ofNat 456, Int.negSucc 75,
    Int.negSucc 102, Int.ofNat 107, Int.negSucc 52, Int.ofNat 8, Int.ofNat 8, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31114824083, Int.negSucc 56963563454, Int.ofNat 36470961351, Int.ofNat 2657607340, Int.negSucc 47097558584, Int.ofNat 71876622136, Int.negSucc 63083349706, Int.ofNat 31025233043,
    Int.ofNat 837173578, Int.negSucc 16635970752, Int.ofNat 16641670915, Int.negSucc 9987179968, Int.ofNat 4139980789, Int.negSucc 1215523223, Int.ofNat 251849726, Int.negSucc 34794755,
    Int.ofNat 1664136, Int.ofNat 193417, Int.ofNat 101237, Int.ofNat 224748, Int.negSucc 62203, Int.negSucc 73116, Int.negSucc 11642, Int.negSucc 132543,
    Int.ofNat 139651, Int.negSucc 147042, Int.ofNat 107804, Int.negSucc 44492, Int.negSucc 22743, Int.ofNat 156794, Int.negSucc 113636, Int.ofNat 125086,
    Int.negSucc 50307, Int.negSucc 103774, Int.ofNat 96530, Int.negSucc 84573, Int.ofNat 21666, Int.ofNat 49441, Int.negSucc 57326, Int.ofNat 31936,
    Int.ofNat 12492, Int.negSucc 17180, Int.ofNat 2910, Int.negSucc 4168, Int.ofNat 9981, Int.negSucc 4175, Int.negSucc 7975, Int.ofNat 10137,
    Int.negSucc 2762, Int.negSucc 4031, Int.ofNat 4677, Int.negSucc 1540, Int.negSucc 1031, Int.ofNat 1479, Int.negSucc 706, Int.negSucc 41,
    Int.ofNat 298, Int.negSucc 217, Int.ofNat 68, Int.ofNat 15, Int.negSucc 32, Int.ofNat 21, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39709582753, Int.negSucc 79991539015, Int.ofNat 76903725189, Int.negSucc 61055698295, Int.ofNat 29848410006, Int.ofNat 7319446963, Int.negSucc 34883112865, Int.ofNat 43018412250,
    Int.negSucc 34212874704, Int.ofNat 19080437675, Int.negSucc 7074330309, Int.ofNat 1233463845, Int.ofNat 311286721, Int.negSucc 284446056, Int.ofNat 94618013, Int.negSucc 19876523,
    Int.ofNat 2329123, Int.ofNat 451242, Int.ofNat 79971, Int.negSucc 66285, Int.negSucc 219934, Int.ofNat 29949, Int.negSucc 73978, Int.ofNat 97597,
    Int.negSucc 30115, Int.negSucc 8462, Int.ofNat 52159, Int.negSucc 50316, Int.ofNat 118991, Int.negSucc 32909, Int.negSucc 656, Int.ofNat 8006,
    Int.negSucc 90490, Int.ofNat 30695, Int.ofNat 15287, Int.negSucc 25647, Int.ofNat 16812, Int.ofNat 19824, Int.negSucc 30213, Int.ofNat 9236,
    Int.ofNat 44284, Int.negSucc 50783, Int.negSucc 9626, Int.ofNat 53533, Int.negSucc 31378, Int.negSucc 16351, Int.ofNat 31351, Int.negSucc 12322,
    Int.negSucc 8457, Int.ofNat 12280, Int.negSucc 4697, Int.negSucc 2197, Int.ofNat 3650, Int.negSucc 1800, Int.negSucc 89, Int.ofNat 746,
    Int.negSucc 537, Int.ofNat 158, Int.ofNat 50, Int.negSucc 87, Int.ofNat 52, Int.negSucc 17, Int.ofNat 0, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 45989755058, Int.ofNat 87913029170, Int.negSucc 68648907448, Int.ofNat 25423060194, Int.ofNat 32137402818, Int.negSucc 76588011052, Int.ofNat 85689056669, Int.negSucc 61656881254,
    Int.ofNat 26377188712, Int.negSucc 892240068, Int.negSucc 8410421393, Int.ofNat 7302824918, Int.negSucc 3619614587, Int.ofNat 1197004794, Int.negSucc 272334965, Int.ofNat 42167440,
    Int.negSucc 2913372, Int.negSucc 333107, Int.negSucc 289295, Int.negSucc 76622, Int.ofNat 58162, Int.ofNat 61408, Int.ofNat 38735, Int.negSucc 27644,
    Int.ofNat 12021, Int.ofNat 5716, Int.ofNat 38440, Int.ofNat 33636, Int.negSucc 15895, Int.negSucc 2232, Int.negSucc 62561, Int.ofNat 16863,
    Int.negSucc 24684, Int.ofNat 16659, Int.ofNat 38769, Int.negSucc 82962, Int.ofNat 80438, Int.negSucc 9986, Int.negSucc 68172, Int.ofNat 118950,
    Int.negSucc 68450, Int.negSucc 59219, Int.ofNat 118104, Int.negSucc 49144, Int.negSucc 48276, Int.ofNat 66916, Int.negSucc 18854, Int.negSucc 23447,
    Int.ofNat 25874, Int.negSucc 6706, Int.negSucc 7040, Int.ofNat 7850, Int.negSucc 2697, Int.negSucc 1141, Int.ofNat 1845, Int.negSucc 945,
    Int.ofNat 67, Int.ofNat 258, Int.negSucc 213, Int.ofNat 83, Int.negSucc 3, Int.negSucc 19, Int.ofNat 15, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9335341093, Int.ofNat 21219705426, Int.negSucc 29080536162, Int.ofNat 40188788318, Int.negSucc 47420759414, Int.ofNat 42916458365, Int.negSucc 26149044069, Int.ofNat 5623325468,
    Int.ofNat 8457608224, Int.negSucc 12274171272, Int.ofNat 9202340859, Int.negSucc 4662976010, Int.ofNat 1671764249, Int.negSucc 424336975, Int.ofNat 75154271, Int.negSucc 7931128,
    Int.negSucc 146526, Int.negSucc 210527, Int.ofNat 22360, Int.ofNat 192181, Int.negSucc 52996, Int.ofNat 138142, Int.negSucc 149554, Int.ofNat 107188,
    Int.negSucc 21016, Int.ofNat 6653, Int.ofNat 91452, Int.negSucc 148244, Int.ofNat 109175, Int.negSucc 127486, Int.ofNat 37296, Int.ofNat 52402,
    Int.negSucc 111818, Int.ofNat 149115, Int.negSucc 127961, Int.ofNat 33817, Int.ofNat 106131, Int.negSucc 173528, Int.ofNat 140696, Int.negSucc 8627,
    Int.negSucc 146243, Int.ofNat 169760, Int.negSucc 33722, Int.negSucc 105217, Int.ofNat 108324, Int.negSucc 15729, Int.negSucc 51692, Int.ofNat 45894,
    Int.negSucc 6692, Int.negSucc 17037, Int.ofNat 15165, Int.negSucc 3581, Int.negSucc 3616, Int.ofNat 4044, Int.negSucc 1622, Int.negSucc 249,
    Int.ofNat 746, Int.negSucc 482, Int.ofNat 132, Int.ofNat 42, Int.negSucc 70, Int.ofNat 42, Int.negSucc 14, Int.ofNat 1,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p6 : List (List Int) := [
  [
    Int.ofNat 31726612793, Int.negSucc 62926555393, Int.ofNat 57187414572, Int.negSucc 39238077907, Int.ofNat 9434129124, Int.ofNat 21320289057, Int.negSucc 39398825893, Int.ofNat 39296936890,
    Int.negSucc 26748767822, Int.ofNat 12292859838, Int.negSucc 2949532684, Int.negSucc 537651884, Int.ofNat 841104289, Int.negSucc 389486386, Int.ofNat 106825243, Int.negSucc 19804741,
    Int.ofNat 2076177, Int.ofNat 72881, Int.ofNat 409473, Int.negSucc 253980, Int.ofNat 112722, Int.negSucc 98664, Int.negSucc 9859, Int.ofNat 175901,
    Int.negSucc 214142, Int.ofNat 241297, Int.negSucc 253402, Int.ofNat 113369, Int.negSucc 7796, Int.negSucc 121958, Int.ofNat 226248, Int.negSucc 235854,
    Int.ofNat 156686, Int.negSucc 22762, Int.negSucc 120808, Int.ofNat 235067, Int.negSucc 209289, Int.ofNat 61997, Int.ofNat 115186, Int.negSucc 224232,
    Int.ofNat 165474, Int.ofNat 29606, Int.negSucc 172673, Int.ofNat 131345, Int.ofNat 10574, Int.negSucc 90758, Int.ofNat 62666, Int.ofNat 1916,
    Int.negSucc 32468, Int.ofNat 22680, Int.negSucc 2177, Int.negSucc 7894, Int.ofNat 6660, Int.negSucc 1917, Int.negSucc 998, Int.ofNat 1418,
    Int.negSucc 738, Int.ofNat 110, Int.ofNat 138, Int.negSucc 136, Int.ofNat 67, Int.negSucc 16, Int.negSucc 3, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5897787304, Int.ofNat 10757099462, Int.negSucc 5496180084, Int.negSucc 6873712425, Int.ofNat 23933222847, Int.negSucc 37459162867, Int.ofNat 39902146971, Int.negSucc 30903119188,
    Int.ofNat 17017849069, Int.negSucc 5674720579, Int.ofNat 9085048, Int.ofNat 1275980089, Int.negSucc 835794869, Int.ofNat 308600585, Int.negSucc 74924746, Int.ofNat 12448319,
    Int.negSucc 1008758, Int.ofNat 70585, Int.negSucc 106085, Int.negSucc 153091, Int.ofNat 275750, Int.negSucc 308820, Int.ofNat 381452, Int.negSucc 349919,
    Int.ofNat 202365, Int.negSucc 84026, Int.negSucc 112436, Int.ofNat 260225, Int.negSucc 321947, Int.ofNat 298287, Int.negSucc 176382, Int.negSucc 12000,
    Int.ofNat 193710, Int.negSucc 276141, Int.ofNat 260156, Int.negSucc 114683, Int.negSucc 98386, Int.ofNat 241583, Int.negSucc 238221, Int.ofNat 84806,
    Int.ofNat 125235, Int.negSucc 221471, Int.ofNat 118603, Int.ofNat 60023, Int.negSucc 133121, Int.ofNat 69505, Int.ofNat 23000, Int.negSucc 54330,
    Int.ofNat 28748, Int.ofNat 4217, Int.negSucc 15676, Int.ofNat 9692, Int.negSucc 913, Int.negSucc 2972, Int.ofNat 2527, Int.negSucc 860,
    Int.negSucc 184, Int.ofNat 406, Int.negSucc 250, Int.ofNat 73, Int.ofNat 12, Int.negSucc 27, Int.ofNat 17, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 15005837597, Int.ofNat 30372245549, Int.negSucc 30594156783, Int.ofNat 28761635927, Int.negSucc 23486693368, Int.ofNat 15298556587, Int.negSucc 6635466117, Int.ofNat 269496490,
    Int.ofNat 2535005120, Int.negSucc 2529576303, Int.ofNat 1421289637, Int.negSucc 488001034, Int.ofNat 76522921, Int.ofNat 12457766, Int.negSucc 9672763, Int.ofNat 3034796,
    Int.negSucc 850965, Int.ofNat 313438, Int.negSucc 468214, Int.ofNat 495588, Int.negSucc 353983, Int.ofNat 232831, Int.negSucc 87687, Int.negSucc 147470,
    Int.ofNat 292003, Int.negSucc 392224, Int.ofNat 408884, Int.negSucc 302285, Int.ofNat 118516, Int.ofNat 92710, Int.negSucc 267220, Int.ofNat 355788,
    Int.negSucc 288727, Int.ofNat 120960, Int.ofNat 86645, Int.negSucc 258694, Int.ofNat 288995, Int.negSucc 159282, Int.negSucc 50750, Int.ofNat 216074,
    Int.negSucc 224330, Int.ofNat 63612, Int.ofNat 119665, Int.negSucc 161297, Int.ofNat 59789, Int.ofNat 51384, Int.negSucc 75371, Int.ofNat 30900,
    Int.ofNat 14049, Int.negSucc 24980, Int.ofNat 12471, Int.ofNat 1125, Int.negSucc 5802, Int.ofNat 3936, Int.negSucc 870, Int.negSucc 704,
    Int.ofNat 827, Int.negSucc 412, Int.ofNat 67, Int.ofNat 66, Int.negSucc 70, Int.ofNat 37, Int.negSucc 11, Int.ofNat 0,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8298198176, Int.negSucc 16867386473, Int.ofNat 16439618495, Int.negSucc 12769291211, Int.ofNat 4695941994, Int.ofNat 5639864547, Int.negSucc 13766651723, Int.ofNat 16248140357,
    Int.negSucc 13257293829, Int.ofNat 7903450543, Int.negSucc 3378066446, Int.ofNat 937080306, Int.negSucc 105232803, Int.negSucc 32646398, Int.ofNat 18535769, Int.negSucc 5058656,
    Int.ofNat 965430, Int.negSucc 182209, Int.ofNat 172636, Int.ofNat 24632, Int.negSucc 266093, Int.ofNat 359055, Int.negSucc 461852, Int.ofNat 475510,
    Int.negSucc 367907, Int.ofNat 202676, Int.ofNat 12984, Int.negSucc 225350, Int.ofNat 370195, Int.negSucc 387760, Int.ofNat 297461, Int.negSucc 98049,
    Int.negSucc 130780, Int.ofNat 283697, Int.negSucc 316689, Int.ofNat 206753, Int.ofNat 1531, Int.negSucc 192793, Int.ofNat 258328, Int.negSucc 166118,
    Int.negSucc 25220, Int.ofNat 174397, Int.negSucc 164508, Int.ofNat 29825, Int.ofNat 84959, Int.negSucc 90739, Int.ofNat 25264, Int.ofNat 28003,
    Int.negSucc 33975, Int.ofNat 12938, Int.ofNat 4943, Int.negSucc 9016, Int.ofNat 4870, Int.negSucc 343, Int.negSucc 1460, Int.ofNat 1230,
    Int.negSucc 471, Int.negSucc 15, Int.ofNat 149, Int.negSucc 111, Int.ofNat 46, Int.negSucc 7, Int.negSucc 4, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5039591296, Int.negSucc 9695782232, Int.ofNat 8757910970, Int.negSucc 8043907135, Int.ofNat 8628554723, Int.negSucc 10704284358, Int.ofNat 12832046107, Int.negSucc 13011918172,
    Int.ofNat 10587560997, Int.negSucc 6769260227, Int.ofNat 3345688401, Int.negSucc 1251312216, Int.ofNat 343953546, Int.negSucc 66717361, Int.ofNat 8230943, Int.negSucc 420028,
    Int.ofNat 276000, Int.negSucc 448694, Int.ofNat 461130, Int.negSucc 522554, Int.ofNat 477347, Int.negSucc 345866, Int.ofNat 189172, Int.ofNat 21870,
    Int.negSucc 222422, Int.ofNat 372675, Int.negSucc 429874, Int.ofNat 388187, Int.negSucc 229437, Int.ofNat 14983, Int.ofNat 190819, Int.negSucc 331922,
    Int.ofNat 336497, Int.negSucc 210924, Int.ofNat 11354, Int.ofNat 180277, Int.negSucc 273994, Int.ofNat 218656, Int.negSucc 51460, Int.negSucc 126221,
    Int.ofNat 204755, Int.negSucc 134308, Int.negSucc 18123, Int.ofNat 117999, Int.negSucc 97834, Int.ofNat 12297, Int.ofNat 45874, Int.negSucc 43586,
    Int.ofNat 11681, Int.ofNat 11042, Int.negSucc 13476, Int.ofNat 5714, Int.ofNat 882, Int.negSucc 2761, Int.ofNat 1779, Int.negSucc 428,
    Int.negSucc 240, Int.ofNat 312, Int.negSucc 167, Int.ofNat 41, Int.ofNat 12, Int.negSucc 19, Int.ofNat 11, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7638132699, Int.ofNat 15165673349, Int.negSucc 14505512985, Int.ofNat 12795430288, Int.negSucc 10142808684, Int.ofNat 7298750775, Int.negSucc 4982130398, Int.ofNat 3379374573,
    Int.negSucc 2277118496, Int.ofNat 1449124677, Int.negSucc 821761114, Int.ofNat 397295722, Int.negSucc 157405142, Int.ofNat 48666144, Int.negSucc 11297537, Int.ofNat 2257588,
    Int.negSucc 668837, Int.ofNat 330813, Int.negSucc 217945, Int.ofNat 73625, Int.ofNat 130225, Int.negSucc 277723, Int.ofNat 393207, Int.negSucc 441815,
    Int.ofNat 403664, Int.negSucc 274269, Int.ofNat 92743, Int.ofNat 110802, Int.negSucc 283400, Int.ofNat 357563, Int.negSucc 324821, Int.ofNat 183683,
    Int.ofNat 17942, Int.negSucc 196074, Int.ofNat 280294, Int.negSucc 239543, Int.ofNat 92228, Int.ofNat 86812, Int.negSucc 199734, Int.ofNat 188396,
    Int.negSucc 67114, Int.negSucc 77525, Int.ofNat 140121, Int.negSucc 87849, Int.negSucc 10721, Int.ofNat 64902, Int.negSucc 50119, Int.ofNat 7181,
    Int.ofNat 19070, Int.negSucc 18517, Int.ofNat 6233, Int.ofNat 2754, Int.negSucc 4560, Int.ofNat 2510, Int.negSucc 336, Int.negSucc 583,
    Int.ofNat 561, Int.negSucc 257, Int.ofNat 35, Int.ofNat 44, Int.negSucc 43, Int.ofNat 23, Int.negSucc 7, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1192608782, Int.negSucc 2799591793, Int.ofNat 3896999217, Int.negSucc 4974691800, Int.ofNat 4753566987, Int.negSucc 2424850575, Int.negSucc 1228154585, Int.ofNat 4238087371,
    Int.negSucc 5150402925, Int.ofNat 4120696085, Int.negSucc 2384643872, Int.ofNat 1014530868, Int.negSucc 313195967, Int.ofNat 68177712, Int.negSucc 9864488, Int.ofNat 665835,
    Int.negSucc 98666, Int.ofNat 334428, Int.negSucc 371081, Int.ofNat 417875, Int.negSucc 432667, Int.ofNat 356060, Int.negSucc 233081, Int.ofNat 77963,
    Int.ofNat 99820, Int.negSucc 254612, Int.ofNat 340594, Int.negSucc 352413, Int.ofNat 264363, Int.negSucc 104346, Int.negSucc 75584, Int.ofNat 224990,
    Int.negSucc 285900, Int.ofNat 233690, Int.negSucc 93820, Int.negSucc 70805, Int.ofNat 189401, Int.negSucc 205478, Int.ofNat 115300, Int.ofNat 23833,
    Int.negSucc 128673, Int.ofNat 137422, Int.negSucc 55345, Int.negSucc 43008, Int.ofNat 80720, Int.negSucc 48305, Int.negSucc 3977, Int.ofNat 29298,
    Int.negSucc 22271, Int.ofNat 4457, Int.ofNat 6103, Int.negSucc 6634, Int.ofNat 2855, Int.ofNat 188, Int.negSucc 1139, Int.ofNat 831,
    Int.negSucc 292, Int.negSucc 21, Int.ofNat 100, Int.negSucc 73, Int.ofNat 31, Int.negSucc 6, Int.negSucc 2, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4058463832, Int.negSucc 7670656625, Int.ofNat 6273549342, Int.negSucc 4271284847, Int.ofNat 2874733823, Int.negSucc 3224209427, Int.ofNat 4997540173, Int.negSucc 6528101013,
    Int.ofNat 6432825332, Int.negSucc 4793296819, Int.ofNat 2720678160, Int.negSucc 1173312017, Int.ofNat 380015488, Int.negSucc 90869577, Int.ofNat 15691616, Int.negSucc 1971157,
    Int.ofNat 440329, Int.negSucc 340785, Int.ofNat 223170, Int.negSucc 115194, Int.negSucc 14871, Int.ofNat 151977, Int.negSucc 262454, Int.ofNat 322117,
    Int.negSucc 333012, Int.ofNat 265862, Int.negSucc 145106, Int.negSucc 5363, Int.ofNat 155439, Int.negSucc 251748, Int.ofNat 270206, Int.negSucc 201286,
    Int.ofNat 67766, Int.ofNat 82307, Int.negSucc 185668, Int.ofNat 203116, Int.negSucc 132284, Int.ofNat 7714, Int.ofNat 104483, Int.negSucc 146267,
    Int.ofNat 101384, Int.negSucc 5485, Int.negSucc 73490, Int.ofNat 84253, Int.negSucc 35194, Int.negSucc 19869, Int.ofNat 38632, Int.negSucc 22840,
    Int.negSucc 125, Int.ofNat 10714, Int.negSucc 8548, Int.ofNat 2412, Int.ofNat 1385, Int.negSucc 1959, Int.ofNat 1050, Int.negSucc 174,
    Int.negSucc 192, Int.ofNat 201, Int.negSucc 101, Int.ofNat 24, Int.ofNat 7, Int.negSucc 11, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p7 : List (List Int) := [
  [
    Int.negSucc 2204542654, Int.ofNat 4474818748, Int.negSucc 4659516780, Int.ofNat 4860281571, Int.negSucc 4820209767, Int.ofNat 4262695345, Int.negSucc 3158501863, Int.ofNat 1827500418,
    Int.negSucc 721254359, Int.ofNat 96205549, Int.ofNat 102373079, Int.negSucc 89521257, Int.ofNat 38273963, Int.negSucc 10139737, Int.ofNat 1713220, Int.negSucc 132743,
    Int.ofNat 37959, Int.negSucc 173141, Int.ofNat 240992, Int.negSucc 285841, Int.ofNat 311330, Int.negSucc 288564, Int.ofNat 216756, Int.negSucc 118740,
    Int.negSucc 4732, Int.ofNat 127569, Int.negSucc 214950, Int.ofNat 255264, Int.negSucc 227652, Int.ofNat 139213, Int.negSucc 15373, Int.negSucc 105841,
    Int.ofNat 184829, Int.negSucc 191344, Int.ofNat 123974, Int.negSucc 15831, Int.negSucc 87372, Int.ofNat 139347, Int.negSucc 117728, Int.ofNat 40625,
    Int.ofNat 44660, Int.negSucc 88626, Int.ofNat 69854, Int.negSucc 12120, Int.negSucc 35201, Int.ofNat 41873, Int.negSucc 18169, Int.negSucc 6382,
    Int.ofNat 14441, Int.negSucc 9050, Int.ofNat 1155, Int.ofNat 2728, Int.negSucc 2614, Int.ofNat 1084, Int.ofNat 41, Int.negSucc 388,
    Int.ofNat 293, Int.negSucc 114, Int.ofNat 6, Int.ofNat 26, Int.negSucc 22, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 454027692, Int.ofNat 741999628, Int.negSucc 233113873, Int.negSucc 455845808, Int.ofNat 822620150, Int.negSucc 402130493, Int.negSucc 671621396, Int.ofNat 1692903791,
    Int.negSucc 2034042980, Int.ofNat 1657939013, Int.negSucc 988548717, Int.ofNat 438765159, Int.negSucc 144223197, Int.ofNat 34638533, Int.negSucc 6028709, Int.ofNat 832018,
    Int.negSucc 274135, Int.ofNat 251977, Int.negSucc 190851, Int.ofNat 123355, Int.negSucc 41880, Int.negSucc 51775, Int.ofNat 138483, Int.negSucc 196594,
    Int.ofNat 227146, Int.negSucc 208067, Int.ofNat 146870, Int.negSucc 55465, Int.negSucc 49285, Int.ofNat 134659, Int.negSucc 178590, Int.ofNat 165022,
    Int.negSucc 100136, Int.ofNat 4421, Int.ofNat 82943, Int.negSucc 128214, Int.ofNat 116718, Int.negSucc 55629, Int.negSucc 21956, Int.ofNat 75926,
    Int.negSucc 81149, Int.ofNat 41324, Int.ofNat 13066, Int.negSucc 44513, Int.ofNat 37744, Int.negSucc 9460, Int.negSucc 12744, Int.ofNat 16326,
    Int.negSucc 7843, Int.negSucc 798, Int.ofNat 3949, Int.negSucc 2873, Int.ofNat 832, Int.ofNat 346, Int.negSucc 550, Int.ofNat 323,
    Int.negSucc 88, Int.negSucc 24, Int.ofNat 42, Int.negSucc 26, Int.ofNat 10, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 523346550, Int.negSucc 1035665387, Int.ofNat 1011084809, Int.negSucc 1001138611, Int.ofNat 1034871216, Int.negSucc 1091899612, Int.ofNat 1088559205, Int.negSucc 948404678,
    Int.ofNat 685438962, Int.negSucc 397461959, Int.ofNat 180013756, Int.negSucc 61985999, Int.ofNat 15803444, Int.negSucc 2937015, Int.ofNat 405610, Int.negSucc 57247,
    Int.negSucc 3089, Int.ofNat 69090, Int.negSucc 126721, Int.ofNat 169911, Int.negSucc 196066, Int.ofNat 199483, Int.negSucc 170528, Int.ofNat 118774,
    Int.negSucc 46114, Int.negSucc 34796, Int.ofNat 104803, Int.negSucc 151362, Int.ofNat 159329, Int.negSucc 126655, Int.ofNat 60957, Int.ofNat 17801,
    Int.negSucc 85162, Int.ofNat 118251, Int.negSucc 105267, Int.ofNat 54941, Int.ofNat 10759, Int.negSucc 62866, Int.ofNat 78486, Int.negSucc 54504,
    Int.ofNat 8366, Int.ofNat 32008, Int.negSucc 44473, Int.ofNat 27335, Int.ofNat 413, Int.negSucc 17016, Int.ofNat 15845, Int.negSucc 5562,
    Int.negSucc 2692, Int.ofNat 4749, Int.negSucc 2842, Int.ofNat 492, Int.ofNat 635, Int.negSucc 680, Int.ofNat 335, Int.negSucc 55,
    Int.negSucc 55, Int.ofNat 59, Int.negSucc 31, Int.ofNat 9, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 255364161, Int.ofNat 504210765, Int.negSucc 485080923, Int.ofNat 454160098, Int.negSucc 410732256, Int.ofNat 351478889, Int.negSucc 274805033, Int.ofNat 188215507,
    Int.negSucc 108287778, Int.ofNat 50293708, Int.negSucc 18106204, Int.ofNat 4816048, Int.negSucc 845318, Int.ofNat 113, Int.ofNat 133038, Int.negSucc 155489,
    Int.ofNat 164840, Int.negSucc 164432, Int.ofNat 142966, Int.negSucc 111732, Int.ofNat 63023, Int.negSucc 9145, Int.negSucc 49186, Int.ofNat 97048,
    Int.negSucc 129925, Int.ofNat 138163, Int.negSucc 117641, Int.ofNat 74985, Int.negSucc 14109, Int.negSucc 44744, Int.ofNat 89818, Int.negSucc 105104,
    Int.ofNat 87791, Int.negSucc 43677, Int.negSucc 10864, Int.ofNat 53986, Int.negSucc 71110, Int.ofNat 56238, Int.negSucc 19889, Int.negSucc 18482,
    Int.ofNat 39760, Int.negSucc 35898, Int.ofNat 13908, Int.ofNat 8979, Int.negSucc 18468, Int.ofNat 13290, Int.negSucc 2661, Int.negSucc 4257,
    Int.ofNat 5037, Int.negSucc 2517, Int.ofNat 92, Int.ofNat 883, Int.negSucc 762, Int.ofNat 323, Int.negSucc 16, Int.negSucc 86,
    Int.ofNat 73, Int.negSucc 34, Int.ofNat 7, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 59756889, Int.negSucc 116711807, Int.ofNat 108512959, Int.negSucc 95527275, Int.ofNat 78720873, Int.negSucc 59534921, Int.ofNat 40137780, Int.negSucc 23255208,
    Int.ofNat 11089853, Int.negSucc 4120336, Int.ofNat 1077230, Int.negSucc 110543, Int.negSucc 94398, Int.ofNat 110236, Int.negSucc 87775, Int.ofNat 60311,
    Int.negSucc 25742, Int.negSucc 10599, Int.ofNat 48788, Int.negSucc 81432, Int.ofNat 107157, Int.negSucc 119621, Int.ofNat 116435, Int.negSucc 96740,
    Int.ofNat 61664, Int.negSucc 17229, Int.negSucc 29397, Int.ofNat 67493, Int.negSucc 89458, Int.ofNat 88119, Int.negSucc 65069, Int.ofNat 25732,
    Int.ofNat 17147, Int.negSucc 50174, Int.ofNat 62593, Int.negSucc 51237, Int.ofNat 22827, Int.ofNat 10070, Int.negSucc 32429, Int.ofNat 35990,
    Int.negSucc 22124, Int.ofNat 1089, Int.ofNat 14373, Int.negSucc 17029, Int.ofNat 9349, Int.ofNat 278, Int.negSucc 5259, Int.ofNat 4798,
    Int.negSucc 1949, Int.negSucc 324, Int.ofNat 1062, Int.negSucc 786, Int.ofNat 285, Int.ofNat 26, Int.negSucc 113, Int.ofNat 84,
    Int.negSucc 35, Int.ofNat 5, Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 9167248, Int.ofNat 17719908, Int.negSucc 15970011, Int.ofNat 13320963, Int.negSucc 10156104, Int.ofNat 6926307, Int.negSucc 4103309, Int.ofNat 2024421,
    Int.negSucc 786825, Int.ofNat 218401, Int.negSucc 34904, Int.ofNat 6956, Int.negSucc 19381, Int.ofNat 42363, Int.negSucc 60652, Int.ofNat 81107,
    Int.negSucc 91158, Int.ofNat 100675, Int.negSucc 95484, Int.ofNat 86689, Int.negSucc 63847, Int.ofNat 36693, Int.negSucc 3312, Int.negSucc 30060,
    Int.ofNat 56334, Int.negSucc 75025, Int.ofNat 75494, Int.negSucc 64585, Int.ofNat 37152, Int.negSucc 5323, Int.negSucc 26529, Int.ofNat 48249,
    Int.negSucc 53606, Int.ofNat 43051, Int.negSucc 19231, Int.negSucc 6815, Int.ofNat 26696, Int.negSucc 32528, Int.ofNat 24278, Int.negSucc 7620,
    Int.negSucc 8230, Int.ofNat 15838, Int.negSucc 13321, Int.ofNat 4930, Int.ofNat 2705, Int.negSucc 5562, Int.ofNat 4104, Int.negSucc 1235,
    Int.negSucc 701, Int.ofNat 1154, Int.negSucc 748, Int.ofNat 223, Int.ofNat 70, Int.negSucc 134, Int.ofNat 90, Int.negSucc 35,
    Int.ofNat 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1081239, Int.negSucc 2070000, Int.ofNat 1822391, Int.negSucc 1457159, Int.ofNat 1054839, Int.negSucc 677204, Int.ofNat 389064, Int.negSucc 204930,
    Int.ofNat 116901, Int.negSucc 85822, Int.ofNat 79755, Int.negSucc 80822, Int.ofNat 77946, Int.negSucc 76180, Int.ofNat 64940, Int.negSucc 56432,
    Int.ofNat 36389, Int.negSucc 20985, Int.negSucc 4231, Int.ofNat 22596, Int.negSucc 44466, Int.ofNat 57619, Int.negSucc 65373, Int.ofNat 64491,
    Int.negSucc 52044, Int.ofNat 35102, Int.negSucc 8691, Int.negSucc 13717, Int.ofNat 35422, Int.negSucc 44994, Int.ofNat 44538, Int.negSucc 32432,
    Int.ofNat 12548, Int.ofNat 7524, Int.negSucc 23315, Int.ofNat 28097, Int.negSucc 22948, Int.ofNat 10029, Int.ofNat 3696, Int.negSucc 12675,
    Int.ofNat 13811, Int.negSucc 8449, Int.ofNat 930, Int.ofNat 4236, Int.negSucc 5175, Int.ofNat 3101, Int.negSucc 492, Int.negSucc 987,
    Int.ofNat 1151, Int.negSucc 655, Int.ofNat 145, Int.ofNat 111, Int.negSucc 148, Int.ofNat 91, Int.negSucc 32, Int.ofNat 0,
    Int.ofNat 9, Int.negSucc 7, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 130683, Int.ofNat 251201, Int.negSucc 223320, Int.ofNat 184182, Int.negSucc 142833, Int.ofNat 106296, Int.negSucc 79980, Int.ofNat 62265,
    Int.negSucc 51945, Int.ofNat 42350, Int.negSucc 34179, Int.ofNat 22474, Int.negSucc 11742, Int.negSucc 2739, Int.ofNat 14906, Int.negSucc 29488,
    Int.ofNat 39898, Int.negSucc 50046, Int.ofNat 54288, Int.negSucc 55061, Int.ofNat 49597, Int.negSucc 38765, Int.ofNat 24138, Int.negSucc 5563,
    Int.negSucc 11448, Int.ofNat 27515, Int.negSucc 36235, Int.ofNat 38929, Int.negSucc 32735, Int.ofNat 20404, Int.negSucc 4707, Int.negSucc 10742,
    Int.ofNat 20887, Int.negSucc 24216, Int.ofNat 19476, Int.negSucc 9642, Int.negSucc 1592, Int.ofNat 9841, Int.negSucc 12493, Int.ofNat 9606,
    Int.negSucc 3630, Int.negSucc 1989, Int.ofNat 4739, Int.negSucc 4242, Int.ofNat 1975, Int.ofNat 163, Int.negSucc 1146, Int.ofNat 1058,
    Int.negSucc 523, Int.ofNat 61, Int.ofNat 143, Int.negSucc 152, Int.ofNat 87, Int.negSucc 27, Int.negSucc 3, Int.ofNat 10,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p8 : List (List Int) := [
  [
    Int.ofNat 4331, Int.negSucc 10274, Int.ofNat 4070, Int.negSucc 1765, Int.negSucc 6151, Int.ofNat 9572, Int.negSucc 16301, Int.ofNat 19940,
    Int.negSucc 25074, Int.ofNat 29774, Int.negSucc 33152, Int.ofNat 38641, Int.negSucc 38923, Int.ofNat 43647, Int.negSucc 39302, Int.ofNat 41134,
    Int.negSucc 31445, Int.ofNat 28558, Int.negSucc 14714, Int.ofNat 6979, Int.ofNat 7183, Int.negSucc 16981, Int.ofNat 25694, Int.negSucc 32246,
    Int.ofNat 30743, Int.negSucc 29367, Int.ofNat 18037, Int.negSucc 9266, Int.negSucc 4504, Int.ofNat 13438, Int.negSucc 19553, Int.ofNat 20409,
    Int.negSucc 15110, Int.ofNat 7824, Int.ofNat 1609, Int.negSucc 7844, Int.ofNat 10858, Int.negSucc 9182, Int.ofNat 4832, Int.ofNat 162,
    Int.negSucc 3537, Int.ofNat 4336, Int.negSucc 3005, Int.ofNat 915, Int.ofNat 646, Int.negSucc 1165, Int.ofNat 893, Int.negSucc 369,
    Int.negSucc 18, Int.ofNat 165, Int.negSucc 148, Int.ofNat 77, Int.negSucc 20, Int.negSucc 6, Int.ofNat 12, Int.negSucc 8,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 19730, Int.negSucc 37672, Int.ofNat 39763, Int.negSucc 38222, Int.ofNat 40139, Int.negSucc 38421, Int.ofNat 39483, Int.negSucc 37186,
    Int.ofNat 36704, Int.negSucc 33454, Int.ofNat 30673, Int.negSucc 26126, Int.ofNat 20492, Int.negSucc 14646, Int.ofNat 6351, Int.ofNat 100,
    Int.negSucc 9620, Int.ofNat 15122, Int.negSucc 23095, Int.ofNat 25527, Int.negSucc 28660, Int.ofNat 26358, Int.negSucc 22704, Int.ofNat 15958,
    Int.negSucc 6989, Int.negSucc 1043, Int.ofNat 10083, Int.negSucc 14531, Int.ofNat 17660, Int.negSucc 15493, Int.ofNat 11128, Int.negSucc 4559,
    Int.negSucc 2256, Int.ofNat 6909, Int.negSucc 9261, Int.ofNat 8016, Int.negSucc 4879, Int.ofNat 763, Int.ofNat 2406, Int.negSucc 3813,
    Int.ofNat 3328, Int.negSucc 1732, Int.ofNat 65, Int.ofNat 916, Int.negSucc 1061, Int.ofNat 684, Int.negSucc 216, Int.negSucc 83,
    Int.ofNat 173, Int.negSucc 135, Int.ofNat 64, Int.negSucc 13, Int.negSucc 9, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5678, Int.ofNat 12127, Int.negSucc 10740, Int.ofNat 10696, Int.negSucc 8819, Int.ofNat 7709, Int.negSucc 5465, Int.ofNat 3069,
    Int.negSucc 652, Int.negSucc 3095, Int.ofNat 5345, Int.negSucc 10175, Int.ofNat 11712, Int.negSucc 16824, Int.ofNat 16928, Int.negSucc 20965,
    Int.ofNat 18963, Int.negSucc 20336, Int.ofNat 16037, Int.negSucc 13715, Int.ofNat 7922, Int.negSucc 2429, Int.negSucc 2884, Int.ofNat 9016,
    Int.negSucc 11373, Int.ofNat 14636, Int.negSucc 12634, Int.ofNat 11056, Int.negSucc 5929, Int.ofNat 1205, Int.ofNat 3373, Int.negSucc 6846,
    Int.ofNat 7548, Int.negSucc 6911, Int.ofNat 4020, Int.negSucc 1044, Int.negSucc 1755, Int.ofNat 3151, Int.negSucc 3171, Int.ofNat 2088,
    Int.negSucc 644, Int.negSucc 494, Int.ofNat 978, Int.negSucc 867, Int.ofNat 464, Int.negSucc 81, Int.negSucc 128, Int.ofNat 167,
    Int.negSucc 116, Int.ofNat 49, Int.negSucc 5, Int.negSucc 11, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8395, Int.ofNat 15076, Int.negSucc 17056, Int.ofNat 15731, Int.negSucc 17747, Int.ofNat 16848, Int.negSucc 18537, Int.ofNat 18013,
    Int.negSucc 18876, Int.ofNat 18589, Int.negSucc 18042, Int.ofNat 17767, Int.negSucc 15299, Int.ofNat 14765, Int.negSucc 10215, Int.ofNat 9209,
    Int.negSucc 3105, Int.ofNat 1628, Int.ofNat 4620, Int.negSucc 6201, Int.ofNat 10550, Int.negSucc 11519, Int.ofNat 12174, Int.negSucc 11803,
    Int.ofNat 8483, Int.negSucc 6663, Int.ofNat 1323, Int.ofNat 963, Int.negSucc 4996, Int.ofNat 6081, Int.negSucc 6494, Int.ofNat 5474,
    Int.negSucc 2962, Int.ofNat 906, Int.ofNat 1561, Int.negSucc 2526, Int.ofNat 2846, Int.negSucc 2054, Int.ofNat 949, Int.ofNat 126,
    Int.negSucc 757, Int.ofNat 877, Int.negSucc 629, Int.ofNat 262, Int.ofNat 22, Int.negSucc 150, Int.ofNat 150, Int.negSucc 93,
    Int.ofNat 34, Int.ofNat 1, Int.negSucc 13, Int.ofNat 12, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6510, Int.negSucc 12560, Int.ofNat 12843, Int.negSucc 12152, Int.ofNat 12237, Int.negSucc 11209, Int.ofNat 11014, Int.negSucc 9515,
    Int.ofNat 8920, Int.negSucc 6858, Int.ofNat 5767, Int.negSucc 3180, Int.ofNat 1608, Int.ofNat 1227, Int.negSucc 3057, Int.ofNat 5578,
    Int.negSucc 7191, Int.ofNat 8638, Int.negSucc 9402, Int.ofNat 9132, Int.negSucc 8551, Int.ofNat 6495, Int.negSucc 4619, Int.ofNat 1608,
    Int.ofNat 730, Int.negSucc 3178, Int.ofNat 4674, Int.negSucc 5244, Int.ofNat 5009, Int.negSucc 3638, Int.ofNat 2055, Int.negSucc 108,
    Int.negSucc 1345, Int.ofNat 2235, Int.negSucc 2378, Int.ofNat 1840, Int.negSucc 987, Int.ofNat 83, Int.ofNat 538, Int.negSucc 781,
    Int.ofNat 678, Int.negSucc 393, Int.ofNat 99, Int.ofNat 89, Int.negSucc 151, Int.ofNat 125, Int.negSucc 68, Int.ofNat 20,
    Int.ofNat 6, Int.negSucc 13, Int.ofNat 11, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1190, Int.negSucc 1567, Int.ofNat 2572, Int.negSucc 2057, Int.ofNat 3126, Int.negSucc 3001, Int.ofNat 3972, Int.negSucc 4301,
    Int.ofNat 4963, Int.negSucc 5758, Int.ofNat 5859, Int.negSucc 7028, Int.ofNat 6326, Int.negSucc 7635, Int.ofNat 5992, Int.negSucc 7070,
    Int.ofNat 4597, Int.negSucc 5024, Int.ofNat 2189, Int.negSucc 1706, Int.negSucc 695, Int.ofNat 1951, Int.negSucc 3083, Int.ofNat 4491,
    Int.negSucc 3945, Int.ofNat 4683, Int.negSucc 2868, Int.ofNat 2519, Int.negSucc 551, Int.negSucc 447, Int.ofNat 1452, Int.negSucc 2129,
    Int.ofNat 1855, Int.negSucc 1684, Int.ofNat 776, Int.negSucc 208, Int.negSucc 418, Int.ofNat 643, Int.negSucc 648, Int.ofNat 445,
    Int.negSucc 192, Int.negSucc 14, Int.ofNat 121, Int.negSucc 135, Int.ofNat 96, Int.negSucc 46, Int.ofNat 8, Int.ofNat 9,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3790, Int.ofNat 6806, Int.negSucc 7594, Int.ofNat 6870, Int.negSucc 7589, Int.ofNat 6919, Int.negSucc 7437, Int.ofNat 6805,
    Int.negSucc 6949, Int.ofNat 6332, Int.negSucc 5914, Int.ofNat 5304, Int.negSucc 4195, Int.ofNat 3614, Int.negSucc 1846, Int.ofNat 1362,
    Int.ofNat 784, Int.negSucc 1069, Int.ofNat 3043, Int.negSucc 3038, Int.ofNat 4177, Int.negSucc 3859, Int.ofNat 3723, Int.negSucc 3187,
    Int.ofNat 1907, Int.negSucc 1359, Int.negSucc 295, Int.ofNat 622, Int.negSucc 1679, Int.ofNat 1640, Int.negSucc 1637, Int.ofNat 1285,
    Int.negSucc 604, Int.ofNat 212, Int.ofNat 369, Int.negSucc 498, Int.ofNat 590, Int.negSucc 427, Int.ofNat 239, Int.negSucc 44,
    Int.negSucc 78, Int.ofNat 124, Int.negSucc 109, Int.ofNat 68, Int.negSucc 26, Int.negSucc 0, Int.ofNat 11, Int.negSucc 12,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1482, Int.negSucc 2946, Int.ofNat 2895, Int.negSucc 2770, Int.ofNat 2671, Int.negSucc 2393, Int.ofNat 2257, Int.negSucc 1780,
    Int.ofNat 1614, Int.negSucc 913, Int.ofNat 731, Int.ofNat 165, Int.negSucc 329, Int.ofNat 1310, Int.negSucc 1403, Int.ofNat 2262,
    Int.negSucc 2215, Int.ofNat 2697, Int.negSucc 2464, Int.ofNat 2373, Int.negSucc 1969, Int.ofNat 1319, Int.negSucc 853, Int.negSucc 63,
    Int.ofNat 412, Int.negSucc 1127, Int.ofNat 1202, Int.negSucc 1367, Int.ofNat 1148, Int.negSucc 803, Int.ofNat 451, Int.ofNat 18,
    Int.negSucc 259, Int.ofNat 478, Int.negSucc 472, Int.ofNat 395, Int.negSucc 234, Int.ofNat 77, Int.ofNat 42, Int.negSucc 102,
    Int.ofNat 107, Int.negSucc 80, Int.ofNat 42, Int.negSucc 11, Int.negSucc 6, Int.ofNat 11, Int.negSucc 10, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc6_p9 : List (List Int) := [
  [
    Int.ofNat 928, Int.negSucc 1422, Int.ofNat 1896, Int.negSucc 1547, Int.ofNat 2002, Int.negSucc 1779, Int.ofNat 2137, Int.negSucc 2071,
    Int.ofNat 2238, Int.negSucc 2346, Int.ofNat 2223, Int.negSucc 2500, Int.ofNat 2008, Int.negSucc 2408, Int.ofNat 1542, Int.negSucc 1972,
    Int.ofNat 845, Int.negSucc 1174, Int.ofNat 43, Int.negSucc 146, Int.negSucc 654, Int.ofNat 824, Int.negSucc 1029, Int.ofNat 1380,
    Int.negSucc 971, Int.ofNat 1294, Int.negSucc 561, Int.ofNat 664, Int.negSucc 45, Int.negSucc 81, Int.ofNat 306, Int.negSucc 481,
    Int.ofNat 354, Int.negSucc 403, Int.ofNat 171, Int.negSucc 112, Int.negSucc 32, Int.ofNat 74, Int.negSucc 99, Int.ofNat 81,
    Int.negSucc 52, Int.ofNat 22, Int.negSucc 1, Int.negSucc 9, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1288, Int.ofNat 2241, Int.negSucc 2572, Int.ofNat 2247, Int.negSucc 2541, Int.ofNat 2235, Int.negSucc 2444, Int.ofNat 2160,
    Int.negSucc 2222, Int.ofNat 1967, Int.negSucc 1820, Int.ofNat 1606, Int.negSucc 1210, Int.ofNat 1063, Int.negSucc 436, Int.ofNat 384,
    Int.ofNat 367, Int.negSucc 309, Int.ofNat 993, Int.negSucc 842, Int.ofNat 1238, Int.negSucc 1054, Int.ofNat 1024, Int.negSucc 886,
    Int.ofNat 486, Int.negSucc 443, Int.negSucc 77, Int.ofNat 38, Int.negSucc 384, Int.ofNat 320, Int.negSucc 358, Int.ofNat 309,
    Int.negSucc 150, Int.ofNat 119, Int.ofNat 33, Int.negSucc 41, Int.ofNat 91, Int.negSucc 71, Int.ofNat 55, Int.negSucc 28,
    Int.ofNat 7, Int.ofNat 5, Int.negSucc 9, Int.ofNat 9, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 470, Int.negSucc 906, Int.ofNat 923, Int.negSucc 861, Int.ofNat 868, Int.negSucc 765, Int.ofNat 762, Int.negSucc 605,
    Int.ofNat 593, Int.negSucc 376, Int.ofNat 353, Int.negSucc 85, Int.ofNat 56, Int.ofNat 228, Int.negSucc 255, Int.ofNat 498,
    Int.negSucc 509, Int.ofNat 643, Int.negSucc 625, Int.ofNat 600, Int.negSucc 548, Int.ofNat 376, Int.negSucc 303, Int.ofNat 67,
    Int.ofNat 1, Int.negSucc 181, Int.ofNat 217, Int.negSucc 263, Int.ofNat 253, Int.negSucc 184, Int.ofNat 140, Int.negSucc 43,
    Int.negSucc 0, Int.ofNat 51, Int.negSucc 66, Int.ofNat 64, Int.negSucc 51, Int.ofNat 30, Int.negSucc 12, Int.negSucc 1,
    Int.ofNat 7, Int.negSucc 8, Int.ofNat 7, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 221, Int.negSucc 298, Int.ofNat 449, Int.negSucc 330, Int.ofNat 468, Int.negSucc 389, Int.ofNat 490, Int.negSucc 466,
    Int.ofNat 501, Int.negSucc 543, Int.ofNat 483, Int.negSucc 595, Int.ofNat 422, Int.negSucc 593, Int.ofNat 311, Int.negSucc 509,
    Int.ofNat 162, Int.negSucc 336, Int.ofNat 5, Int.negSucc 97, Int.negSucc 117, Int.ofNat 141, Int.negSucc 173, Int.ofNat 296,
    Int.negSucc 159, Int.ofNat 308, Int.negSucc 99, Int.ofNat 189, Int.negSucc 31, Int.ofNat 27, Int.ofNat 17, Int.negSucc 73,
    Int.ofNat 38, Int.negSucc 81, Int.ofNat 31, Int.negSucc 38, Int.ofNat 9, Int.negSucc 3, Int.negSucc 6, Int.ofNat 7,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 377, Int.ofNat 608, Int.negSucc 752, Int.ofNat 615, Int.negSucc 742, Int.ofNat 623, Int.negSucc 712, Int.ofNat 618,
    Int.negSucc 645, Int.ofNat 586, Int.negSucc 527, Int.ofNat 511, Int.negSucc 352, Int.ofNat 385, Int.negSucc 134, Int.ofNat 214,
    Int.ofNat 85, Int.ofNat 24, Int.ofNat 249, Int.negSucc 144, Int.ofNat 307, Int.negSucc 247, Int.ofNat 247, Int.negSucc 258,
    Int.ofNat 116, Int.negSucc 182, Int.negSucc 7, Int.negSucc 64, Int.negSucc 65, Int.ofNat 34, Int.negSucc 57, Int.ofNat 69,
    Int.negSucc 25, Int.ofNat 48, Int.negSucc 2, Int.ofNat 12, Int.ofNat 7, Int.negSucc 4, Int.ofNat 7, Int.negSucc 5,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 225, Int.negSucc 382, Int.ofNat 447, Int.negSucc 377, Int.ofNat 432, Int.negSucc 362, Int.ofNat 401, Int.negSucc 332,
    Int.ofNat 345, Int.negSucc 280, Int.ofNat 257, Int.negSucc 204, Int.ofNat 139, Int.negSucc 106, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 118, Int.ofNat 89, Int.negSucc 196, Int.ofNat 141, Int.negSucc 201, Int.ofNat 144, Int.negSucc 137, Int.ofNat 104,
    Int.negSucc 41, Int.ofNat 45, Int.ofNat 34, Int.negSucc 5, Int.ofNat 57, Int.negSucc 31, Int.ofNat 38, Int.negSucc 30,
    Int.ofNat 9, Int.negSucc 13, Int.negSucc 6, Int.ofNat 0, Int.negSucc 7, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 51, Int.ofNat 99, Int.negSucc 100, Int.ofNat 93, Int.negSucc 93, Int.ofNat 79, Int.negSucc 80, Int.ofNat 58,
    Int.negSucc 60, Int.ofNat 29, Int.negSucc 33, Int.negSucc 4, Int.negSucc 1, Int.negSucc 39, Int.ofNat 31, Int.negSucc 66,
    Int.ofNat 56, Int.negSucc 75, Int.ofNat 65, Int.negSucc 63, Int.ofNat 55, Int.negSucc 32, Int.ofNat 29, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 22, Int.negSucc 19, Int.ofNat 24, Int.negSucc 22, Int.ofNat 14, Int.negSucc 12, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 35, Int.ofNat 47, Int.negSucc 71, Int.ofNat 50, Int.negSucc 71, Int.ofNat 56, Int.negSucc 70, Int.ofNat 63,
    Int.negSucc 66, Int.ofNat 69, Int.negSucc 57, Int.ofNat 72, Int.negSucc 42, Int.ofNat 68, Int.negSucc 22, Int.ofNat 56,
    Int.negSucc 1, Int.ofNat 34, Int.ofNat 15, Int.ofNat 6, Int.ofNat 22, Int.negSucc 19, Int.ofNat 19, Int.negSucc 35,
    Int.ofNat 10, Int.negSucc 34, Int.ofNat 1, Int.negSucc 20, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 7,
    Int.negSucc 0, Int.ofNat 7, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc6_M : List (List Int) := st_LL_ccc6_p0 ++ st_LL_ccc6_p1 ++ st_LL_ccc6_p2 ++ st_LL_ccc6_p3 ++ st_LL_ccc6_p4 ++ st_LL_ccc6_p5 ++ st_LL_ccc6_p6 ++ st_LL_ccc6_p7 ++ st_LL_ccc6_p8 ++ st_LL_ccc6_p9
def st_LL_ccc6 : List (List Int) × Nat := (st_LL_ccc6_M, 555844624213144)
private def c2_LL_6_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 103573956478368478, Int.ofNat 136749267548749718, Int.ofNat 24414584144990680, Int.negSucc 167983123982692431, Int.ofNat 212934228818344491, Int.negSucc 157986502142781087, Int.ofNat 63086934521740279, Int.ofNat 9152935125271521,
    Int.negSucc 34919371365327488, Int.ofNat 27663660195468229, Int.negSucc 11659421878911137, Int.ofNat 1267141451855870, Int.ofNat 1863286869088994, Int.negSucc 1485811311179770, Int.ofNat 613879976942926, Int.negSucc 164743147604409,
    Int.ofNat 30411886738037, Int.negSucc 3624099003827, Int.ofNat 40463402036, Int.ofNat 11722330571, Int.ofNat 36188255388, Int.ofNat 37132449131, Int.ofNat 3949584681, Int.negSucc 6548392641,
    Int.negSucc 5780751811, Int.negSucc 16967625688, Int.negSucc 1666079404, Int.negSucc 12069770606, Int.negSucc 6750279468, Int.ofNat 4987363995, Int.negSucc 4168307568, Int.ofNat 14086769800,
    Int.ofNat 11855708082, Int.negSucc 1261184041, Int.ofNat 9266856377, Int.negSucc 8403821099, Int.negSucc 19593366635, Int.ofNat 2234115755, Int.negSucc 3308436078, Int.negSucc 3266824111,
    Int.ofNat 30488734322, Int.ofNat 13782690104, Int.negSucc 36341725977, Int.negSucc 19387817296, Int.ofNat 25362677987, Int.ofNat 15914123510, Int.negSucc 12546705283, Int.negSucc 9248833184,
    Int.ofNat 5282467084, Int.ofNat 4282722881, Int.negSucc 2920806424, Int.negSucc 1917869552, Int.ofNat 2525853477, Int.ofNat 1414607052, Int.negSucc 2031373175, Int.negSucc 1827859452,
    Int.ofNat 635693235, Int.ofNat 1823041919, Int.ofNat 1041300451, Int.negSucc 329013565, Int.negSucc 928267631, Int.negSucc 701992564, Int.negSucc 238067795, Int.ofNat 82228353,
    Int.ofNat 178235769, Int.ofNat 148008004, Int.ofNat 88347979, Int.ofNat 42181669, Int.ofNat 17121550, Int.ofNat 5958329, Int.ofNat 1829051, Int.ofNat 489880,
    Int.ofNat 116373, Int.ofNat 23749, Int.ofNat 4081, Int.ofNat 486, Int.negSucc 2, Int.negSucc 29, Int.negSucc 12, Int.negSucc 4
],
  [
    Int.negSucc 5608252819781609, Int.ofNat 101981711925316380, Int.negSucc 299179530946719776, Int.ofNat 444120069729677891, Int.negSucc 428985524488336796, Int.ofNat 273190745162568693, Int.negSucc 84326002186839247, Int.negSucc 39918535181248855,
    Int.ofNat 73733062958572776, Int.negSucc 51589319159994494, Int.ofNat 19348085331154853, Int.negSucc 650521205919140, Int.negSucc 4093420836266357, Int.ofNat 2833438365292830, Int.negSucc 1085845254820761, Int.ofNat 270091354764422,
    Int.negSucc 45214309312783, Int.ofNat 4479387959065, Int.ofNat 275283716440, Int.ofNat 49990940966, Int.negSucc 52096462974, Int.negSucc 11747726610, Int.negSucc 4501831831, Int.ofNat 11805222245,
    Int.ofNat 9902623201, Int.negSucc 32477119520, Int.negSucc 9210653208, Int.negSucc 31621858190, Int.negSucc 16453763328, Int.ofNat 16798554822, Int.negSucc 7407414088, Int.ofNat 29093498106,
    Int.ofNat 24161187560, Int.negSucc 9686393610, Int.ofNat 22673419024, Int.negSucc 13831025871, Int.negSucc 44033016087, Int.ofNat 6722981408, Int.negSucc 5911845617, Int.negSucc 7325751056,
    Int.ofNat 61221111566, Int.ofNat 26300516336, Int.negSucc 70835835108, Int.negSucc 39412228547, Int.ofNat 49051833446, Int.ofNat 34618354843, Int.negSucc 25893624328, Int.negSucc 20523282372,
    Int.ofNat 12682970306, Int.ofNat 8541940077, Int.negSucc 7162691695, Int.negSucc 2910130061, Int.ofNat 5130214609, Int.ofNat 2301806630, Int.negSucc 3745876859, Int.negSucc 3676374721,
    Int.ofNat 1186139515, Int.ofNat 3764540507, Int.ofNat 2015595667, Int.negSucc 677311859, Int.negSucc 1840198603, Int.negSucc 1413992852, Int.negSucc 462445282, Int.ofNat 166015290,
    Int.ofNat 356457961, Int.ofNat 296193991, Int.ofNat 175289316, Int.ofNat 84142885, Int.ofNat 33846434, Int.ofNat 11854017, Int.ofNat 3603891, Int.ofNat 972158,
    Int.ofNat 228390, Int.ofNat 47008, Int.ofNat 7945, Int.ofNat 960, Int.negSucc 12, Int.negSucc 56, Int.negSucc 25, Int.negSucc 8
],
  [
    Int.ofNat 391573910788153801, Int.negSucc 765552509720268954, Int.ofNat 695699917625785023, Int.negSucc 548183340108698750, Int.ofNat 335405484433178711, Int.negSucc 118170277646321470, Int.negSucc 33909036827142827, Int.ofNat 91467404831251554,
    Int.negSucc 77384119992890562, Int.ofNat 38072892143417731, Int.negSucc 7851780418284732, Int.negSucc 4186483444546683, Int.ofNat 4766059127219258, Int.negSucc 2316702241806976, Int.ofNat 672843500442456, Int.negSucc 112939757113769,
    Int.ofNat 7482396550332, Int.ofNat 1676627447077, Int.negSucc 815208568427, Int.negSucc 10566394936, Int.ofNat 63661632163, Int.ofNat 81868069868, Int.ofNat 14011332148, Int.negSucc 10998107759,
    Int.negSucc 14383429349, Int.negSucc 35793487282, Int.negSucc 3643127559, Int.negSucc 24299460476, Int.negSucc 11260324763, Int.ofNat 10420547119, Int.negSucc 8123579304, Int.ofNat 29176416118,
    Int.ofNat 22246920048, Int.negSucc 2455635770, Int.ofNat 18710065979, Int.negSucc 18970282889, Int.negSucc 38635840468, Int.ofNat 5648568804, Int.negSucc 7066755976, Int.negSucc 4824120695,
    Int.ofNat 61806306302, Int.ofNat 24383600384, Int.negSucc 74233082311, Int.negSucc 36069436240, Int.ofNat 52485748819, Int.ofNat 30182199265, Int.negSucc 26396831458, Int.negSucc 17614797336,
    Int.ofNat 11212170268, Int.ofNat 8090246233, Int.negSucc 6051671957, Int.negSucc 3567258852, Int.ofNat 5123993881, Int.ofNat 2666238074, Int.negSucc 4164069122, Int.negSucc 3573357088,
    Int.ofNat 1406744109, Int.ofNat 3660955732, Int.ofNat 2003642389, Int.negSucc 721967000, Int.negSucc 1868658662, Int.negSucc 1381442392, Int.negSucc 450465034, Int.ofNat 177237648,
    Int.ofNat 358484010, Int.ofNat 293207368, Int.ofNat 173477027, Int.ofNat 82267326, Int.ofNat 33182351, Int.ofNat 11483325, Int.ofNat 3503434, Int.ofNat 932920,
    Int.ofNat 219995, Int.ofNat 44536, Int.ofNat 7548, Int.ofNat 869, Int.negSucc 18, Int.negSucc 57, Int.negSucc 24, Int.negSucc 8
],
  [
    Int.negSucc 488653239946783362, Int.ofNat 878689044891517034, Int.negSucc 619996525865168133, Int.ofNat 296042728680385466, Int.negSucc 16012754438043564, Int.negSucc 146200694232864934, Int.ofNat 180575744922570650, Int.negSucc 131712248261563539,
    Int.ofNat 61255497962870680, Int.negSucc 11157444387607157, Int.negSucc 8796790684772013, Int.ofNat 9511474109294919, Int.negSucc 4665460924622698, Int.ofNat 1233929763176390, Int.negSucc 58693983228821, Int.negSucc 79527404109051,
    Int.ofNat 29617639718117, Int.negSucc 5909720751918, Int.ofNat 890220115270, Int.ofNat 222770976088, Int.negSucc 29516414640, Int.negSucc 26443798217, Int.negSucc 23277564291, Int.ofNat 6002880178,
    Int.ofNat 9625126487, Int.negSucc 29330047401, Int.negSucc 7573450596, Int.negSucc 32308294172, Int.negSucc 14973996686, Int.ofNat 16677226605, Int.negSucc 5744863020, Int.ofNat 31029702173,
    Int.ofNat 22660178813, Int.negSucc 10074658112, Int.ofNat 21039891056, Int.negSucc 16583748590, Int.negSucc 42532337914, Int.ofNat 8102299615, Int.negSucc 6288753072, Int.negSucc 3737350716,
    Int.ofNat 62582852988, Int.ofNat 19528194553, Int.negSucc 73604278796, Int.negSucc 33277578217, Int.ofNat 51808597568, Int.ofNat 31005563913, Int.negSucc 27707398867, Int.negSucc 19005576826,
    Int.ofNat 13642299429, Int.ofNat 7960169675, Int.negSucc 7652082892, Int.negSucc 2521218203, Int.ofNat 5417552506, Int.ofNat 1939043246, Int.negSucc 3991198262, Int.negSucc 3454873999,
    Int.ofNat 1438334350, Int.ofNat 3781084314, Int.ofNat 1867851280, Int.negSucc 810268652, Int.negSucc 1861048972, Int.negSucc 1366788362, Int.negSucc 412695836, Int.ofNat 191755731,
    Int.ofNat 359881571, Int.ofNat 290463849, Int.ofNat 168920065, Int.ofNat 79957047, Int.ofNat 31784361, Int.ofNat 10996965, Int.ofNat 3306400, Int.ofNat 880261,
    Int.ofNat 204124, Int.ofNat 41240, Int.ofNat 6790, Int.ofNat 761, Int.negSucc 36, Int.negSucc 56, Int.negSucc 24, Int.negSucc 8
],
  [
    Int.ofNat 150183381017306641, Int.negSucc 200467930523397818, Int.negSucc 40091135072244653, Int.ofNat 285107551779224327, Int.negSucc 412307442914770600, Int.ofNat 384629056985539223, Int.negSucc 254212206209422958, Int.ofNat 108867393482345150,
    Int.negSucc 11303467146189502, Int.negSucc 25767517630743488, Int.ofNat 24334725437606523, Int.negSucc 11699100706478810, Int.ofNat 2734732867097732, Int.ofNat 385410370986288, Int.negSucc 572169641467237, Int.ofNat 215871360952745,
    Int.negSucc 41781607606233, Int.ofNat 4818248891582, Int.negSucc 161102018924, Int.negSucc 330718846850, Int.negSucc 4139647792, Int.ofNat 95388193921, Int.ofNat 34465270788, Int.negSucc 708113447,
    Int.negSucc 21027894712, Int.negSucc 41262719664, Int.negSucc 5296444029, Int.negSucc 24991520109, Int.negSucc 4502159594, Int.ofNat 11923022927, Int.negSucc 7247271330, Int.ofNat 31885072267,
    Int.ofNat 17621382138, Int.negSucc 2370947181, Int.ofNat 19092093682, Int.negSucc 25121412237, Int.negSucc 36709767405, Int.ofNat 9040694485, Int.negSucc 8211724595, Int.ofNat 417209388,
    Int.ofNat 63501312434, Int.ofNat 14551338856, Int.negSucc 77933117854, Int.negSucc 27590822928, Int.ofNat 57078625698, Int.ofNat 24973955394, Int.negSucc 29970916910, Int.negSucc 14813188096,
    Int.ofNat 13035508427, Int.ofNat 6581376400, Int.negSucc 6633941892, Int.negSucc 2711970563, Int.ofNat 5299627960, Int.ofNat 2143660589, Int.negSucc 4433845202, Int.negSucc 3298695199,
    Int.ofNat 1800587596, Int.ofNat 3685025365, Int.ofNat 1759174110, Int.negSucc 907449225, Int.negSucc 1895900863, Int.negSucc 1310423831, Int.negSucc 374523248, Int.ofNat 213390202,
    Int.ofNat 363041684, Int.ofNat 284339771, Int.ofNat 163892229, Int.ofNat 76172007, Int.ofNat 30147007, Int.ofNat 10259353, Int.ofNat 3072108, Int.ofNat 803795,
    Int.ofNat 185310, Int.ofNat 36581, Int.ofNat 5924, Int.ofNat 603, Int.negSucc 50, Int.negSucc 57, Int.negSucc 23, Int.negSucc 7
],
  [
    Int.ofNat 317056635418684595, Int.negSucc 674065111782846595, Int.ofNat 747086916378285342, Int.negSucc 754952828660331145, Int.ofNat 634980342961174165, Int.negSucc 412269392415132298, Int.ofNat 175907010042622853, Int.negSucc 9697493855976087,
    Int.negSucc 58833273361021684, Int.ofNat 56914786011409034, Int.negSucc 29815304379150515, Int.ofNat 7957063795568381, Int.ofNat 1021487560089529, Int.negSucc 2031335054235112, Int.ofNat 938132774056687, Int.negSucc 219767627828973,
    Int.ofNat 22129756775210, Int.negSucc 189713447549, Int.negSucc 512767280684, Int.ofNat 487414943572, Int.ofNat 119890148077, Int.negSucc 30178098766, Int.negSucc 62621874753, Int.negSucc 13489742217,
    Int.ofNat 4876304923, Int.negSucc 22090411049, Int.negSucc 3020153194, Int.negSucc 32017333429, Int.negSucc 11641313401, Int.ofNat 15337947647, Int.negSucc 2337331066, Int.ofNat 34164702508,
    Int.ofNat 19364191166, Int.negSucc 10034710877, Int.ofNat 16929319050, Int.negSucc 22037012481, Int.negSucc 38342226810, Int.ofNat 10520373494, Int.negSucc 6901593036, Int.ofNat 3747175540,
    Int.ofNat 63817890303, Int.ofNat 5469080105, Int.negSucc 77435727884, Int.negSucc 20223994539, Int.ofNat 56110951958, Int.ofNat 23007592097, Int.negSucc 30632400348, Int.negSucc 15472472805,
    Int.ofNat 15171134509, Int.ofNat 6592794279, Int.negSucc 8418403169, Int.negSucc 1694013941, Int.ofNat 5880354555, Int.ofNat 1188321347, Int.negSucc 4425118727, Int.negSucc 2965331720,
    Int.ofNat 1926464424, Int.ofNat 3768452689, Int.ofNat 1558094060, Int.negSucc 1060941942, Int.negSucc 1885938646, Int.negSucc 1265616852, Int.negSucc 315473777, Int.ofNat 238666343,
    Int.ofNat 363951461, Int.ofNat 278136519, Int.ofNat 156355584, Int.ofNat 71977777, Int.ofNat 27944949, Int.ofNat 9433540, Int.ofNat 2773280, Int.ofNat 718702,
    Int.ofNat 162224, Int.ofNat 31503, Int.ofNat 4889, Int.ofNat 446, Int.negSucc 69, Int.negSucc 55, Int.negSucc 21, Int.negSucc 7
],
  [
    Int.negSucc 515707053024958958, Int.ofNat 1008754408075888909, Int.negSucc 921474504494218559, Int.ofNat 739673654443192638, Int.negSucc 474634257041453889, Int.ofNat 194666897688753597, Int.ofNat 15147595478084014, Int.negSucc 110249572813551853,
    Int.ofNat 108256422410833463, Int.negSucc 62615037847246892, Int.ofNat 20199130879760036, Int.ofNat 784470873058081, Int.negSucc 4925287273149967, Int.ofNat 2849072400559947, Int.negSucc 828940146728730, Int.ofNat 95787984532278,
    Int.ofNat 8475534718239, Int.negSucc 1548442387694, Int.ofNat 609433551000, Int.negSucc 370792725598, Int.negSucc 244908067095, Int.ofNat 52491190601, Int.ofNat 65256909304, Int.ofNat 29154490755,
    Int.negSucc 23498566133, Int.negSucc 48509731882, Int.negSucc 10263123569, Int.negSucc 27110040405, Int.ofNat 6267846961, Int.ofNat 14903286671, Int.negSucc 4893247376, Int.ofNat 35357010441,
    Int.ofNat 9418477952, Int.negSucc 2719897387, Int.ofNat 19077218487, Int.negSucc 33926287158, Int.negSucc 32626805286, Int.ofNat 14031753878, Int.negSucc 9349138395, Int.ofNat 9328991108,
    Int.ofNat 63584620514, Int.negSucc 2409668646, Int.negSucc 80782262415, Int.negSucc 12590562193, Int.ofNat 62255449826, Int.ofNat 15602844061, Int.negSucc 34659868035, Int.negSucc 9753941369,
    Int.ofNat 15601992014, Int.ofNat 3855984918, Int.negSucc 7419639420, Int.negSucc 1154993336, Int.ofNat 5449535627, Int.ofNat 1176773824, Int.negSucc 4763794845, Int.negSucc 2755277526,
    Int.ofNat 2408062311, Int.ofNat 3656701504, Int.ofNat 1331796992, Int.negSucc 1192867819, Int.negSucc 1911627411, Int.negSucc 1182301536, Int.negSucc 252436575, Int.ofNat 266308895,
    Int.ofNat 365997884, Int.ofNat 268312893, Int.ofNat 148252836, Int.ofNat 66663227, Int.ofNat 25559899, Int.ofNat 8456767, Int.ofNat 2453003, Int.ofNat 622724,
    Int.ofNat 137975, Int.ofNat 26015, Int.ofNat 3849, Int.ofNat 282, Int.negSucc 83, Int.negSucc 53, Int.negSucc 19, Int.negSucc 6
],
  [
    Int.ofNat 354144545367764524, Int.negSucc 661815657328573215, Int.ofNat 524912214330853199, Int.negSucc 316367118490663464, Int.ofNat 86228769012787980, Int.ofNat 96128694074165342, Int.negSucc 180807408191469671, Int.ofNat 168390994570587771,
    Int.negSucc 103406804888835248, Int.ofNat 38170176806798070, Int.negSucc 883142603426807, Int.negSucc 9301394994278497, Int.ofNat 6556392308112154, Int.negSucc 2314919334515134, Int.ofNat 335851764563243, Int.ofNat 46842261991686,
    Int.negSucc 15817593731394, Int.negSucc 2389657720875, Int.negSucc 674855006212, Int.ofNat 345922421709, Int.ofNat 405289329583, Int.ofNat 81343035195, Int.negSucc 97804580211, Int.negSucc 58626068566,
    Int.negSucc 16738533396, Int.negSucc 12400908211, Int.ofNat 6180762916, Int.negSucc 26890214878, Int.negSucc 5142948034, Int.ofNat 10946934557, Int.ofNat 2591414508, Int.ofNat 36724640663,
    Int.ofNat 13712845091, Int.negSucc 7932072934, Int.ofNat 9107313810, Int.negSucc 29889690413, Int.negSucc 29482526952, Int.ofNat 13332184462, Int.negSucc 7343445847, Int.ofNat 15179348838,
    Int.ofNat 61852507222, Int.negSucc 15998757591, Int.negSucc 78730358404, Int.ofNat 483900656, Int.ofNat 59349586703, Int.ofNat 9592467112, Int.negSucc 33148183084, Int.negSucc 9147737408,
    Int.ofNat 16428204097, Int.ofNat 4103704725, Int.negSucc 8997187254, Int.negSucc 363162615, Int.ofNat 6266056721, Int.ofNat 28506103, Int.negSucc 4912557449, Int.negSucc 2134034252,
    Int.ofNat 2601471689, Int.ofNat 3638753064, Int.ofNat 1067116630, Int.negSucc 1393830155, Int.negSucc 1882624359, Int.negSucc 1100358895, Int.negSucc 176957130, Int.ofNat 297600701,
    Int.ofNat 363681334, Int.ofNat 257938799, Int.ofNat 138113422, Int.ofNat 61001586, Int.ofNat 22861142, Int.ofNat 7432720, Int.ofNat 2110990, Int.ofNat 524430,
    Int.ofNat 113368, Int.ofNat 20586, Int.ofNat 2852, Int.ofNat 135, Int.negSucc 94, Int.negSucc 50, Int.negSucc 17, Int.negSucc 5
]
]

private def c2_LL_6_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 56105048786310371, Int.ofNat 79187950162705517, Int.ofNat 9792468823111911, Int.negSucc 124000830820041178, Int.ofNat 217850496093541109, Int.negSucc 251207219807818383, Int.ofNat 214114688955485236, Int.negSucc 133373923942283908,
    Int.ofNat 52380720528797926, Int.negSucc 1659001906202551, Int.negSucc 15010533976672438, Int.ofNat 12033310438156021, Int.negSucc 4942290944871239, Int.ofNat 880149856510346, Int.ofNat 139603055044442, Int.negSucc 79240335896531,
    Int.negSucc 8610708043928, Int.ofNat 5463937412999, Int.ofNat 2314459579369, Int.ofNat 670669731, Int.negSucc 530318024157, Int.negSucc 176835962234, Int.ofNat 44237963429, Int.ofNat 83193034379,
    Int.negSucc 2655387411, Int.negSucc 48217971387, Int.negSucc 19806962600, Int.negSucc 32531041732, Int.ofNat 18082475554, Int.ofNat 19503590404, Int.ofNat 461015970, Int.ofNat 37975461683,
    Int.negSucc 2043871220, Int.negSucc 4475582226, Int.ofNat 17143550531, Int.negSucc 42280433368, Int.negSucc 25220805028, Int.ofNat 19152401919, Int.negSucc 9137193449, Int.ofNat 21441341377,
    Int.ofNat 57847049839, Int.negSucc 25978351428, Int.negSucc 77560089079, Int.ofNat 9023126843, Int.ofNat 63876714239, Int.ofNat 1805552433, Int.negSucc 38159423632, Int.negSucc 2293136389,
    Int.ofNat 17971196770, Int.negSucc 155155894, Int.negSucc 8056651934, Int.ofNat 1170073513, Int.ofNat 5348298568, Int.negSucc 314270662, Int.negSucc 4960811300, Int.negSucc 1841638286,
    Int.ofNat 3130237077, Int.ofNat 3476643812, Int.ofNat 710558692, Int.negSucc 1534810961, Int.negSucc 1874931673, Int.negSucc 987866181, Int.negSucc 93747918, Int.ofNat 325109141,
    Int.ofNat 361466835, Int.ofNat 243998788, Int.ofNat 127347329, Int.ofNat 54721761, Int.ofNat 20061599, Int.ofNat 6377359, Int.ofNat 1766200, Int.ofNat 428883,
    Int.ofNat 89412, Int.ofNat 15633, Int.ofNat 1937, Int.ofNat 16, Int.negSucc 99, Int.negSucc 46, Int.negSucc 15, Int.negSucc 5
],
  [
    Int.negSucc 128382056285725560, Int.ofNat 265512639718148953, Int.negSucc 284358656895108145, Int.ofNat 294114557947727507, Int.negSucc 273726640497462516, Int.ofNat 214834946077127569, Int.negSucc 130762257374146752, Int.ofNat 49915046267265649,
    Int.ofNat 2982570960949538, Int.negSucc 21828005449444341, Int.ofNat 18166660282282442, Int.negSucc 8254653036154204, Int.ofNat 1701763373480851, Int.ofNat 301218804761210, Int.negSucc 237258733825713, Int.negSucc 7725418750381,
    Int.ofNat 30452832875173, Int.ofNat 1726370770240, Int.negSucc 4199654358686, Int.negSucc 1031968995567, Int.ofNat 531447486306, Int.ofNat 413167351341, Int.negSucc 8583527656, Int.negSucc 109866519872,
    Int.negSucc 75304549193, Int.negSucc 13366604660, Int.ofNat 17811006828, Int.negSucc 11355781043, Int.ofNat 7875801438, Int.ofNat 2478114928, Int.ofNat 7934253765, Int.ofNat 35531499060,
    Int.ofNat 4862704365, Int.negSucc 1780824214, Int.negSucc 2841058385, Int.negSucc 39044636907, Int.negSucc 14326672576, Int.ofNat 15713887524, Int.negSucc 6721616020, Int.ofNat 29170432107,
    Int.ofNat 52243931051, Int.negSucc 42726695396, Int.negSucc 72097549503, Int.ofNat 27740232562, Int.ofNat 57494077495, Int.negSucc 9350504804, Int.negSucc 32894919369, Int.ofNat 468774775,
    Int.ofNat 16116300950, Int.ofNat 220907039, Int.negSucc 8657657527, Int.ofNat 1473025796, Int.ofNat 6155580601, Int.negSucc 1496556462, Int.negSucc 5210384527, Int.negSucc 903971488,
    Int.ofNat 3352533759, Int.ofNat 3275245214, Int.ofNat 390103340, Int.negSucc 1746257509, Int.negSucc 1807931254, Int.negSucc 864226100, Int.negSucc 9766183, Int.ofNat 355320511,
    Int.ofNat 353087935, Int.ofNat 229014703, Int.ofNat 115305042, Int.ofNat 48210435, Int.ofNat 17234254, Int.ofNat 5321411, Int.ofNat 1440849, Int.ofNat 336907,
    Int.ofNat 68289, Int.ofNat 11099, Int.ofNat 1206, Int.negSucc 78, Int.negSucc 99, Int.negSucc 41, Int.negSucc 13, Int.negSucc 4
],
  [
    Int.ofNat 137839891619980088, Int.negSucc 270067825350458350, Int.ofNat 250912197757352596, Int.negSucc 213573722301945257, Int.ofNat 156995695198681654, Int.negSucc 89214835557427302, Int.ofNat 26675216964849336, Int.ofNat 14432096413059891,
    Int.negSucc 28436913185303162, Int.ofNat 22794970536155025, Int.negSucc 10902365808040550, Int.ofNat 2425544128631045, Int.ofNat 536220851229599, Int.negSucc 491139288431835, Int.ofNat 12344011864538, Int.ofNat 84635299871555,
    Int.negSucc 11915646627187, Int.negSucc 14537308664911, Int.ofNat 2182244217347, Int.ofNat 2820539730442, Int.ofNat 3964671385, Int.negSucc 574299241548, Int.negSucc 199989258936, Int.ofNat 91152456500,
    Int.ofNat 57790716373, Int.negSucc 14808493583, Int.negSucc 26440408676, Int.negSucc 41921993596, Int.ofNat 23013061248, Int.ofNat 23739110247, Int.ofNat 10446074723, Int.ofNat 37612161211,
    Int.negSucc 14139997373, Int.negSucc 8891245347, Int.ofNat 10348626111, Int.negSucc 44879962042, Int.negSucc 13220684644, Int.ofNat 21868964981, Int.negSucc 5796180590, Int.ofNat 34592442049,
    Int.ofNat 41182897893, Int.negSucc 52695896013, Int.negSucc 61581478277, Int.ofNat 34928978501, Int.ofNat 56154259935, Int.negSucc 15210207510, Int.negSucc 36901774869, Int.ofNat 6878150278,
    Int.ofNat 18543249627, Int.negSucc 5046532203, Int.negSucc 7960225793, Int.ofNat 4078336764, Int.ofNat 4687885613, Int.negSucc 2295310367, Int.negSucc 4751238364, Int.negSucc 485037023,
    Int.ofNat 3790248967, Int.ofNat 3023273541, Int.negSucc 83035097, Int.negSucc 1861684937, Int.negSucc 1738809319, Int.negSucc 724819681, Int.ofNat 84001350, Int.ofNat 375564639,
    Int.ofNat 343453506, Int.ofNat 211128030, Int.ofNat 102686288, Int.ofNat 41666524, Int.ofNat 14404649, Int.ofNat 4343715, Int.ofNat 1129421, Int.ofNat 257769,
    Int.ofNat 49063, Int.ofNat 7543, Int.ofNat 595, Int.negSucc 133, Int.negSucc 95, Int.negSucc 36, Int.negSucc 11, Int.negSucc 3
],
  [
    Int.negSucc 64415236219741808, Int.ofNat 121568620333373215, Int.negSucc 100353146144212599, Int.ofNat 67678983774893143, Int.negSucc 29444124796378561, Int.negSucc 5119477290389385, Int.ofNat 26803390149233109, Int.negSucc 31644517655350601,
    Int.ofNat 23556104877596444, Int.negSucc 11353896145073923, Int.ofNat 2510804996006285, Int.ofNat 817229453512492, Int.negSucc 746460327650684, Int.ofNat 35983173436609, Int.ofNat 165855072443088, Int.negSucc 46611968505260,
    Int.negSucc 29697502150077, Int.ofNat 14542728696328, Int.ofNat 5314206237915, Int.negSucc 3120904384994, Int.negSucc 1291942105068, Int.ofNat 498071518976, Int.ofNat 378175408747, Int.negSucc 17747178683,
    Int.negSucc 152149450029, Int.negSucc 54040799560, Int.ofNat 13592071702, Int.ofNat 15239116230, Int.ofNat 32693191103, Int.negSucc 6508068126, Int.ofNat 11850216135, Int.ofNat 26378051523,
    Int.negSucc 8354796305, Int.ofNat 8930134553, Int.negSucc 16457498235, Int.negSucc 46477889144, Int.ofNat 6237273503, Int.ofNat 16848946005, Int.negSucc 3546560341, Int.ofNat 41365337586,
    Int.ofNat 30524364529, Int.negSucc 67841833307, Int.negSucc 51704516415, Int.ofNat 56062895702, Int.ofNat 45937964866, Int.negSucc 31150930588, Int.negSucc 27162868734, Int.ofNat 12616318576,
    Int.ofNat 12770197068, Int.negSucc 4882204355, Int.negSucc 6546273494, Int.ofNat 3616431770, Int.ofNat 5010863238, Int.negSucc 3190197602, Int.negSucc 4963407712, Int.ofNat 693240101,
    Int.ofNat 3978685260, Int.ofNat 2565359906, Int.negSucc 435381578, Int.negSucc 2026125790, Int.negSucc 1618024123, Int.negSucc 562744108, Int.ofNat 165074876, Int.ofNat 396242897,
    Int.ofNat 327050496, Int.ofNat 191874653, Int.ofNat 89806830, Int.ofNat 35061727, Int.ofNat 11807924, Int.ofNat 3407595, Int.ofNat 865894, Int.ofNat 185986,
    Int.ofNat 34208, Int.ofNat 4536, Int.ofNat 199, Int.negSucc 168, Int.negSucc 85, Int.negSucc 31, Int.negSucc 9, Int.negSucc 2
],
  [
    Int.ofNat 5406031822376369, Int.negSucc 7304159765898650, Int.negSucc 2207668626114462, Int.ofNat 14748429586212432, Int.negSucc 25874708523084490, Int.ofNat 31156762858659492, Int.negSucc 28470113332722166, Int.ofNat 19566432534102933,
    Int.negSucc 9166281448053024, Int.ofNat 1795008766927005, Int.ofNat 1026356429767722, Int.negSucc 840875083804041, Int.ofNat 15685709488092, Int.ofNat 253549669572745, Int.negSucc 91424823587971, Int.negSucc 47476005143133,
    Int.ofNat 38316118997492, Int.ofNat 4824069777042, Int.negSucc 10428447569126, Int.negSucc 294645723785, Int.ofNat 2471062267747, Int.ofNat 207740628572, Int.negSucc 595873608498, Int.negSucc 176787690233,
    Int.ofNat 76753450491, Int.ofNat 75098426730, Int.ofNat 368429885, Int.negSucc 43543014495, Int.ofNat 9980804522, Int.ofNat 20200514738, Int.ofNat 23846475502, Int.ofNat 31806421711,
    Int.negSucc 20544548660, Int.negSucc 15869925684, Int.negSucc 5117132115, Int.negSucc 35726325117, Int.ofNat 4011546079, Int.ofNat 19366731645, Int.ofNat 1784237220, Int.ofNat 43722223873,
    Int.ofNat 10500437082, Int.negSucc 74205781442, Int.negSucc 27796401395, Int.ofNat 58497743717, Int.ofNat 33669040982, Int.negSucc 31514544313, Int.negSucc 26894647023, Int.ofNat 15543415202,
    Int.ofNat 15278844812, Int.negSucc 9541970308, Int.negSucc 6389460741, Int.ofNat 6886276741, Int.ofNat 3158711118, Int.negSucc 4462864834, Int.negSucc 3833516799, Int.ofNat 1266451416,
    Int.ofNat 4129101622, Int.ofNat 2192310452, Int.negSucc 965523535, Int.negSucc 2074929852, Int.negSucc 1465510324, Int.negSucc 406588819, Int.ofNat 254503886, Int.ofNat 402559347,
    Int.ofNat 308048001, Int.ofNat 171132251, Int.ofNat 76564671, Int.ofNat 28986551, Int.ofNat 9305172, Int.ofNat 2623017, Int.ofNat 626764, Int.ofNat 131176,
    Int.ofNat 21623, Int.ofNat 2541, Int.negSucc 94, Int.negSucc 171, Int.negSucc 76, Int.negSucc 25, Int.negSucc 8, Int.negSucc 2
],
  [
    Int.ofNat 12591923021711178, Int.negSucc 25678301819749977, Int.ofNat 26660368235576140, Int.negSucc 26836936507354542, Int.ofNat 24757209397634204, Int.negSucc 19744098320310793, Int.ofNat 12627937468663375, Int.negSucc 5567859235774759,
    Int.ofNat 770186406531273, Int.ofNat 985098245906109, Int.negSucc 673440649165933, Int.negSucc 71930661343775, Int.ofNat 308663063519105, Int.negSucc 114035240648825, Int.negSucc 68896462870480, Int.ofNat 67573103688053,
    Int.ofNat 786228848879, Int.negSucc 21498783950692, Int.ofNat 4414918450833, Int.ofNat 5343341303419, Int.negSucc 1623000620411, Int.negSucc 1387253648909, Int.ofNat 312375434623, Int.ofNat 399797454097,
    Int.negSucc 49796212823, Int.negSucc 117371321894, Int.negSucc 45891366014, Int.ofNat 28562806176, Int.ofNat 67553806274, Int.negSucc 3941059754, Int.ofNat 14441081594, Int.ofNat 7050454297,
    Int.negSucc 26771235200, Int.ofNat 19530917793, Int.negSucc 24880370290, Int.negSucc 45756653670, Int.ofNat 26490545263, Int.ofNat 15924331945, Int.ofNat 3656845921, Int.ofNat 43877090299,
    Int.negSucc 4421569111, Int.negSucc 78530672505, Int.negSucc 14913566699, Int.ofNat 73784259875, Int.ofNat 22007320016, Int.negSucc 48587400009, Int.negSucc 14356388636, Int.ofNat 24112459011,
    Int.ofNat 5595117697, Int.negSucc 10077637225, Int.negSucc 2145967088, Int.ofNat 5508444765, Int.ofNat 2393785152, Int.negSucc 4619655822, Int.negSucc 3782694308, Int.ofNat 2449660193,
    Int.ofNat 4189071274, Int.ofNat 1459993251, Int.negSucc 1300979018, Int.negSucc 2123495345, Int.negSucc 1285952280, Int.negSucc 222103253, Int.ofNat 318907764, Int.ofNat 406007391,
    Int.ofNat 283514834, Int.ofNat 149074741, Int.ofNat 64170518, Int.ofNat 23049721, Int.ofNat 7212293, Int.ofNat 1907429, Int.ofNat 445550, Int.ofNat 84639,
    Int.ofNat 13220, Int.ofNat 1011, Int.negSucc 223, Int.negSucc 165, Int.negSucc 62, Int.negSucc 20, Int.negSucc 6, Int.negSucc 2
],
  [
    Int.negSucc 8909906301368294, Int.ofNat 17397018097838260, Int.negSucc 16042384382524201, Int.ofNat 13603795669174310, Int.negSucc 10128192563214722, Int.ofNat 6109531906259693, Int.negSucc 2465708383255376, Int.ofNat 108864951885823,
    Int.ofNat 651604936086767, Int.negSucc 331959193356658, Int.negSucc 168710631014049, Int.ofNat 287564490553555, Int.negSucc 85337000275536, Int.negSucc 93666472748813, Int.ofNat 88414883071429, Int.negSucc 1480540502370,
    Int.negSucc 34149212177745, Int.ofNat 12313313141389, Int.ofNat 8219944831757, Int.negSucc 5739747138084, Int.negSucc 1632983189741, Int.ofNat 1776826278924, Int.ofNat 414876544499, Int.negSucc 493093428030,
    Int.negSucc 211833769102, Int.ofNat 107006254211, Int.ofNat 88237326815, Int.ofNat 5872870855, Int.negSucc 16089642843, Int.negSucc 2747726900, Int.ofNat 30640482491, Int.ofNat 16770351165,
    Int.negSucc 13056651404, Int.negSucc 20526051629, Int.negSucc 30001506949, Int.negSucc 13030181222, Int.ofNat 24579313849, Int.ofNat 10989394671, Int.ofNat 11929489681, Int.ofNat 40768942649,
    Int.negSucc 29826547720, Int.negSucc 77374337110, Int.ofNat 20939978175, Int.ofNat 68520851176, Int.negSucc 3839823411, Int.negSucc 40195685764, Int.negSucc 6322092752, Int.ofNat 19860668360,
    Int.ofNat 6733078600, Int.negSucc 11422589440, Int.negSucc 2811449839, Int.ofNat 8299879860, Int.ofNat 648212941, Int.negSucc 6116146606, Int.negSucc 2014361628, Int.ofNat 3131731703,
    Int.ofNat 3853164040, Int.ofNat 966070426, Int.negSucc 1774210297, Int.negSucc 2067212507, Int.negSucc 1048061491, Int.negSucc 68734643, Int.ofNat 386060981, Int.ofNat 394278730,
    Int.ofNat 255603114, Int.ofNat 127514670, Int.ofNat 51777455, Int.ofNat 18054233, Int.ofNat 5283288, Int.ofNat 1366707, Int.ofNat 290976, Int.ofNat 53520,
    Int.ofNat 6697, Int.ofNat 214, Int.negSucc 297, Int.negSucc 141, Int.negSucc 51, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.ofNat 3157297821463924, Int.negSucc 5999790074455704, Int.ofNat 5094107651378860, Int.negSucc 3733978845536767, Int.ofNat 2185718887965867, Int.negSucc 819667457562947, Int.negSucc 25656697666021, Int.ofNat 242092209949056,
    Int.negSucc 44809027416869, Int.negSucc 179962479907865, Int.ofNat 182477248781296, Int.negSucc 15293052674264, Int.negSucc 108957510150278, Int.ofNat 85147358098075, Int.ofNat 5698767308632, Int.negSucc 45240302826395,
    Int.ofNat 19379382086082, Int.ofNat 10957950941783, Int.negSucc 11382940680206, Int.negSucc 803607238988, Int.ofNat 4080117928437, Int.negSucc 387653171925, Int.negSucc 1271292098748, Int.ofNat 118419953921,
    Int.ofNat 355268920175, Int.ofNat 32637834642, Int.negSucc 124752232693, Int.negSucc 28392430190, Int.ofNat 75075848014, Int.ofNat 21200257190, Int.ofNat 21802719259, Int.negSucc 15010404511,
    Int.negSucc 47061647457, Int.ofNat 17172423911, Int.negSucc 19731666087, Int.negSucc 27448131890, Int.ofNat 36491262655, Int.ofNat 11767837712, Int.ofNat 14093865037, Int.ofNat 28284690975,
    Int.negSucc 45120643059, Int.negSucc 59859826169, Int.ofNat 31974030226, Int.ofNat 65420538853, Int.negSucc 10920360423, Int.negSucc 50430670646, Int.ofNat 3619831442, Int.ofNat 29055751519,
    Int.negSucc 4182658213, Int.negSucc 13014588380, Int.ofNat 3933422477, Int.ofNat 6180566521, Int.negSucc 1591439826, Int.negSucc 5118381071, Int.negSucc 1462035278, Int.ofNat 3923908487,
    Int.ofNat 3672849527, Int.ofNat 49545231, Int.negSucc 2018173414, Int.negSucc 1943542301, Int.negSucc 823503230, Int.ofNat 108405809, Int.ofNat 420939837, Int.ofNat 376485101,
    Int.ofNat 225262022, Int.ofNat 105161296, Int.ofNat 41166723, Int.ofNat 13371424, Int.ofNat 3822112, Int.ofNat 901629, Int.ofNat 187464, Int.ofNat 29167,
    Int.ofNat 3102, Int.negSucc 309, Int.negSucc 283, Int.negSucc 120, Int.negSucc 39, Int.negSucc 12, Int.negSucc 3, Int.negSucc 1
]
]

private def c2_LL_6_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 702404411826672, Int.ofNat 1297265350521183, Int.negSucc 1005579753291100, Int.ofNat 617595819494989, Int.negSucc 255813731123613, Int.ofNat 31158037384099, Int.ofNat 17799828629312, Int.ofNat 44432916938338,
    Int.negSucc 93848245697967, Int.ofNat 52265759886207, Int.ofNat 44223343695758, Int.negSucc 94445749325456, Int.ofNat 53203910846066, Int.ofNat 22018230262217, Int.negSucc 49593593935381, Int.ofNat 19703305892074,
    Int.ofNat 14663394438786, Int.negSucc 16696252523855, Int.ofNat 524764266932, Int.ofNat 6687247375839, Int.negSucc 2117565763883, Int.negSucc 2032316288052, Int.ofNat 1025281069832, Int.ofNat 565577212404,
    Int.negSucc 349032987073, Int.negSucc 194179470283, Int.ofNat 78974415764, Int.ofNat 131013243732, Int.ofNat 724573532, Int.negSucc 36333127663, Int.ofNat 12424325747, Int.negSucc 15036293513,
    Int.ofNat 8173511428, Int.negSucc 11591903813, Int.negSucc 53282051668, Int.ofNat 14636083575, Int.ofNat 40681652020, Int.ofNat 1015994955, Int.ofNat 18634675193, Int.ofNat 18149531312,
    Int.negSucc 62781846551, Int.negSucc 49862753952, Int.ofNat 66936269061, Int.ofNat 53432300778, Int.negSucc 45160650521, Int.negSucc 33899669162, Int.ofNat 20321586261, Int.ofNat 15872214003,
    Int.negSucc 5985141109, Int.negSucc 8367711319, Int.ofNat 2379452181, Int.ofNat 6776342796, Int.negSucc 2447167953, Int.negSucc 6231440162, Int.ofNat 570517322, Int.ofNat 4538137782,
    Int.ofNat 2759682060, Int.negSucc 504397930, Int.negSucc 2286706913, Int.negSucc 1763188305, Int.negSucc 530320841, Int.ofNat 232800247, Int.ofNat 450294110, Int.ofNat 347185190,
    Int.ofNat 191838525, Int.ofNat 85347217, Int.ofNat 30968770, Int.ofNat 9793159, Int.ofNat 2549137, Int.ofNat 589109, Int.ofNat 105764, Int.ofNat 15396,
    Int.ofNat 640, Int.negSucc 452, Int.negSucc 259, Int.negSucc 92, Int.negSucc 30, Int.negSucc 8, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 111589582399362, Int.negSucc 199975012666306, Int.ofNat 140790610855675, Int.negSucc 71585766168984, Int.ofNat 21069339811844, Int.negSucc 2859125296697, Int.ofNat 5886473380975, Int.negSucc 2925737971403,
    Int.negSucc 21306761617526, Int.ofNat 50170887567897, Int.negSucc 49329093461299, Int.ofNat 9679279615037, Int.ofNat 34672695711718, Int.negSucc 41488860056023, Int.ofNat 10508603798656, Int.ofNat 19169011395502,
    Int.negSucc 18934283300216, Int.ofNat 495208862939, Int.ofNat 9248777871506, Int.negSucc 4200959121486, Int.negSucc 2555760764783, Int.ofNat 2398092051839, Int.ofNat 447813069992, Int.negSucc 965967412706,
    Int.negSucc 95732415005, Int.ofNat 356056747462, Int.ofNat 64274233381, Int.negSucc 99186661882, Int.negSucc 18545178732, Int.ofNat 35926071232, Int.ofNat 35188773227, Int.negSucc 16634888137,
    Int.negSucc 52381990826, Int.negSucc 11826112797, Int.negSucc 1710297709, Int.ofNat 13014288028, Int.ofNat 29207870814, Int.ofNat 3136854382, Int.ofNat 21138839096, Int.negSucc 5841640842,
    Int.negSucc 71921146466, Int.negSucc 7260838804, Int.ofNat 69547764120, Int.ofNat 22226086878, Int.negSucc 40203179268, Int.negSucc 27465338105, Int.ofNat 19561629040, Int.ofNat 21204860759,
    Int.negSucc 12319927859, Int.negSucc 10848584549, Int.ofNat 9266142229, Int.ofNat 4578601338, Int.negSucc 5790627710, Int.negSucc 4000968396, Int.ofNat 1687805750, Int.ofNat 4501214915,
    Int.ofNat 2266970923, Int.negSucc 1382844897, Int.negSucc 2355722693, Int.negSucc 1458008099, Int.negSucc 296925897, Int.ofNat 365766935, Int.ofNat 448604354, Int.ofNat 310352699,
    Int.ofNat 160123818, Int.ofNat 65603826, Int.ofNat 23043934, Int.ofNat 6618196, Int.ofNat 1687940, Int.ofNat 339772, Int.ofNat 58852, Int.ofNat 5768,
    Int.negSucc 313, Int.negSucc 501, Int.negSucc 203, Int.negSucc 72, Int.negSucc 21, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 3211911529872, Int.ofNat 2892373190562, Int.ofNat 5719023011533, Int.negSucc 14294775298344, Int.ofNat 18964018039865, Int.negSucc 19467934774503, Int.ofNat 19244018443794, Int.negSucc 19720470124377,
    Int.ofNat 16803476493369, Int.negSucc 3792955620891, Int.negSucc 16922472194287, Int.ofNat 30285619509691, Int.negSucc 21598530037930, Int.negSucc 3416030518826, Int.ofNat 21104985329976, Int.negSucc 15780484474305,
    Int.negSucc 2155554038982, Int.ofNat 11132115938121, Int.negSucc 5316872352792, Int.negSucc 3184697895110, Int.ofNat 3917786237411, Int.ofNat 1320942073, Int.negSucc 1674945365044, Int.ofNat 328289379750,
    Int.ofNat 618638541554, Int.negSucc 145589154562, Int.negSucc 237609383307, Int.ofNat 103122399442, Int.ofNat 91553944035, Int.negSucc 11655237618, Int.negSucc 21849886767, Int.negSucc 66316195944,
    Int.ofNat 17813348598, Int.ofNat 17111391368, Int.negSucc 46581448702, Int.ofNat 30344594765, Int.ofNat 37351290112, Int.negSucc 3216460181, Int.ofNat 14099967747, Int.negSucc 21988946261,
    Int.negSucc 62124589202, Int.ofNat 7104408067, Int.ofNat 78890880007, Int.ofNat 11580920782, Int.negSucc 65978404378, Int.negSucc 11131666119, Int.ofNat 39654610990, Int.ofNat 3117382747,
    Int.negSucc 17442890118, Int.negSucc 43548600, Int.ofNat 7143735583, Int.ofNat 1644559725, Int.negSucc 4970076216, Int.negSucc 3954945641, Int.ofNat 3246286826, Int.ofNat 4747421250,
    Int.ofNat 923576516, Int.negSucc 1859802883, Int.negSucc 2298033380, Int.negSucc 1174076179, Int.negSucc 10768524, Int.ofNat 436566478, Int.ofNat 434215365, Int.ofNat 269357538,
    Int.ofNat 126772834, Int.ofNat 49820315, Int.ofNat 15833192, Int.ofNat 4446352, Int.ofNat 991068, Int.ofNat 194819, Int.ofNat 25551, Int.ofNat 1585,
    Int.negSucc 811, Int.negSucc 417, Int.negSucc 162, Int.negSucc 50, Int.negSucc 16, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 3397540305625, Int.ofNat 6895176929819, Int.negSucc 6672104112988, Int.ofNat 5676351570019, Int.negSucc 3374353374244, Int.ofNat 245675818051, Int.ofNat 3464954492678, Int.negSucc 7552644770702,
    Int.ofNat 12062614215516, Int.negSucc 14787100765654, Int.ofNat 11779442452278, Int.negSucc 944495789284, Int.negSucc 12109995510851, Int.ofNat 16617810062037, Int.negSucc 7647024175962, Int.negSucc 6216294344263,
    Int.ofNat 11169575634744, Int.negSucc 4341163670496, Int.negSucc 4196149430000, Int.ofNat 4964980624896, Int.negSucc 285153932094, Int.negSucc 2407198468297, Int.ofNat 983832635919, Int.ofNat 787901570618,
    Int.negSucc 557208343183, Int.negSucc 240877736186, Int.ofNat 282458993091, Int.ofNat 111259464839, Int.negSucc 110052098318, Int.negSucc 33404562049, Int.ofNat 6811867139, Int.ofNat 13756925489,
    Int.negSucc 10082310359, Int.negSucc 53037106733, Int.ofNat 10673725139, Int.ofNat 57003283521, Int.ofNat 10435483212, Int.negSucc 8059869734, Int.ofNat 12506884461, Int.negSucc 41016659448,
    Int.negSucc 59326739694, Int.ofNat 56328010989, Int.ofNat 70851356806, Int.negSucc 40772102835, Int.negSucc 47262742477, Int.ofNat 15616974961, Int.ofNat 23042845839, Int.ofNat 24427516,
    Int.negSucc 12797862612, Int.negSucc 2590645028, Int.ofNat 10080039473, Int.ofNat 473703169, Int.negSucc 7953560174, Int.negSucc 1074333989, Int.ofNat 4593145577, Int.ofNat 3658025027,
    Int.ofNat 180179761, Int.negSucc 2398908118, Int.negSucc 2140496292, Int.negSucc 752225633, Int.ofNat 179898637, Int.ofNat 496151164, Int.ofNat 399141201, Int.ofNat 222194690,
    Int.ofNat 98827178, Int.ofNat 34959477, Int.ofNat 10817765, Int.ofNat 2656104, Int.ofNat 580804, Int.ofNat 90436, Int.ofNat 10273, Int.negSucc 809,
    Int.negSucc 783, Int.negSucc 342, Int.negSucc 113, Int.negSucc 38, Int.negSucc 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 2394432740468, Int.ofNat 4910096771418, Int.negSucc 5097277773492, Int.ofNat 5483083714824, Int.negSucc 5731595307566, Int.ofNat 5736496951795, Int.negSucc 5044381455063, Int.ofNat 3544148289141,
    Int.negSucc 806071007147, Int.negSucc 3168807615664, Int.ofNat 7587779566864, Int.negSucc 9752581686398, Int.ofNat 6710666729776, Int.ofNat 1186467667127, Int.negSucc 8373515650343, Int.ofNat 8331676394918,
    Int.negSucc 1320861693531, Int.negSucc 5270153447834, Int.ofNat 4946779989988, Int.ofNat 28788989643, Int.negSucc 3016883676866, Int.ofNat 1487720705949, Int.ofNat 946328897156, Int.negSucc 1070357567482,
    Int.negSucc 112865581076, Int.ofNat 540830609199, Int.negSucc 22300279994, Int.negSucc 190821699997, Int.ofNat 10042993340, Int.ofNat 71793126198, Int.ofNat 6993467963, Int.negSucc 85856672434,
    Int.negSucc 21911696247, Int.ofNat 37728723360, Int.ofNat 12380771472, Int.ofNat 26986791309, Int.ofNat 4129205514, Int.negSucc 1583099720, Int.negSucc 3011973870, Int.negSucc 56877772560,
    Int.negSucc 13681985164, Int.ofNat 65486897457, Int.ofNat 33161059694, Int.negSucc 37631582996, Int.negSucc 42062759836, Int.ofNat 16938754761, Int.ofNat 34659978579, Int.negSucc 11605836943,
    Int.negSucc 19174065445, Int.ofNat 9566484912, Int.ofNat 8129534449, Int.negSucc 5360479234, Int.negSucc 5233150183, Int.ofNat 488463098, Int.ofNat 4833306582, Int.ofNat 3267967653,
    Int.negSucc 1158587199, Int.negSucc 2618842983, Int.negSucc 1744449373, Int.negSucc 434241676, Int.ofNat 384881292, Int.ofNat 502076962, Int.ofNat 349457849, Int.ofNat 179217079,
    Int.ofNat 71243895, Int.ofNat 24369861, Int.ofNat 6583229, Int.ofNat 1586723, Int.ofNat 280713, Int.ofNat 40903, Int.ofNat 1132, Int.negSucc 1262,
    Int.negSucc 686, Int.negSucc 242, Int.negSucc 85, Int.negSucc 24, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 249984717846, Int.ofNat 614372174026, Int.negSucc 808868660387, Int.ofNat 1244774250796, Int.negSucc 1786361416572, Int.ofNat 2549050593189, Int.negSucc 3314827694015, Int.ofNat 4005936018253,
    Int.negSucc 4226873522727, Int.ofNat 3608059042003, Int.negSucc 1640045899947, Int.negSucc 1672590312757, Int.ofNat 5067602867093, Int.negSucc 6171945505035, Int.ofNat 3191155659371, Int.ofNat 2125180098899,
    Int.negSucc 5407996371332, Int.ofNat 3533895373608, Int.ofNat 1028442033002, Int.negSucc 3345296683101, Int.ofNat 1546433100429, Int.ofNat 1157317114431, Int.negSucc 1465070855444, Int.ofNat 13425836687,
    Int.ofNat 812500953941, Int.negSucc 246662164922, Int.negSucc 280012759248, Int.ofNat 168685382600, Int.ofNat 75421669022, Int.negSucc 46524948441, Int.negSucc 104089454109, Int.ofNat 3906961869,
    Int.ofNat 73174007352, Int.negSucc 40510485358, Int.ofNat 3333459420, Int.ofNat 55287622982, Int.negSucc 5539778584, Int.negSucc 12738623293, Int.negSucc 16549867197, Int.negSucc 45027204227,
    Int.ofNat 277209724, Int.ofNat 79089660113, Int.ofNat 23407602395, Int.negSucc 77739924574, Int.negSucc 22065193989, Int.ofNat 51472734001, Int.ofNat 8904819994, Int.negSucc 23032090593,
    Int.negSucc 2784448678, Int.ofNat 7904991566, Int.ofNat 3928081018, Int.negSucc 4388339654, Int.negSucc 5864272357, Int.ofNat 2731998697, Int.ofNat 5664497265, Int.ofNat 1405421275,
    Int.negSucc 1892081879, Int.negSucc 2588557046, Int.negSucc 1392064572, Int.negSucc 26245682, Int.ofNat 486473382, Int.ofNat 483140251, Int.ofNat 295007200, Int.ofNat 133793157,
    Int.ofNat 50886970, Int.ofNat 15147723, Int.ofNat 4008538, Int.ofNat 790090, Int.ofNat 134626, Int.ofNat 10427, Int.negSucc 1420, Int.negSucc 1301,
    Int.negSucc 494, Int.negSucc 180, Int.negSucc 54, Int.negSucc 18, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 751599100233, Int.negSucc 1464714974614, Int.ofNat 1417285580733, Int.negSucc 1270963560447, Int.ofNat 1057645493538, Int.negSucc 680716804577, Int.ofNat 134876525125, Int.ofNat 623123254292,
    Int.negSucc 1554015227504, Int.ofNat 2479740199719, Int.negSucc 3119331395777, Int.ofNat 2875797288914, Int.negSucc 1395588024262, Int.negSucc 1245415519046, Int.ofNat 3523713736792, Int.negSucc 3688526014646,
    Int.ofNat 1041520876999, Int.ofNat 2189307324664, Int.negSucc 3092384747210, Int.ofNat 975181761491, Int.ofNat 1490389598386, Int.negSucc 1645940025485, Int.ofNat 42091692813, Int.ofNat 1007678371667,
    Int.negSucc 445464906470, Int.negSucc 345967400848, Int.ofNat 356950401989, Int.ofNat 64125701327, Int.negSucc 166321687758, Int.negSucc 53265304343, Int.ofNat 55033317641, Int.ofNat 32077098674,
    Int.negSucc 62326180175, Int.negSucc 1614115220, Int.ofNat 75705204088, Int.ofNat 18645566440, Int.negSucc 36545681234, Int.negSucc 7117977452, Int.negSucc 20295947593, Int.negSucc 48573241174,
    Int.ofNat 53101559061, Int.ofNat 76844431043, Int.negSucc 48192852365, Int.negSucc 57167344782, Int.ofNat 20910484995, Int.ofNat 28617936555, Int.ofNat 1375104783, Int.negSucc 15783590051,
    Int.negSucc 6627272654, Int.ofNat 12671747323, Int.ofNat 3200180791, Int.negSucc 9700843906, Int.negSucc 2172873613, Int.ofNat 5076387209, Int.ofNat 4199471251, Int.ofNat 428012804,
    Int.negSucc 2652699223, Int.negSucc 2431492310, Int.negSucc 805324630, Int.ofNat 225966807, Int.ofNat 561582291, Int.ofNat 435000966, Int.ofNat 230689046, Int.ofNat 98464480,
    Int.ofNat 32429468, Int.ofNat 9414257, Int.ofNat 2047795, Int.ofNat 393426, Int.ofNat 42726, Int.ofNat 548, Int.negSucc 2304, Int.negSucc 969,
    Int.negSucc 362, Int.negSucc 115, Int.negSucc 40, Int.negSucc 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 574931437655, Int.negSucc 1164790827725, Int.ofNat 1208730016000, Int.negSucc 1275037516994, Int.ofNat 1339698340542, Int.negSucc 1392338014909, Int.ofNat 1360252635010, Int.negSucc 1228099930430,
    Int.ofNat 864151975109, Int.negSucc 292235375011, Int.negSucc 583302341680, Int.ofNat 1498946428809, Int.negSucc 2224058914588, Int.ofNat 2076475861892, Int.negSucc 866718679201, Int.negSucc 1126182584154,
    Int.ofNat 2439900576781, Int.negSucc 1946216061839, Int.negSucc 127322623529, Int.ofNat 1801133244907, Int.negSucc 1472516432313, Int.negSucc 163352199166, Int.ofNat 1173502602518, Int.negSucc 571669476192,
    Int.negSucc 368883587334, Int.ofNat 504346958357, Int.ofNat 23009339556, Int.negSucc 268727555716, Int.ofNat 1636359003, Int.ofNat 130290125600, Int.negSucc 53078854598, Int.negSucc 86736461514,
    Int.ofNat 61612026775, Int.ofNat 52708440478, Int.ofNat 10065934010, Int.negSucc 15206441363, Int.negSucc 19117292809, Int.negSucc 3053959034, Int.negSucc 41351227270, Int.negSucc 1416756344,
    Int.ofNat 67667259193, Int.ofNat 22191550688, Int.negSucc 43306641205, Int.negSucc 42392050425, Int.ofNat 18536893957, Int.ofNat 43573252981, Int.negSucc 12404471511, Int.negSucc 27744551411,
    Int.ofNat 11194058590, Int.ofNat 12152423506, Int.negSucc 6351289778, Int.negSucc 6311255743, Int.ofNat 350125739, Int.ofNat 5259910896, Int.ofNat 3827144454, Int.negSucc 1367923944,
    Int.negSucc 2998830287, Int.negSucc 1855031196, Int.negSucc 393813677, Int.ofNat 483200380, Int.ofNat 559697456, Int.ofNat 362677422, Int.ofNat 176239212, Int.ofNat 64666788,
    Int.ofNat 20622275, Int.ofNat 4928756, Int.ofNat 1049549, Int.ofNat 138687, Int.ofNat 10415, Int.negSucc 3661, Int.negSucc 1832, Int.negSucc 703,
    Int.negSucc 233, Int.negSucc 85, Int.negSucc 23, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_6_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 20914044413, Int.negSucc 76905610779, Int.ofNat 111116481860, Int.negSucc 220885806682, Int.ofNat 326578217256, Int.negSucc 516297250367, Int.ofNat 680188740059, Int.negSucc 910432603146,
    Int.ofNat 1036172422661, Int.negSucc 1132247954007, Int.ofNat 954481262434, Int.negSucc 584789175195, Int.negSucc 160989790345, Int.ofNat 958586393365, Int.negSucc 1573349289830, Int.ofNat 1378357474270,
    Int.negSucc 321770029795, Int.negSucc 1061485646704, Int.ofNat 1643365827950, Int.negSucc 805268700900, Int.negSucc 600221278084, Int.ofNat 1250453136632, Int.negSucc 508919415532, Int.negSucc 461833147688,
    Int.ofNat 627496018404, Int.negSucc 46730455205, Int.negSucc 328449896510, Int.ofNat 75551031571, Int.ofNat 161435523421, Int.negSucc 115070378837, Int.negSucc 109858869449, Int.ofNat 132011867183,
    Int.ofNat 31709617777, Int.negSucc 44482954900, Int.ofNat 33546145695, Int.ofNat 1777744058, Int.negSucc 29895246061, Int.negSucc 22001831457, Int.negSucc 17370052614, Int.ofNat 14426344657,
    Int.ofNat 65720771726, Int.ofNat 16899705114, Int.negSucc 85389411599, Int.negSucc 24249755478, Int.ofNat 68141537727, Int.ofNat 10898845227, Int.negSucc 34795155105, Int.negSucc 2596346334,
    Int.ofNat 11791917638, Int.ofNat 4042441129, Int.negSucc 4779502767, Int.negSucc 6836754681, Int.ofNat 2920994687, Int.ofNat 6647865412, Int.ofNat 1283418532, Int.negSucc 2393532406,
    Int.negSucc 2827025485, Int.negSucc 1387557369, Int.ofNat 126152048, Int.ofNat 590915871, Int.ofNat 513310991, Int.ofNat 290680909, Int.ofNat 120109915, Int.ofNat 42221681,
    Int.ofNat 11072795, Int.ofNat 2590755, Int.ofNat 394676, Int.ofNat 44146, Int.negSucc 4632, Int.negSucc 3328, Int.negSucc 1333, Int.negSucc 452,
    Int.negSucc 167, Int.negSucc 49, Int.negSucc 17, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 258034406002, Int.ofNat 474686729410, Int.negSucc 497566915865, Int.ofNat 430833570846, Int.negSucc 420708644737, Int.ofNat 301733940558, Int.negSucc 225083906748, Int.ofNat 17652719468,
    Int.ofNat 154418880905, Int.negSucc 445388774067, Int.ofNat 652131915542, Int.negSucc 857141736487, Int.ofNat 815512579984, Int.negSucc 546564689644, Int.negSucc 52813423323, Int.ofNat 742607602426,
    Int.negSucc 1136609424763, Int.ofNat 872193735223, Int.ofNat 72877267618, Int.negSucc 928097421337, Int.ofNat 1026812752592, Int.negSucc 179032726518, Int.negSucc 629583434707, Int.ofNat 657750289756,
    Int.negSucc 23097475869, Int.negSucc 405970126535, Int.ofNat 171848017280, Int.ofNat 156029703896, Int.negSucc 182804647578, Int.negSucc 83287369596, Int.ofNat 158562373624, Int.ofNat 8890433555,
    Int.negSucc 74441980809, Int.ofNat 62604527343, Int.ofNat 42295288681, Int.negSucc 61997641379, Int.negSucc 34854805112, Int.ofNat 7072686268, Int.negSucc 19363362721, Int.ofNat 50344614509,
    Int.ofNat 69578465681, Int.negSucc 69551050013, Int.negSucc 64433313860, Int.ofNat 45593418566, Int.ofNat 34259288784, Int.negSucc 11021597048, Int.negSucc 17677070006, Int.negSucc 5105316812,
    Int.ofNat 14518683606, Int.ofNat 4449420022, Int.negSucc 11935222994, Int.negSucc 2509784619, Int.ofNat 6634741446, Int.ofNat 4359281896, Int.negSucc 142864160, Int.negSucc 3145152272,
    Int.negSucc 2566771589, Int.negSucc 598267825, Int.ofNat 414415259, Int.ofNat 637848239, Int.ofNat 438679104, Int.ofNat 207553082, Int.ofNat 80887461, Int.ofNat 23298468,
    Int.ofNat 5963168, Int.ofNat 1020675, Int.ofNat 141355, Int.negSucc 2236, Int.negSucc 5733, Int.negSucc 2495, Int.negSucc 847, Int.negSucc 315,
    Int.negSucc 98, Int.negSucc 36, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 195334363277, Int.ofNat 358299171448, Int.negSucc 408449900472, Int.ofNat 391221426617, Int.negSucc 450778195528, Int.ofNat 433487836607, Int.negSucc 476345528554, Int.ofNat 423057201074,
    Int.negSucc 396698470852, Int.ofNat 249976802309, Int.negSucc 92355505813, Int.negSucc 174877095214, Int.ofNat 430492156318, Int.negSucc 653814945416, Int.ofNat 696546486767, Int.negSucc 449924249420,
    Int.negSucc 41957048859, Int.ofNat 628620952118, Int.negSucc 829866303035, Int.ofNat 513426132217, Int.ofNat 238313753437, Int.negSucc 684645289879, Int.ofNat 492974525501, Int.ofNat 130755343333,
    Int.negSucc 472847130415, Int.ofNat 186859700840, Int.ofNat 192883340654, Int.negSucc 273413806852, Int.negSucc 32928339647, Int.ofNat 189395789298, Int.negSucc 52182946324, Int.negSucc 54003350759,
    Int.ofNat 84550673193, Int.ofNat 38875780928, Int.negSucc 62673218115, Int.negSucc 50432611612, Int.ofNat 20533885185, Int.negSucc 13456667262, Int.ofNat 12297824544, Int.ofNat 70961807094,
    Int.negSucc 12700434439, Int.negSucc 61109901124, Int.negSucc 15517058243, Int.ofNat 29560577930, Int.ofNat 37337947678, Int.negSucc 17126066159, Int.negSucc 32926167909, Int.ofNat 15372765173,
    Int.ofNat 16823860734, Int.negSucc 10069743977, Int.negSucc 7818786039, Int.ofNat 2301588252, Int.ofNat 6035263435, Int.ofNat 3512985028, Int.negSucc 2210784673, Int.negSucc 3481064178,
    Int.negSucc 1663433799, Int.negSucc 92848084, Int.ofNat 656611082, Int.ofNat 597886922, Int.ofNat 332778038, Int.ofNat 145047751, Int.ofNat 46023242, Int.ofNat 12861662,
    Int.ofNat 2439185, Int.ofNat 391700, Int.ofNat 12451, Int.negSucc 9083, Int.negSucc 4641, Int.negSucc 1554, Int.negSucc 564, Int.negSucc 189,
    Int.negSucc 73, Int.negSucc 17, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 17995829382, Int.ofNat 3435758678, Int.negSucc 59787991511, Int.ofNat 52637851067, Int.negSucc 132651746250, Int.ofNat 152883997592, Int.negSucc 251812382389, Int.ofNat 292525409768,
    Int.negSucc 385981052022, Int.ofNat 412650123765, Int.negSucc 436343949329, Int.ofNat 372766440272, Int.negSucc 232425435948, Int.ofNat 15347637041, Int.ofNat 280518214478, Int.negSucc 492490640314,
    Int.ofNat 598001821091, Int.negSucc 361787525106, Int.negSucc 27071039996, Int.ofNat 476118964712, Int.negSucc 530241064975, Int.ofNat 190462478588, Int.ofNat 282095782773, Int.negSucc 435773927249,
    Int.ofNat 76642658853, Int.ofNat 266576299597, Int.negSucc 308692480552, Int.negSucc 36063951189, Int.ofNat 252710977356, Int.negSucc 123169602264, Int.negSucc 44430533030, Int.ofNat 133605755387,
    Int.negSucc 8630698522, Int.negSucc 56310287199, Int.negSucc 20361190093, Int.ofNat 1498129664, Int.negSucc 11505092998, Int.ofNat 2565926940, Int.ofNat 38279946578, Int.ofNat 31236097946,
    Int.negSucc 13086129913, Int.negSucc 71842213329, Int.negSucc 10220662920, Int.ofNat 80055355467, Int.ofNat 5533338715, Int.negSucc 52854546370, Int.ofNat 2616098702, Int.ofNat 21945760191,
    Int.negSucc 47302470, Int.negSucc 7974011631, Int.negSucc 5555838547, Int.ofNat 4425176023, Int.ofNat 7319805570, Int.ofNat 224240894, Int.negSucc 3480989633, Int.negSucc 2846626041,
    Int.negSucc 1005237181, Int.ofNat 461228085, Int.ofNat 717001584, Int.ofNat 492552444, Int.ofNat 243316366, Int.ofNat 85491503, Int.ofNat 26084857, Int.ofNat 5437016,
    Int.ofNat 981840, Int.ofNat 62109, Int.negSucc 12343, Int.negSucc 8581, Int.negSucc 2826, Int.negSucc 975, Int.negSucc 342, Int.negSucc 138,
    Int.negSucc 36, Int.negSucc 12, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 130346778578, Int.negSucc 281276522704, Int.ofNat 254128658225, Int.negSucc 263380356631, Int.ofNat 227052994097, Int.negSucc 212798447934, Int.ofNat 158581889187, Int.negSucc 104036390250,
    Int.ofNat 23261714923, Int.ofNat 80650460184, Int.negSucc 177688698530, Int.ofNat 302570176024, Int.negSucc 353334223208, Int.ofNat 400717379680, Int.negSucc 288371177183, Int.ofNat 146970832953,
    Int.ofNat 137389034303, Int.negSucc 325619638427, Int.ofNat 413499294434, Int.negSucc 226803900546, Int.negSucc 102140787187, Int.ofNat 332142887803, Int.negSucc 289141216214, Int.negSucc 75643433906,
    Int.ofNat 305263371920, Int.negSucc 251531610355, Int.negSucc 95067112065, Int.ofNat 291791137636, Int.negSucc 142326761951, Int.negSucc 74216028301, Int.ofNat 187634344091, Int.negSucc 36114290199,
    Int.negSucc 74875324725, Int.ofNat 36304200115, Int.negSucc 18077743496, Int.negSucc 47409859764, Int.ofNat 23692421195, Int.ofNat 23160351312, Int.ofNat 31318374380, Int.ofNat 37167589903,
    Int.negSucc 84735474374, Int.negSucc 58579287060, Int.ofNat 85505859928, Int.ofNat 36086715305, Int.negSucc 45041633019, Int.negSucc 16143908171, Int.ofNat 9973693099, Int.ofNat 13197762281,
    Int.ofNat 685339730, Int.negSucc 13366826190, Int.negSucc 1068959284, Int.ofNat 9226809416, Int.ofNat 3670559614, Int.negSucc 1947699789, Int.negSucc 3702946317, Int.negSucc 2270411492,
    Int.negSucc 58444673, Int.ofNat 711231573, Int.ofNat 666877468, Int.ofNat 381165561, Int.ofNat 149496016, Int.ofNat 49874048, Int.ofNat 11371365, Int.ofNat 2270955,
    Int.ofNat 197912, Int.negSucc 11357, Int.negSucc 15651, Int.negSucc 5138, Int.negSucc 1647, Int.negSucc 589, Int.negSucc 247, Int.negSucc 72,
    Int.negSucc 26, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 82565704283, Int.negSucc 166075267612, Int.ofNat 176755058884, Int.negSucc 185977659986, Int.ofNat 207835854593, Int.negSucc 217597434269, Int.ofNat 244056264773, Int.negSucc 239333922350,
    Int.ofNat 253953915516, Int.negSucc 211023236348, Int.ofNat 188858842242, Int.negSucc 85757091669, Int.ofNat 14182612082, Int.ofNat 131620177007, Int.negSucc 203310197738, Int.ofNat 284055604316,
    Int.negSucc 225521929239, Int.ofNat 107470898114, Int.ofNat 99075869969, Int.negSucc 259229056021, Int.ofNat 249332886795, Int.negSucc 78814003869, Int.negSucc 213422561027, Int.ofNat 287840147120,
    Int.negSucc 153119977605, Int.negSucc 160164295610, Int.ofNat 282631555680, Int.negSucc 111418523126, Int.negSucc 97853269632, Int.ofNat 204000587927, Int.negSucc 24877499982, Int.negSucc 99831198671,
    Int.ofNat 62117771642, Int.negSucc 13067885937, Int.negSucc 92153397008, Int.ofNat 39663757833, Int.ofNat 42955783503, Int.ofNat 6910088671, Int.ofNat 49565564251, Int.negSucc 55510187495,
    Int.negSucc 77468478106, Int.ofNat 47858900328, Int.ofNat 48152867891, Int.negSucc 4988764533, Int.negSucc 25049478964, Int.negSucc 20067899533, Int.ofNat 20492681470, Int.ofNat 16916280569,
    Int.negSucc 16164763405, Int.negSucc 8638084713, Int.ofNat 7246220930, Int.ofNat 6759029272, Int.ofNat 1352104000, Int.negSucc 3648137445, Int.negSucc 3640701687, Int.negSucc 965276701,
    Int.ofNat 469628268, Int.ofNat 811754567, Int.ofNat 555744146, Int.ofNat 246225030, Int.ofNat 90081083, Int.ofNat 22408910, Int.ofNat 4899536, Int.ofNat 524412,
    Int.ofNat 5384, Int.negSucc 27788, Int.negSucc 9356, Int.negSucc 2772, Int.negSucc 972, Int.negSucc 415, Int.negSucc 134, Int.negSucc 53,
    Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24477111627, Int.ofNat 59691741914, Int.negSucc 39352035822, Int.ofNat 42362134358, Int.negSucc 9155030156, Int.ofNat 5261478488, Int.ofNat 43460061202, Int.negSucc 51707798533,
    Int.ofNat 112809940104, Int.negSucc 115510997644, Int.ofNat 172090176705, Int.negSucc 146425934859, Int.ofNat 164332108683, Int.negSucc 82538395050, Int.ofNat 32736239148, Int.ofNat 92369506000,
    Int.negSucc 167679959951, Int.ofNat 216469644218, Int.negSucc 175590598936, Int.ofNat 13040346556, Int.ofNat 143486003541, Int.negSucc 300088963950, Int.ofNat 205895029566, Int.negSucc 22822665569,
    Int.negSucc 222853743538, Int.ofNat 265753902092, Int.negSucc 65926249438, Int.negSucc 102874857325, Int.ofNat 193251051152, Int.negSucc 18688875298, Int.negSucc 101458911264, Int.ofNat 52874182914,
    Int.negSucc 3180087999, Int.negSucc 100713969822, Int.ofNat 33763572135, Int.ofNat 62455079553, Int.negSucc 5135521299, Int.ofNat 29740356024, Int.negSucc 19293897057, Int.negSucc 54149590991,
    Int.negSucc 7455452263, Int.ofNat 25747804310, Int.ofNat 50240712878, Int.negSucc 11912251094, Int.negSucc 56790653608, Int.ofNat 14440080952, Int.ofNat 33439512620, Int.negSucc 10506989740,
    Int.negSucc 14111258651, Int.ofNat 663848048, Int.ofNat 7567812857, Int.ofNat 5934985625, Int.negSucc 2168022471, Int.negSucc 4657752219, Int.negSucc 2214111923, Int.negSucc 120643685,
    Int.ofNat 856248821, Int.ofNat 749602883, Int.ofNat 381968209, Int.ofNat 153947364, Int.ofNat 41742058, Int.ofNat 9926937, Int.ofNat 1237034, Int.ofNat 64389,
    Int.negSucc 47327, Int.negSucc 16974, Int.negSucc 4723, Int.negSucc 1550, Int.negSucc 655, Int.negSucc 237, Int.negSucc 100, Int.negSucc 20,
    Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40112773446, Int.ofNat 116086487009, Int.negSucc 77006657439, Int.ofNat 110403000850, Int.negSucc 64824624121, Int.ofNat 93390502735, Int.negSucc 36600116232, Int.ofNat 55048981188,
    Int.ofNat 16255694782, Int.negSucc 13192302636, Int.ofNat 93988866741, Int.negSucc 103255031072, Int.ofNat 168772718281, Int.negSucc 167375635225, Int.ofNat 167749307156, Int.negSucc 116998445669,
    Int.ofNat 10967846961, Int.ofNat 85588001893, Int.negSucc 232606844623, Int.ofNat 242956757294, Int.negSucc 229063262205, Int.ofNat 28538193963, Int.ofNat 148885351261, Int.negSucc 269447561670,
    Int.ofNat 225070021229, Int.ofNat 5182001905, Int.negSucc 133532765115, Int.ofNat 186244553674, Int.negSucc 24806063010, Int.negSucc 96101988687, Int.ofNat 54587914701, Int.negSucc 11964474150,
    Int.negSucc 82448089405, Int.ofNat 27758185271, Int.ofNat 48203127249, Int.ofNat 3432680168, Int.ofNat 18137638055, Int.negSucc 6530342731, Int.negSucc 14252587736, Int.negSucc 45986888585,
    Int.negSucc 20469657382, Int.ofNat 92945926211, Int.ofNat 20389530805, Int.negSucc 81818590530, Int.negSucc 4329855795, Int.ofNat 39844014571, Int.ofNat 2726815240, Int.negSucc 12580719876,
    Int.negSucc 9060378700, Int.ofNat 4424277336, Int.ofNat 10499937919, Int.ofNat 897006608, Int.negSucc 4728074323, Int.negSucc 3602751663, Int.negSucc 1133786722, Int.ofNat 708054070,
    Int.ofNat 925194044, Int.ofNat 557743707, Int.ofNat 249271540, Int.ofNat 73687694, Int.ofNat 18976964, Int.ofNat 2671773, Int.ofNat 219272, Int.negSucc 76187,
    Int.negSucc 30374, Int.negSucc 8203, Int.negSucc 2426, Int.negSucc 974, Int.negSucc 394, Int.negSucc 178, Int.negSucc 40, Int.negSucc 14,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 61230441686, Int.ofNat 158997885297, Int.negSucc 127805407604, Int.ofNat 167827550357, Int.negSucc 141574291421, Int.ofNat 180077921848, Int.negSucc 155723178312, Int.ofNat 182842503734,
    Int.negSucc 153743571243, Int.ofNat 154056775768, Int.negSucc 110893896716, Int.ofNat 68171938780, Int.negSucc 6851387380, Int.negSucc 79621765314, Int.ofNat 139133819699, Int.negSucc 228514877355,
    Int.ofNat 225934659497, Int.negSucc 233635616109, Int.ofNat 108111590133, Int.ofNat 3834328462, Int.negSucc 175225049020, Int.ofNat 254664428009, Int.negSucc 224359315780, Int.ofNat 99864826655,
    Int.ofNat 113825694986, Int.negSucc 176568068790, Int.ofNat 161921441873, Int.ofNat 6698961597, Int.negSucc 115285293925, Int.ofNat 74310886718, Int.negSucc 22000020835, Int.negSucc 84510807953,
    Int.ofNat 41919169052, Int.ofNat 17617688570, Int.ofNat 9686055776, Int.ofNat 38967032538, Int.negSucc 15526923493, Int.ofNat 4070513850, Int.negSucc 52723585354, Int.negSucc 59971129122,
    Int.ofNat 104617590442, Int.ofNat 53360359186, Int.negSucc 81153239142, Int.negSucc 25662192525, Int.ofNat 28340200327, Int.ofNat 17694573377, Int.negSucc 991502724, Int.negSucc 18375150422,
    Int.negSucc 3129930717, Int.ofNat 13206041213, Int.ofNat 5113902397, Int.negSucc 3293886147, Int.negSucc 4764414574, Int.negSucc 2558220849, Int.ofNat 270119980, Int.ofNat 1022895472,
    Int.ofNat 765454810, Int.ofNat 382847817, Int.ofNat 123547668, Int.ofNat 34349364, Int.ofNat 5361146, Int.ofNat 567485, Int.negSucc 114130, Int.negSucc 53030,
    Int.negSucc 14443, Int.negSucc 3793, Int.negSucc 1370, Int.negSucc 616, Int.negSucc 299, Int.negSucc 77, Int.negSucc 29, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40811234415, Int.negSucc 63022272455, Int.ofNat 71883895442, Int.negSucc 44699803941, Int.ofNat 41066466086, Int.negSucc 5461546772, Int.negSucc 13919284079, Int.ofNat 56356016594,
    Int.negSucc 91836736077, Int.ofNat 133465970416, Int.negSucc 176635207204, Int.ofNat 198230582034, Int.negSucc 226777982298, Int.ofNat 197923850417, Int.negSucc 181659488440, Int.ofNat 81284864851,
    Int.negSucc 13358706984, Int.negSucc 122859798751, Int.ofNat 181333790355, Int.negSucc 234353099326, Int.ofNat 181889609611, Int.negSucc 63499597950, Int.negSucc 59403917652, Int.ofNat 192458226729,
    Int.negSucc 148417694061, Int.ofNat 80667015066, Int.ofNat 80146026488, Int.negSucc 141330051109, Int.ofNat 60901612715, Int.negSucc 817842314, Int.negSucc 115437325328, Int.ofNat 60848037462,
    Int.ofNat 15012658790, Int.negSucc 4032753074, Int.ofNat 71538384721, Int.negSucc 22621929724, Int.negSucc 11761954296, Int.negSucc 40298246912, Int.negSucc 67587915065, Int.ofNat 88187129338,
    Int.ofNat 65155388863, Int.negSucc 54292524535, Int.negSucc 35137462620, Int.negSucc 1284883879, Int.ofNat 26008640900, Int.ofNat 19784053932, Int.negSucc 22908319823, Int.negSucc 13737749450,
    Int.ofNat 12298485872, Int.ofNat 9409757464, Int.negSucc 52466116, Int.negSucc 5223628036, Int.negSucc 4260832091, Int.negSucc 533070422, Int.ofNat 965333422, Int.ofNat 984796229,
    Int.ofNat 558293707, Int.ofNat 197119637, Int.ofNat 59034678, Int.ofNat 10082431, Int.ofNat 1269882, Int.negSucc 155904, Int.negSucc 89496, Int.negSucc 25430,
    Int.negSucc 6002, Int.negSucc 1848, Int.negSucc 905, Int.negSucc 469, Int.negSucc 138, Int.negSucc 56, Int.negSucc 6, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 83776904660, Int.negSucc 158685101706, Int.ofNat 171645812659, Int.negSucc 168612310313, Int.ofNat 181000183376, Int.negSucc 182696228493, Int.ofNat 186179188353, Int.negSucc 188153895785,
    Int.ofNat 170521467489, Int.negSucc 165357953726, Int.ofNat 113686862071, Int.negSucc 95089725584, Int.ofNat 6029838036, Int.ofNat 21199534479, Int.negSucc 124415383451, Int.ofNat 134071985673,
    Int.negSucc 193467628047, Int.ofNat 149343346847, Int.negSucc 107451485835, Int.ofNat 19852713553, Int.ofNat 93059685796, Int.negSucc 116495027530, Int.ofNat 161374425730, Int.negSucc 37811964533,
    Int.negSucc 28116629528, Int.ofNat 118432304138, Int.negSucc 123550515420, Int.negSucc 8234540213, Int.ofNat 44485058125, Int.negSucc 127996722681, Int.ofNat 53797465115, Int.ofNat 49670046452,
    Int.negSucc 25540438081, Int.ofNat 77367662372, Int.negSucc 12772800020, Int.negSucc 38230182825, Int.negSucc 32371410689, Int.negSucc 44625884232, Int.ofNat 63327843563, Int.ofNat 46645847396,
    Int.negSucc 14283258157, Int.negSucc 23031742934, Int.negSucc 41041467640, Int.ofNat 21089313458, Int.ofNat 44829058827, Int.negSucc 19411231745, Int.negSucc 24441210112, Int.ofNat 6840179702,
    Int.ofNat 12303541705, Int.ofNat 4865999022, Int.negSucc 4514350672, Int.negSucc 5983295998, Int.negSucc 1726184053, Int.ofNat 669460149, Int.ofNat 1182519690, Int.ofNat 773717484,
    Int.ofNat 299810836, Int.ofNat 96560863, Int.ofNat 17875616, Int.ofNat 2568436, Int.negSucc 187466, Int.negSucc 145040, Int.negSucc 44070, Int.negSucc 9674,
    Int.negSucc 2439, Int.negSucc 1246, Int.negSucc 690, Int.negSucc 236, Int.negSucc 102, Int.negSucc 13, Int.negSucc 4, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 56690317668, Int.ofNat 86246482879, Int.negSucc 108133979228, Int.ofNat 72155135309, Int.negSucc 90836235428, Int.ofNat 41656837349, Int.negSucc 57964371992, Int.negSucc 7130254480,
    Int.negSucc 7929713015, Int.negSucc 69648440722, Int.ofNat 51969589683, Int.negSucc 126922721262, Int.ofNat 98699849822, Int.negSucc 143035214653, Int.ofNat 97467447117, Int.negSucc 83382235127,
    Int.ofNat 31160355924, Int.ofNat 37733290780, Int.negSucc 53100788325, Int.ofNat 119927316811, Int.negSucc 51638069902, Int.ofNat 53832382599, Int.ofNat 52342231503, Int.negSucc 82066189871,
    Int.ofNat 72325906714, Int.negSucc 55379235806, Int.negSucc 78122234291, Int.ofNat 68619148234, Int.negSucc 87986085940, Int.ofNat 18147981814, Int.ofNat 81820024472, Int.negSucc 28249820815,
    Int.ofNat 47885742800, Int.ofNat 4571532574, Int.negSucc 42496236974, Int.negSucc 41183634988, Int.negSucc 16847792080, Int.ofNat 50642560745, Int.ofNat 8624936202, Int.ofNat 20836746807,
    Int.ofNat 9104622823, Int.negSucc 79020143862, Int.ofNat 1905086704, Int.ofNat 67362301742, Int.negSucc 7373696510, Int.negSucc 31772411079, Int.negSucc 2804227818, Int.ofNat 12380624592,
    Int.ofNat 10857177981, Int.negSucc 2328908444, Int.negSucc 7384086281, Int.negSucc 3261313864, Int.ofNat 65251018, Int.ofNat 1315511361, Int.ofNat 1019984445, Int.ofNat 435427294,
    Int.ofNat 150613883, Int.ofNat 30002703, Int.ofNat 4794222, Int.negSucc 182087, Int.negSucc 224812, Int.negSucc 74218, Int.negSucc 15798, Int.negSucc 3247,
    Int.negSucc 1607, Int.negSucc 943, Int.negSucc 381, Int.negSucc 177, Int.negSucc 25, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30659155760, Int.ofNat 15961872906, Int.negSucc 65779510930, Int.ofNat 25003753930, Int.negSucc 77774121733, Int.ofNat 41044236973, Int.negSucc 92515444820, Int.ofNat 58838508814,
    Int.negSucc 100684132665, Int.ofNat 68960115010, Int.negSucc 89220191891, Int.ofNat 60027902423, Int.negSucc 47990009086, Int.ofNat 27615614435, Int.ofNat 15907549016, Int.negSucc 12312871321,
    Int.ofNat 66020424759, Int.negSucc 22712595626, Int.ofNat 53971650533, Int.ofNat 16600009368, Int.negSucc 17357289058, Int.ofNat 51776671366, Int.negSucc 54726611154, Int.negSucc 3887222538,
    Int.ofNat 6006070215, Int.negSucc 88139497414, Int.ofNat 45638359278, Int.negSucc 25958729644, Int.negSucc 12667029380, Int.ofNat 74428122343, Int.negSucc 3703801795, Int.ofNat 14903874226,
    Int.ofNat 7073666890, Int.negSucc 17067508605, Int.negSucc 59382734907, Int.negSucc 11765910016, Int.ofNat 58677896537, Int.negSucc 25429026794, Int.ofNat 38140198662, Int.ofNat 48768085352,
    Int.negSucc 105587705743, Int.negSucc 26162762954, Int.ofNat 82053195006, Int.ofNat 10574480805, Int.negSucc 33274232245, Int.negSucc 14997389001, Int.ofNat 8841781838, Int.ofNat 16985367760,
    Int.ofNat 1355450602, Int.negSucc 8123415924, Int.negSucc 5014597123, Int.negSucc 883146617, Int.ofNat 1338245546, Int.ofNat 1280456231, Int.ofNat 604858771, Int.ofNat 224418557,
    Int.ofNat 47821843, Int.ofNat 8355516, Int.negSucc 97764, Int.negSucc 332586, Int.negSucc 120462, Int.negSucc 25799, Int.negSucc 4509, Int.negSucc 1941,
    Int.negSucc 1192, Int.negSucc 584, Int.negSucc 290, Int.negSucc 48, Int.negSucc 17, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28322495551, Int.negSucc 75078562304, Int.ofNat 57013234619, Int.negSucc 73353365770, Int.ofNat 57077005166, Int.negSucc 67640747593, Int.ofNat 54001417161, Int.negSucc 54274522655,
    Int.ofNat 44386024273, Int.negSucc 30550720529, Int.ofNat 27094903238, Int.ofNat 1081978781, Int.ofNat 7129744372, Int.ofNat 29187779065, Int.negSucc 3509247429, Int.ofNat 36318308665,
    Int.ofNat 4993433216, Int.ofNat 15043142025, Int.ofNat 21540701408, Int.negSucc 13106207346, Int.ofNat 11494341490, Int.negSucc 11931443429, Int.negSucc 35198346998, Int.ofNat 11250553694,
    Int.negSucc 53879198538, Int.ofNat 5238881790, Int.ofNat 3328639660, Int.negSucc 5977785906, Int.ofNat 40533639612, Int.ofNat 26242004881, Int.ofNat 13323875723, Int.negSucc 17838462636,
    Int.ofNat 13177414405, Int.negSucc 68625847321, Int.negSucc 35872082949, Int.ofNat 82074677627, Int.negSucc 35215006692, Int.ofNat 34315377369, Int.ofNat 79388777829, Int.negSucc 117224545455,
    Int.negSucc 53780321343, Int.ofNat 87475000538, Int.ofNat 29674261433, Int.negSucc 28694806014, Int.negSucc 27378119501, Int.ofNat 1894956324, Int.ofNat 22272893558, Int.ofNat 6224660820,
    Int.negSucc 7968670907, Int.negSucc 6806733308, Int.negSucc 2160076230, Int.ofNat 1213686695, Int.ofNat 1532847630, Int.ofNat 804998784, Int.ofNat 319936989, Int.ofNat 72563212,
    Int.ofNat 13696294, Int.ofNat 122191, Int.negSucc 469339, Int.negSucc 187622, Int.negSucc 41505, Int.negSucc 6627, Int.negSucc 2202, Int.negSucc 1375,
    Int.negSucc 845, Int.negSucc 451, Int.negSucc 85, Int.negSucc 33, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21393886428, Int.ofNat 35138192344, Int.negSucc 39915072716, Int.ofNat 31382889244, Int.negSucc 31063263018, Int.ofNat 23778091474, Int.negSucc 16028556968, Int.ofNat 12941490659,
    Int.ofNat 3970217255, Int.ofNat 1437431228, Int.ofNat 24596007879, Int.negSucc 5760401135, Int.ofNat 38045957301, Int.negSucc 3674083506, Int.ofNat 36417323798, Int.ofNat 6456752592,
    Int.ofNat 18909429780, Int.ofNat 12159264502, Int.negSucc 3655067051, Int.negSucc 1854601348, Int.negSucc 16698490511, Int.negSucc 29233237648, Int.negSucc 15700596106, Int.negSucc 35648683952,
    Int.negSucc 175205907, Int.negSucc 6316496262, Int.ofNat 31498773767, Int.ofNat 25419737648, Int.ofNat 28023668978, Int.ofNat 41497614370, Int.negSucc 60487868039, Int.ofNat 16481092626,
    Int.negSucc 53496724002, Int.negSucc 70835430601, Int.ofNat 107880637499, Int.negSucc 16250194108, Int.ofNat 13348930675, Int.ofNat 89171788642, Int.negSucc 115824120387, Int.negSucc 71911710148,
    Int.ofNat 86197314849, Int.ofNat 44871499271, Int.negSucc 20207625375, Int.negSucc 37657956305, Int.negSucc 7192638217, Int.ofNat 26019665577, Int.ofNat 11676079104, Int.negSucc 6884222572,
    Int.negSucc 8443708965, Int.negSucc 3691000705, Int.ofNat 925100543, Int.ofNat 1753237139, Int.ofNat 1028263532, Int.ofNat 437022742, Int.ofNat 105019739, Int.ofNat 21220112,
    Int.ofNat 543625, Int.negSucc 632048, Int.negSucc 280005, Int.negSucc 64960, Int.negSucc 10180, Int.negSucc 2375, Int.negSucc 1417, Int.negSucc 1153,
    Int.negSucc 663, Int.negSucc 146, Int.negSucc 61, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5195270116, Int.ofNat 31037190253, Int.negSucc 11026076440, Int.ofNat 36106271562, Int.negSucc 12367068203, Int.ofNat 44751871458, Int.negSucc 12726026367, Int.ofNat 53593645612,
    Int.negSucc 9593505804, Int.ofNat 57185905144, Int.negSucc 915125236, Int.ofNat 49215946731, Int.ofNat 12191711136, Int.ofNat 26129753047, Int.ofNat 22538240177, Int.negSucc 7565406142,
    Int.ofNat 18135176037, Int.negSucc 36553054665, Int.negSucc 7494655761, Int.negSucc 40460147789, Int.negSucc 40438222790, Int.negSucc 9112910785, Int.negSucc 47663021566, Int.ofNat 40098083037,
    Int.negSucc 9050625274, Int.ofNat 55206575936, Int.ofNat 49541805379, Int.negSucc 12769182404, Int.ofNat 63662571985, Int.negSucc 93637881755, Int.negSucc 15310097321, Int.negSucc 10790454905,
    Int.negSucc 89805015156, Int.ofNat 122352232061, Int.ofNat 19042283508, Int.negSucc 18100518878, Int.ofNat 76561806889, Int.negSucc 104934431275, Int.negSucc 75533578764, Int.ofNat 82551362970,
    Int.ofNat 52527878641, Int.negSucc 11496522389, Int.negSucc 44273532551, Int.negSucc 16422862263, Int.ofNat 28009802325, Int.ofNat 16951600538, Int.negSucc 5069714055, Int.negSucc 9764643643,
    Int.negSucc 5348564169, Int.ofNat 485197987, Int.ofNat 1921434026, Int.ofNat 1262962067, Int.ofNat 572731062, Int.ofNat 145200368, Int.ofNat 31183741, Int.ofNat 1230138,
    Int.negSucc 813184, Int.negSucc 400495, Int.negSucc 98080, Int.negSucc 15838, Int.negSucc 2510, Int.negSucc 1254, Int.negSucc 1474, Int.negSucc 920,
    Int.negSucc 241, Int.negSucc 106, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 30801219015, Int.ofNat 9890896606, Int.ofNat 60032757168, Int.ofNat 13215681351, Int.ofNat 54492429941, Int.ofNat 19770631879, Int.ofNat 42818342553, Int.ofNat 28681246505,
    Int.ofNat 22704770127, Int.ofNat 37066302867, Int.negSucc 5905777048, Int.ofNat 39007593051, Int.negSucc 37537175714, Int.ofNat 26584074975, Int.negSucc 59127694664, Int.negSucc 4587175547,
    Int.negSucc 53514375553, Int.negSucc 45660989088, Int.negSucc 12108418850, Int.negSucc 69255889810, Int.ofNat 47278070621, Int.negSucc 44055096866, Int.ofNat 75448998445, Int.ofNat 27631407967,
    Int.ofNat 25397498349, Int.ofNat 84341188556, Int.negSucc 74129379603, Int.ofNat 48368607739, Int.negSucc 89386211085, Int.negSucc 60478831473, Int.ofNat 47755630652, Int.negSucc 78345121039,
    Int.ofNat 114954334288, Int.ofNat 51060863413, Int.negSucc 52870678585, Int.ofNat 49728081905, Int.negSucc 86559636633, Int.negSucc 65178897727, Int.ofNat 79607244484, Int.ofNat 51318827581,
    Int.negSucc 6134301783, Int.negSucc 46621349411, Int.negSucc 23656104039, Int.ofNat 28509353896, Int.ofNat 21306951813, Int.negSucc 2926714510, Int.negSucc 10679000865, Int.negSucc 6971219452,
    Int.negSucc 60839154, Int.ofNat 2026167582, Int.ofNat 1494537557, Int.ofNat 720999258, Int.ofNat 192026241, Int.ofNat 43577513, Int.ofNat 2226571, Int.negSucc 1001236,
    Int.negSucc 549670, Int.negSucc 142169, Int.negSucc 24220, Int.negSucc 2740, Int.negSucc 857, Int.negSucc 1755, Int.negSucc 1200, Int.negSucc 381,
    Int.negSucc 176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26967596897, Int.negSucc 32222805243, Int.ofNat 53496725820, Int.negSucc 38430221637, Int.ofNat 51398680752, Int.negSucc 49696267575, Int.ofNat 45314177028, Int.negSucc 62949065676,
    Int.ofNat 31708587958, Int.negSucc 72137852337, Int.ofNat 7260107471, Int.negSucc 68172735018, Int.negSucc 27778455935, Int.negSucc 41977880308, Int.negSucc 64662264268, Int.ofNat 7667165080,
    Int.negSucc 83538331065, Int.ofNat 63838411655, Int.negSucc 61033552201, Int.ofNat 89203799687, Int.ofNat 6806591918, Int.ofNat 47635885921, Int.ofNat 79785768585, Int.negSucc 48609854309,
    Int.ofNat 86177659397, Int.negSucc 109614694130, Int.negSucc 905219342, Int.negSucc 39012162116, Int.negSucc 88061675917, Int.ofNat 98747325385, Int.negSucc 43030784411, Int.ofNat 81595112674,
    Int.ofNat 65652284909, Int.negSucc 82714612819, Int.ofNat 21209817900, Int.negSucc 61093234647, Int.negSucc 46053926803, Int.ofNat 77341051606, Int.ofNat 42215764758, Int.negSucc 6039893106,
    Int.negSucc 44874677235, Int.negSucc 27243857069, Int.ofNat 28059658503, Int.ofNat 24159874403, Int.negSucc 959088119, Int.negSucc 11178590091, Int.negSucc 8389459770, Int.negSucc 640448341,
    Int.ofNat 2068292070, Int.ofNat 1707425140, Int.ofNat 872859687, Int.ofNat 243167075, Int.ofNat 58021504, Int.ofNat 3540226, Int.negSucc 1182303, Int.negSucc 725041,
    Int.negSucc 197432, Int.negSucc 35683, Int.negSucc 3284, Int.negSucc 271, Int.negSucc 1922, Int.negSucc 1459, Int.negSucc 578, Int.negSucc 282,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35903131360, Int.negSucc 6482316427, Int.negSucc 70012486853, Int.negSucc 13644710343, Int.negSucc 63656033716, Int.negSucc 27948942004, Int.negSucc 50072452477, Int.negSucc 48470908712,
    Int.negSucc 25961303840, Int.negSucc 71681886349, Int.ofNat 10143514698, Int.negSucc 89535017115, Int.ofNat 53738549096, Int.negSucc 89242921593, Int.ofNat 90173748062, Int.negSucc 58078104115,
    Int.ofNat 95491233304, Int.ofNat 4537722455, Int.ofNat 49494098099, Int.ofNat 72941170210, Int.negSucc 38117816754, Int.ofNat 97471897148, Int.negSucc 108661037213, Int.ofNat 43141558809,
    Int.negSucc 84435862553, Int.negSucc 52398707266, Int.ofNat 36409017918, Int.negSucc 83002768250, Int.ofNat 117368334879, Int.negSucc 3214753406, Int.ofNat 28237043511, Int.ofNat 61057645357,
    Int.negSucc 98445936933, Int.ofNat 1225916886, Int.negSucc 29858230496, Int.negSucc 25534820650, Int.ofNat 73080203086, Int.ofNat 27892522340, Int.negSucc 10736530376, Int.negSucc 39621169372,
    Int.negSucc 26487580635, Int.ofNat 27172127049, Int.ofNat 25178660878, Int.ofNat 363171186, Int.negSucc 11320116301, Int.negSucc 9452696410, Int.negSucc 1166510351, Int.ofNat 2060625332,
    Int.ofNat 1887070868, Int.ofNat 1017236995, Int.ofNat 295103827, Int.ofNat 73712977, Int.ofNat 5124727, Int.negSucc 1342477, Int.negSucc 920577, Int.negSucc 262580,
    Int.negSucc 50125, Int.negSucc 4409, Int.ofNat 382, Int.negSucc 1894, Int.negSucc 1637, Int.negSucc 844, Int.negSucc 434, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46749366827, Int.ofNat 43744051071, Int.negSucc 94597827245, Int.ofNat 51565397448, Int.negSucc 96883805315, Int.ofNat 66166075168, Int.negSucc 97221110026, Int.ofNat 84568207908,
    Int.negSucc 90328276177, Int.ofNat 100451223293, Int.negSucc 69697177292, Int.ofNat 103373869953, Int.negSucc 30691322758, Int.ofNat 80876902584, Int.ofNat 23599790657, Int.ofNat 26065373215,
    Int.ofNat 76164210421, Int.negSucc 49753573961, Int.ofNat 97139696111, Int.negSucc 108451501067, Int.ofNat 61807714680, Int.negSucc 99328794428, Int.negSucc 17287566567, Int.negSucc 7713129372,
    Int.negSucc 76840022788, Int.ofNat 95645790118, Int.negSucc 53438745391, Int.ofNat 92173745961, Int.ofNat 24514640199, Int.negSucc 28565368841, Int.ofNat 45741957342, Int.negSucc 93292988763,
    Int.negSucc 6733485866, Int.ofNat 2622536630, Int.negSucc 10210176873, Int.ofNat 63764035221, Int.ofNat 11938100110, Int.negSucc 17712311069, Int.negSucc 31606948068, Int.negSucc 21789968996,
    Int.ofNat 26077431307, Int.ofNat 24304661948, Int.ofNat 733563985, Int.negSucc 11186902971, Int.negSucc 10050676513, Int.negSucc 1555048418, Int.ofNat 2024104170, Int.ofNat 2021623174,
    Int.ofNat 1142241230, Int.ofNat 343460257, Int.ofNat 89456309, Int.ofNat 6872403, Int.negSucc 1470414, Int.negSucc 1126583, Int.negSucc 334693, Int.negSucc 66891,
    Int.negSucc 6338, Int.ofNat 902, Int.negSucc 1601, Int.negSucc 1664, Int.negSucc 1182, Int.negSucc 641, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52258071217, Int.negSucc 57264480245, Int.ofNat 103322611244, Int.negSucc 50296481578, Int.ofNat 98615532745, Int.negSucc 35394200049, Int.ofNat 87178368828, Int.negSucc 11439356086,
    Int.ofNat 64475884521, Int.ofNat 21069694800, Int.ofNat 26762608626, Int.ofNat 57432378807, Int.negSucc 24839471395, Int.ofNat 86567845351, Int.negSucc 79084719407, Int.ofNat 92247112051,
    Int.negSucc 112260357334, Int.ofNat 61484933189, Int.negSucc 96355118807, Int.negSucc 282249667, Int.negSucc 22760994686, Int.negSucc 59014108868, Int.ofNat 70391633871, Int.negSucc 68497597110,
    Int.ofNat 104858550819, Int.negSucc 18287339326, Int.ofNat 34806526919, Int.ofNat 35784692614, Int.negSucc 68108425621, Int.ofNat 30291699722, Int.negSucc 67630595818, Int.negSucc 6083985444,
    Int.ofNat 29164279157, Int.negSucc 3531791362, Int.ofNat 48415755422, Int.negSucc 1963520114, Int.negSucc 23646217552, Int.negSucc 21715417466, Int.negSucc 14479036207, Int.ofNat 24649922720,
    Int.ofNat 21727533693, Int.ofNat 91552907, Int.negSucc 10847531434, Int.negSucc 10126247865, Int.negSucc 1743277250, Int.ofNat 1981277339, Int.ofNat 2102963565, Int.ofNat 1236742341,
    Int.ofNat 383578164, Int.ofNat 103789935, Int.ofNat 8620199, Int.negSucc 1559389, Int.negSucc 1330066, Int.negSucc 409361, Int.negSucc 84813, Int.negSucc 9164,
    Int.ofNat 1066, Int.negSucc 1006, Int.negSucc 1471, Int.negSucc 1591, Int.negSucc 910, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24994419614, Int.negSucc 5344619503, Int.ofNat 53095318582, Int.negSucc 14392701768, Int.ofNat 61802411483, Int.negSucc 32156501621, Int.ofNat 74004327565, Int.negSucc 57050883594,
    Int.ofNat 85483777468, Int.negSucc 84588275868, Int.ofNat 89590922785, Int.negSucc 105761499657, Int.ofNat 78405311485, Int.negSucc 107303817982, Int.ofNat 46678455840, Int.negSucc 76606381393,
    Int.negSucc 1627563328, Int.negSucc 12776894536, Int.negSucc 48390874037, Int.ofNat 60971516984, Int.negSucc 66538106647, Int.ofNat 98579424575, Int.negSucc 40835648495, Int.ofNat 62613335304,
    Int.ofNat 8887906294, Int.negSucc 25245074817, Int.ofNat 36141268020, Int.negSucc 76877813773, Int.ofNat 20054704204, Int.negSucc 30587350898, Int.negSucc 3572598968, Int.ofNat 43261569753,
    Int.negSucc 4865551949, Int.ofNat 29207378504, Int.negSucc 10880776116, Int.negSucc 25880441045, Int.negSucc 11081088280, Int.negSucc 6384610802, Int.ofNat 22534996591, Int.ofNat 17837389662,
    Int.negSucc 1366486569, Int.negSucc 10329894597, Int.negSucc 9679452308, Int.negSucc 1703220261, Int.ofNat 1949223650, Int.ofNat 2127013953, Int.ofNat 1291937469, Int.ofNat 411238365,
    Int.ofNat 115198501, Int.ofNat 10171091, Int.negSucc 1608252, Int.negSucc 1515708, Int.negSucc 481124, Int.negSucc 102403, Int.negSucc 12755, Int.ofNat 700,
    Int.negSucc 130, Int.negSucc 1012, Int.negSucc 2060, Int.negSucc 1240, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 50914259823, Int.ofNat 83400399407, Int.negSucc 102664455354, Int.ofNat 81702250313, Int.negSucc 104154855921, Int.ofNat 76826395005, Int.negSucc 103227615493, Int.ofNat 66158002602,
    Int.negSucc 94940026177, Int.ofNat 46915618531, Int.negSucc 73562779652, Int.ofNat 18074333802, Int.negSucc 35446237433, Int.negSucc 16942282093, Int.ofNat 16143083350, Int.negSucc 48323087515,
    Int.ofNat 66367835438, Int.negSucc 61796865997, Int.ofNat 90088677291, Int.negSucc 47085549976, Int.ofNat 65809516817, Int.negSucc 9880608681, Int.ofNat 201983942, Int.ofNat 25061196868,
    Int.negSucc 59304619132, Int.ofNat 32260230078, Int.negSucc 56696894898, Int.ofNat 13527922913, Int.ofNat 3964460299, Int.negSucc 4455603203, Int.ofNat 42780490085, Int.negSucc 10293260513,
    Int.ofNat 10522956117, Int.negSucc 13416234215, Int.negSucc 23460822852, Int.negSucc 1115592346, Int.ofNat 691765421, Int.ofNat 19403603940, Int.ofNat 13166430960, Int.negSucc 3248864648,
    Int.negSucc 9621172879, Int.negSucc 8764725288, Int.negSucc 1447334516, Int.ofNat 1934302540, Int.ofNat 2093512533, Int.ofNat 1302619206, Int.ofNat 423376311, Int.ofNat 122370453,
    Int.ofNat 11328224, Int.negSucc 1620962, Int.negSucc 1667513, Int.negSucc 544093, Int.negSucc 118141, Int.negSucc 16732, Int.negSucc 246, Int.ofNat 944,
    Int.negSucc 284, Int.negSucc 2564, Int.negSucc 1626, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11425740646, Int.negSucc 48613385860, Int.ofNat 20118071659, Int.negSucc 42037013321, Int.ofNat 11879701890, Int.negSucc 28284175137, Int.negSucc 1717563065, Int.negSucc 6846457491,
    Int.negSucc 19604975755, Int.ofNat 21281909361, Int.negSucc 38799911836, Int.ofNat 51715689626, Int.negSucc 53791501928, Int.ofNat 75338342425, Int.negSucc 57421535838, Int.ofNat 79637051820,
    Int.negSucc 44303891536, Int.ofNat 55051604410, Int.negSucc 16147894585, Int.ofNat 5690671127, Int.ofNat 15060390590, Int.negSucc 43537213060, Int.ofNat 32070225658, Int.negSucc 57422586230,
    Int.ofNat 26075431057, Int.negSucc 22924206021, Int.ofNat 6403960959, Int.ofNat 24759507274, Int.negSucc 9462658891, Int.ofNat 31220367899, Int.negSucc 14817597704, Int.negSucc 3270898003,
    Int.negSucc 10135609501, Int.negSucc 17329617278, Int.ofNat 6709511207, Int.ofNat 5453285863, Int.ofNat 15198116415, Int.ofNat 8318449268, Int.negSucc 5081470659, Int.negSucc 8691582957,
    Int.negSucc 7482928936, Int.negSucc 1024838095, Int.ofNat 1930540745, Int.ofNat 2005567786, Int.ofNat 1267915430, Int.ofNat 418627765, Int.ofNat 124441739, Int.ofNat 11934197,
    Int.negSucc 1604820, Int.negSucc 1771007, Int.negSucc 592665, Int.negSucc 130727, Int.negSucc 20524, Int.negSucc 1649, Int.ofNat 2074, Int.ofNat 657,
    Int.negSucc 3069, Int.negSucc 2051, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 23875213664, Int.negSucc 42151603463, Int.ofNat 49937377914, Int.negSucc 44823362931, Int.ofNat 55948539656, Int.negSucc 49234511223, Int.ofNat 63983073284, Int.negSucc 53425607768,
    Int.ofNat 70680517763, Int.negSucc 54441326503, Int.ofNat 71124418957, Int.negSucc 48889394081, Int.ofNat 59928877563, Int.negSucc 34409226527, Int.ofNat 34114632673, Int.negSucc 11915802697,
    Int.negSucc 2607180565, Int.ofNat 12664384292, Int.negSucc 37005167528, Int.ofNat 29534004674, Int.negSucc 50224784557, Int.ofNat 30528081520, Int.negSucc 31527374866, Int.ofNat 16160280176,
    Int.ofNat 6002803788, Int.negSucc 3135957683, Int.ofNat 28650582000, Int.negSucc 15214463652, Int.ofNat 15655488924, Int.negSucc 14894898644, Int.negSucc 9917022590, Int.negSucc 3336715169,
    Int.negSucc 9686747010, Int.ofNat 11281238548, Int.ofNat 7393249674, Int.ofNat 10245524240, Int.ofNat 3881773956, Int.negSucc 6436219113, Int.negSucc 7528750033, Int.negSucc 5968922031,
    Int.negSucc 509979898, Int.ofNat 1922151649, Int.ofNat 1869237540, Int.ofNat 1191377332, Int.ofNat 397573685, Int.ofNat 121163901, Int.ofNat 11904971, Int.negSucc 1567906,
    Int.negSucc 1815610, Int.negSucc 622226, Int.negSucc 139248, Int.negSucc 23494, Int.negSucc 3222, Int.ofNat 3079, Int.ofNat 1705, Int.negSucc 3534,
    Int.negSucc 2487, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23717623042, Int.ofNat 58362352507, Int.negSucc 46685300165, Int.ofNat 56349238601, Int.negSucc 44102621147, Int.ofNat 51420323029, Int.negSucc 38799705011, Int.ofNat 42073409424,
    Int.negSucc 29708687542, Int.ofNat 26948198706, Int.negSucc 16287252368, Int.ofNat 6116265457, Int.ofNat 514236315, Int.negSucc 17339294636, Int.ofNat 17458229116, Int.negSucc 36500713716,
    Int.ofNat 29264785822, Int.negSucc 42369969495, Int.ofNat 30724198440, Int.negSucc 29464679121, Int.ofNat 20306046607, Int.negSucc 3058975262, Int.ofNat 2765519391, Int.ofNat 19444339263,
    Int.negSucc 12506582094, Int.ofNat 20666122054, Int.negSucc 17343361357, Int.ofNat 2886187399, Int.negSucc 9980177723, Int.negSucc 10043103886, Int.ofNat 3871673595, Int.negSucc 2915993001,
    Int.ofNat 12248426299, Int.ofNat 6815194508, Int.ofNat 5186719369, Int.ofNat 332555831, Int.negSucc 7036556221, Int.negSucc 6165421757, Int.negSucc 4374814017, Int.ofNat 14439958,
    Int.ofNat 1889199932, Int.ofNat 1693193745, Int.ofNat 1080414617, Int.ofNat 362625705, Int.ofNat 112952026, Int.ofNat 11248476, Int.negSucc 1516546, Int.negSucc 1796597,
    Int.negSucc 629758, Int.negSucc 143196, Int.negSucc 25116, Int.negSucc 4585, Int.ofNat 3782, Int.ofNat 2708, Int.negSucc 3913, Int.negSucc 2902,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2683304458, Int.negSucc 8843368436, Int.ofNat 3626554580, Int.negSucc 5990097259, Int.negSucc 1511574375, Int.negSucc 385231937, Int.negSucc 9655987749, Int.ofNat 7558920177,
    Int.negSucc 19715685004, Int.ofNat 16774063580, Int.negSucc 29453824375, Int.ofNat 25244938144, Int.negSucc 35394371488, Int.ofNat 30109189780, Int.negSucc 33685134707, Int.ofNat 28515470375,
    Int.negSucc 22312982946, Int.ofNat 19278031356, Int.negSucc 3980778518, Int.ofNat 4572007972, Int.ofNat 12879899661, Int.negSucc 9866732719, Int.ofNat 18226379726, Int.negSucc 17214761732,
    Int.ofNat 9341731944, Int.negSucc 13822021245, Int.negSucc 3628500039, Int.negSucc 2326706479, Int.negSucc 6378599705, Int.ofNat 8805970547, Int.ofNat 1380045030, Int.ofNat 10168398779,
    Int.ofNat 4604317195, Int.ofNat 762926690, Int.negSucc 2048973380, Int.negSucc 6810978250, Int.negSucc 4687464991, Int.negSucc 2849848554, Int.ofNat 473963027, Int.ofNat 1814360020,
    Int.ofNat 1488345039, Int.ofNat 945191856, Int.ofNat 317582838, Int.ofNat 100800093, Int.ofNat 10062254, Int.negSucc 1453657, Int.negSucc 1716061, Int.negSucc 614301,
    Int.negSucc 142400, Int.negSucc 25116, Int.negSucc 5380, Int.ofNat 4052, Int.ofNat 3503, Int.negSucc 4169, Int.negSucc 3257, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11730278763, Int.negSucc 27691249577, Int.ofNat 24069204420, Int.negSucc 28509355045, Int.ofNat 25672538876, Int.negSucc 29593977766, Int.ofNat 27589340158, Int.negSucc 29864793017,
    Int.ofNat 28682790112, Int.negSucc 27868993547, Int.ofNat 27499171648, Int.negSucc 22245016400, Int.ofNat 22688314438, Int.negSucc 12589808617, Int.ofNat 13756010393, Int.negSucc 485689346,
    Int.ofNat 1918483993, Int.ofNat 10133691181, Int.negSucc 9553149159, Int.ofNat 14435385956, Int.negSucc 16243737115, Int.ofNat 10227514070, Int.negSucc 14924161673, Int.ofNat 1246428641,
    Int.negSucc 6192371135, Int.negSucc 4393703814, Int.ofNat 4659727977, Int.negSucc 2106098239, Int.ofNat 10166787571, Int.ofNat 2827742260, Int.ofNat 6294111385, Int.ofNat 1853796606,
    Int.negSucc 2435827782, Int.negSucc 3220425512, Int.negSucc 5883875473, Int.negSucc 3218950264, Int.negSucc 1519686990, Int.ofNat 815679433, Int.ofNat 1688472914, Int.ofNat 1267213090,
    Int.ofNat 797190128, Int.ofNat 266968969, Int.ofNat 86087276, Int.ofNat 8510987, Int.negSucc 1378549, Int.negSucc 1582534, Int.negSucc 577174, Int.negSucc 136956,
    Int.negSucc 23557, Int.negSucc 5390, Int.ofNat 3833, Int.ofNat 3949, Int.negSucc 4273, Int.negSucc 3518, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9524382610, Int.ofNat 23597209676, Int.negSucc 18493548342, Int.ofNat 22736853992, Int.negSucc 16727229586, Int.ofNat 20748551128, Int.negSucc 13514856153, Int.ofNat 17202012921,
    Int.negSucc 8691712757, Int.ofNat 11733812580, Int.negSucc 2488281866, Int.ofNat 4401548776, Int.ofNat 4133144958, Int.negSucc 3927004552, Int.ofNat 9397223394, Int.negSucc 11387283098,
    Int.ofNat 11256648599, Int.negSucc 15475447373, Int.ofNat 8690623668, Int.negSucc 14156338310, Int.ofNat 3114301784, Int.negSucc 7410581761, Int.negSucc 1678023933, Int.ofNat 1796425703,
    Int.negSucc 2265920842, Int.ofNat 8388516087, Int.ofNat 607868835, Int.ofNat 8280846392, Int.ofNat 2119466439, Int.ofNat 2100449586, Int.negSucc 505265782, Int.negSucc 4148729558,
    Int.negSucc 3359168800, Int.negSucc 4513868986, Int.negSucc 1891455867, Int.negSucc 469423235, Int.ofNat 1015001871, Int.ofNat 1513220199, Int.ofNat 1042938471, Int.ofNat 647689803,
    Int.ofNat 215306484, Int.ofNat 70326483, Int.ofNat 6790859, Int.negSucc 1288247, Int.negSucc 1409372, Int.negSucc 521891, Int.negSucc 127206, Int.negSucc 20804,
    Int.negSucc 4611, Int.ofNat 3165, Int.ofNat 3968, Int.negSucc 4213, Int.negSucc 3655, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1798341396, Int.negSucc 272988385, Int.ofNat 2937244990, Int.ofNat 690899311, Int.ofNat 985397123, Int.ofNat 2491410377, Int.negSucc 2136339356, Int.ofNat 4820556765,
    Int.negSucc 6094262696, Int.ofNat 7126914569, Int.negSucc 10207483292, Int.ofNat 8634078529, Int.negSucc 13393613446, Int.ofNat 8552613012, Int.negSucc 14339833380, Int.ofNat 6528611848,
    Int.negSucc 12007627564, Int.ofNat 3147112325, Int.negSucc 6391355839, Int.ofNat 1918681, Int.ofNat 878435901, Int.negSucc 1181707887, Int.ofNat 6749202178, Int.negSucc 137324412,
    Int.ofNat 8222538632, Int.ofNat 1192391193, Int.ofNat 4603120058, Int.ofNat 451817508, Int.negSucc 1219457349, Int.negSucc 1940689090, Int.negSucc 4484037048, Int.negSucc 2788875648,
    Int.negSucc 3005576026, Int.negSucc 810708593, Int.ofNat 265353699, Int.ofNat 1075257129, Int.ofNat 1300390228, Int.ofNat 827979195, Int.ofNat 506433571, Int.ofNat 166482418,
    Int.ofNat 54917132, Int.ofNat 5091154, Int.negSucc 1179788, Int.negSucc 1212382, Int.negSucc 453721, Int.negSucc 113777, Int.negSucc 17411, Int.negSucc 3254,
    Int.ofNat 2169, Int.ofNat 3557, Int.negSucc 3997, Int.negSucc 3655, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3319316613, Int.negSucc 11114631978, Int.ofNat 6724308920, Int.negSucc 11569243121, Int.ofNat 6915950044, Int.negSucc 12285381983, Int.ofNat 7027566095, Int.negSucc 12875843599,
    Int.ofNat 6793478055, Int.negSucc 12788644060, Int.ofNat 5962513059, Int.negSucc 11419206178, Int.ofNat 4452126371, Int.negSucc 8348493580, Int.ofNat 2509476541, Int.negSucc 3683597662,
    Int.ofNat 739175643, Int.ofNat 1652978641, Int.negSucc 169274906, Int.ofNat 5970620434, Int.negSucc 1983769, Int.ofNat 7456391020, Int.ofNat 555616233, Int.ofNat 5335719028,
    Int.ofNat 319221569, Int.ofNat 847007902, Int.negSucc 1084836072, Int.negSucc 3066984254, Int.negSucc 2365559833, Int.negSucc 3825899994, Int.negSucc 1877457698, Int.negSucc 1625804360,
    Int.negSucc 33204617, Int.ofNat 697128177, Int.ofNat 1021340914, Int.ofNat 1068407007, Int.ofNat 632752617, Int.ofNat 380680089, Int.ofNat 123323179, Int.ofNat 40955884,
    Int.ofNat 3563041, Int.negSucc 1052547, Int.negSucc 1007368, Int.negSucc 378929, Int.negSucc 97634, Int.negSucc 13953, Int.negSucc 1672, Int.ofNat 1017,
    Int.ofNat 2793, Int.negSucc 3648, Int.negSucc 3518, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7820596487, Int.ofNat 9954100894, Int.negSucc 15365635116, Int.ofNat 9466386038, Int.negSucc 14468083221, Int.ofNat 8438544802, Int.negSucc 12764788552, Int.ofNat 6816682403,
    Int.negSucc 10049202210, Int.ofNat 4637634144, Int.negSucc 6244393583, Int.ofNat 2129840610, Int.negSucc 1592215146, Int.negSucc 246024282, Int.ofNat 3200889788, Int.negSucc 1906653516,
    Int.ofNat 6998198941, Int.negSucc 2442951479, Int.ofNat 8577939598, Int.negSucc 1971798389, Int.ofNat 7274852813, Int.negSucc 1208665347, Int.ofNat 3617817699, Int.negSucc 971473190,
    Int.negSucc 583574752, Int.negSucc 1365023586, Int.negSucc 3119546780, Int.negSucc 1568795882, Int.negSucc 2917103170, Int.negSucc 840767079, Int.negSucc 972617760, Int.ofNat 330603307,
    Int.ofNat 593732566, Int.ofNat 797842484, Int.ofNat 745508345, Int.ofNat 441095482, Int.ofNat 263139722, Int.ofNat 86320957, Int.ofNat 29281775, Int.ofNat 2575455,
    Int.negSucc 788667, Int.negSucc 774021, Int.negSucc 295675, Int.negSucc 80366, Int.negSucc 12068, Int.ofNat 1361, Int.negSucc 2010, Int.ofNat 4301,
    Int.negSucc 3203, Int.negSucc 3257, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r0_e0_M : List (List Int) := c2_LL_6_r0_e0_p0 ++ c2_LL_6_r0_e0_p1 ++ c2_LL_6_r0_e0_p2 ++ c2_LL_6_r0_e0_p3 ++ c2_LL_6_r0_e0_p4 ++ c2_LL_6_r0_e0_p5 ++ c2_LL_6_r0_e0_p6
private def c2_LL_6_r0_e0 : List (List Int) × Nat := (c2_LL_6_r0_e0_M, 95065191244871352)
private def c2_LL_6_r0 : List (List (List Int) × Nat) := [c2_LL_6_r0_e0]

private def c2_LL_6_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 51167928440582758, Int.negSucc 77383618835952176, Int.ofNat 18075484705376351, Int.ofNat 40485174465452283, Int.negSucc 68597793391233644, Int.ofNat 60122354386208630, Int.negSucc 31067555916561510, Int.ofNat 3369756487377619,
    Int.ofNat 10558093162657679, Int.negSucc 11462876140241307, Int.ofNat 6674031898380339, Int.negSucc 2276905844663942, Int.ofNat 211899853900106, Int.ofNat 233282679317488, Int.negSucc 147855212996814, Int.ofNat 46927149922971,
    Int.negSucc 9655825146564, Int.ofNat 1303387367016, Int.ofNat 2546427777, Int.ofNat 2443193699, Int.negSucc 12678100878, Int.negSucc 155251913, Int.negSucc 1298252946, Int.ofNat 8353418270,
    Int.negSucc 3192312727, Int.negSucc 8451335057, Int.negSucc 3370702194, Int.negSucc 14914313938, Int.ofNat 245284827, Int.ofNat 2904760226, Int.negSucc 1320567795, Int.ofNat 18218294066,
    Int.ofNat 4771303225, Int.negSucc 4486431954, Int.ofNat 7953720578, Int.negSucc 15529503353, Int.negSucc 16775057674, Int.ofNat 16123535523, Int.ofNat 325832918, Int.negSucc 10820061095,
    Int.ofNat 24858981680, Int.ofNat 11789139040, Int.negSucc 35127760477, Int.negSucc 14827622735, Int.ofNat 29245433482, Int.ofNat 14261388553, Int.negSucc 18744165912, Int.negSucc 10429748245,
    Int.ofNat 10988008149, Int.ofNat 6380626119, Int.negSucc 6604283849, Int.negSucc 4080144208, Int.ofNat 3973319358, Int.ofNat 3514935161, Int.negSucc 1793983342, Int.negSucc 3397132480,
    Int.negSucc 448109265, Int.ofNat 2205745593, Int.ofNat 1927589251, Int.ofNat 203725373, Int.negSucc 966402573, Int.negSucc 1032117670, Int.negSucc 513558191, Int.negSucc 37375086,
    Int.ofNat 179514208, Int.ofNat 195976004, Int.ofNat 134409230, Int.ofNat 72281012, Int.ofNat 32467353, Int.ofNat 12666783, Int.ofNat 4350622, Int.ofNat 1339042,
    Int.ofNat 370374, Int.ofNat 92988, Int.ofNat 21118, Int.ofNat 4337, Int.ofNat 790, Int.ofNat 121, Int.ofNat 13, Int.negSucc 0
],
  [
    Int.negSucc 27072278716531463, Int.ofNat 19788661347700443, Int.ofNat 59092587269480749, Int.negSucc 128893357006127149, Int.ofNat 147030133606270305, Int.negSucc 109927233915423116, Int.ofNat 48062264045801938, Int.ofNat 2343864074431692,
    Int.negSucc 24052093101901329, Int.ofNat 22347739220061704, Int.negSucc 11979314725045846, Int.ofNat 3661934205935067, Int.negSucc 100917057629260, Int.negSucc 511783386628731, Int.ofNat 276455790080579, Int.negSucc 79958929211446,
    Int.ofNat 14956026812528, Int.negSucc 1716041281670, Int.negSucc 90454252275, Int.ofNat 20267131327, Int.ofNat 42515453381, Int.ofNat 39827691795, Int.negSucc 3860867639, Int.ofNat 890928256,
    Int.negSucc 12995336330, Int.negSucc 19583734762, Int.negSucc 687640067, Int.negSucc 27387370367, Int.negSucc 1608126332, Int.ofNat 8762271952, Int.negSucc 6774499721, Int.ofNat 36843808921,
    Int.ofNat 12188374653, Int.negSucc 13126676134, Int.ofNat 19284977751, Int.negSucc 29406844269, Int.negSucc 38002737367, Int.ofNat 32268637356, Int.ofNat 3499446649, Int.negSucc 20756142435,
    Int.ofNat 47390245572, Int.ofNat 22996491932, Int.negSucc 69238156782, Int.negSucc 29579958146, Int.ofNat 59304165874, Int.ofNat 27505570820, Int.negSucc 38268605468, Int.negSucc 19244792644,
    Int.ofNat 21524168276, Int.ofNat 11999271928, Int.negSucc 12401597544, Int.negSucc 8390883273, Int.ofNat 7749995489, Int.ofNat 7365619541, Int.negSucc 3829218654, Int.negSucc 6819439506,
    Int.negSucc 737522138, Int.ofNat 4356464573, Int.ofNat 3860038976, Int.ofNat 391668551, Int.negSucc 1958385543, Int.negSucc 2049929038, Int.negSucc 1023592758, Int.negSucc 68394884,
    Int.ofNat 361312022, Int.ofNat 390972999, Int.ofNat 268302322, Int.ofNat 143585841, Int.ofNat 64590304, Int.ofNat 25095753, Int.ofNat 8632160, Int.ofNat 2646759,
    Int.ofNat 733054, Int.ofNat 183384, Int.ofNat 41684, Int.ofNat 8535, Int.ofNat 1552, Int.ofNat 238, Int.ofNat 25, Int.negSucc 0
],
  [
    Int.negSucc 120487635522254261, Int.ofNat 240227796084761332, Int.negSucc 230399842244479349, Int.ofNat 197377565219837601, Int.negSucc 137531115197493447, Int.ofNat 65645465958361061, Int.negSucc 5793879870227748, Int.negSucc 25757631661508319,
    Int.ofNat 29825313268627593, Int.negSucc 19379787915786432, Int.ofNat 7773708734819879, Int.negSucc 1219169923528463, Int.negSucc 690184644957326, Int.ofNat 579969653189863, Int.negSucc 207398999306228, Int.ofNat 40561079696836,
    Int.negSucc 3828318982411, Int.negSucc 299678517631, Int.ofNat 342565365146, Int.ofNat 20485780484, Int.negSucc 23140301149, Int.negSucc 5811091346, Int.negSucc 6909727141, Int.ofNat 16077235765,
    Int.negSucc 6690451261, Int.negSucc 15903783255, Int.negSucc 6844531827, Int.negSucc 30164662934, Int.ofNat 1799895951, Int.ofNat 5561208677, Int.negSucc 1789935381, Int.ofNat 37266975446,
    Int.ofNat 7838496512, Int.negSucc 8735640529, Int.ofNat 15599376642, Int.negSucc 32919517385, Int.negSucc 31882201862, Int.ofNat 33566059880, Int.negSucc 721028014, Int.negSucc 20647422182,
    Int.ofNat 50775135073, Int.ofNat 20815270266, Int.negSucc 71491696589, Int.negSucc 26670634832, Int.ofNat 59763435949, Int.ofNat 26319080577, Int.negSucc 38447428637, Int.negSucc 19580322035,
    Int.ofNat 22577420057, Int.ofNat 12094579838, Int.negSucc 13605743092, Int.negSucc 7784837835, Int.ofNat 8260539618, Int.ofNat 6810552909, Int.negSucc 3857336735, Int.negSucc 6730780507,
    Int.negSucc 697181888, Int.ofNat 4489451278, Int.ofNat 3787496578, Int.ofNat 308317436, Int.negSucc 1972996964, Int.negSucc 2048433752, Int.negSucc 995284396, Int.negSucc 52787240,
    Int.ofNat 366091442, Int.ofNat 390478017, Int.ofNat 265070214, Int.ofNat 141524110, Int.ofNat 63203063, Int.ofNat 24526568, Int.ofNat 8383494, Int.ofNat 2567693,
    Int.ofNat 706936, Int.ofNat 176604, Int.ofNat 39908, Int.ofNat 8147, Int.ofNat 1473, Int.ofNat 223, Int.ofNat 23, Int.negSucc 0
],
  [
    Int.ofNat 186964063126962497, Int.negSucc 343480086008877723, Int.ofNat 261368052627327205, Int.negSucc 152431846248074282, Int.ofNat 48566587575189057, Int.ofNat 23714350094992503, Int.negSucc 53980516727028024, Int.ofNat 50106377198776112,
    Int.negSucc 30369528640567856, Int.ofNat 11451240010762949, Int.negSucc 956774265427655, Int.negSucc 1981042117985410, Int.ofNat 1462852189307859, Int.negSucc 513775609110287, Int.ofNat 72556811930387, Int.ofNat 14048427002424,
    Int.negSucc 8188696663400, Int.ofNat 1926450384268, Int.negSucc 374566045512, Int.negSucc 53075261699, Int.ofNat 36355021999, Int.ofNat 47646932744, Int.ofNat 3437125486, Int.ofNat 1549130233,
    Int.negSucc 16687137899, Int.negSucc 20601111288, Int.negSucc 2229998744, Int.negSucc 26090843334, Int.ofNat 910319329, Int.ofNat 8639221867, Int.negSucc 4455123253, Int.ofNat 36945205339,
    Int.ofNat 9579739345, Int.negSucc 12658364955, Int.ofNat 17459170777, Int.negSucc 31616183177, Int.negSucc 34130186081, Int.ofNat 33476230186, Int.ofNat 592128758, Int.negSucc 17787599128,
    Int.ofNat 49442775795, Int.ofNat 16813146211, Int.negSucc 71393831513, Int.negSucc 23407233955, Int.ofNat 61644532030, Int.ofNat 23161876379, Int.negSucc 40302947957, Int.negSucc 16628763990,
    Int.ofNat 22902445884, Int.ofNat 10450648626, Int.negSucc 13197187210, Int.negSucc 7480081930, Int.ofNat 8278136361, Int.ofNat 6899019425, Int.negSucc 4312144903, Int.negSucc 6710551875,
    Int.negSucc 335474935, Int.ofNat 4514540191, Int.ofNat 3711455357, Int.ofNat 197895412, Int.negSucc 2036031284, Int.negSucc 2017646400, Int.negSucc 958861203, Int.negSucc 25530396,
    Int.ofNat 375027057, Int.ofNat 387784472, Int.ofNat 260734483, Int.ofNat 137584928, Int.ofNat 61160291, Int.ofNat 23519291, Int.ofNat 8008816, Int.ofNat 2432788,
    Int.ofNat 667240, Int.ofNat 165345, Int.ofNat 37184, Int.ofNat 7526, Int.ofNat 1346, Int.ofNat 201, Int.ofNat 20, Int.negSucc 0
],
  [
    Int.negSucc 100209867832891944, Int.ofNat 163831677734977511, Int.negSucc 72003943513180790, Int.negSucc 31862989925404163, Int.ofNat 104145602361285451, Int.negSucc 123686354428375084, Int.ofNat 98609736035146391, Int.negSucc 54939695430896166,
    Int.ofNat 17612410681502775, Int.ofNat 2138868289818220, Int.negSucc 6805682777071859, Int.ofNat 4534225713043363, Int.negSucc 1614936757542878, Int.ofNat 191316039989973, Int.ofNat 108777662483807, Int.negSucc 61407033453789,
    Int.ofNat 13732112950574, Int.negSucc 1858205076564, Int.ofNat 204569475842, Int.ofNat 161090205288, Int.ofNat 1849725530, Int.negSucc 19127523344, Int.negSucc 21594214946, Int.ofNat 11928695628,
    Int.negSucc 8022899070, Int.negSucc 12579427687, Int.negSucc 6695242684, Int.negSucc 30675793669, Int.ofNat 5518812161, Int.ofNat 4820410428, Int.ofNat 721678171, Int.ofNat 39287123617,
    Int.ofNat 2809103783, Int.negSucc 8013690925, Int.ofNat 14483561564, Int.negSucc 37962721504, Int.negSucc 26675441184, Int.ofNat 36954424705, Int.negSucc 4636573264, Int.negSucc 17285228277,
    Int.ofNat 53219246696, Int.ofNat 12227560844, Int.negSucc 74297151042, Int.negSucc 17415252356, Int.ofNat 62860936992, Int.ofNat 19418313139, Int.negSucc 40870954932, Int.negSucc 15518767198,
    Int.ofNat 24115653956, Int.ofNat 9957862415, Int.negSucc 14642200225, Int.negSucc 6582549433, Int.ofNat 9119164057, Int.ofNat 6098303943, Int.negSucc 4633292313, Int.negSucc 6492998416,
    Int.negSucc 97075517, Int.ofNat 4694049339, Int.ofNat 3566292042, Int.ofNat 14794980, Int.negSucc 2082333197, Int.negSucc 1994054212, Int.negSucc 899304491, Int.ofNat 10648730,
    Int.ofNat 385134607, Int.ofNat 385078982, Int.ofNat 253702415, Int.ofNat 132597203, Int.ofNat 58202782, Int.ofNat 22227299, Int.ofNat 7488198, Int.ofNat 2259934,
    Int.ofNat 613571, Int.ofNat 150982, Int.ofNat 33600, Int.ofNat 6732, Int.ofNat 1188, Int.ofNat 172, Int.ofNat 16, Int.negSucc 1
],
  [
    Int.negSucc 64647743193051949, Int.ofNat 149874845850726004, Int.negSucc 195216275494122098, Int.ofNat 228523641986519119, Int.negSucc 219816237440770100, Int.ofNat 166491462434702755, Int.negSucc 92297907766575195, Int.ofNat 28179205168835711,
    Int.ofNat 7853691975000162, Int.negSucc 17096856032907567, Int.ofNat 12133839532326982, Int.negSucc 4935075663001244, Int.ofNat 822603022933685, Int.ofNat 323953492195638, Int.negSucc 258474656644891, Int.ofNat 73568622496134,
    Int.negSucc 8655366805772, Int.ofNat 425597170384, Int.ofNat 104397905865, Int.negSucc 203772140005, Int.negSucc 23617217394, Int.ofNat 52246436389, Int.ofNat 20989135557, Int.ofNat 6898020482,
    Int.negSucc 22306402574, Int.negSucc 22503364447, Int.negSucc 6281645348, Int.negSucc 23085234437, Int.ofNat 6010729936, Int.ofNat 8182897525, Int.ofNat 664780956, Int.ofNat 36167213725,
    Int.ofNat 4118156657, Int.negSucc 11133916021, Int.ofNat 13055550875, Int.negSucc 35400799843, Int.negSucc 25315542376, Int.ofNat 34942972639, Int.negSucc 5327218716, Int.negSucc 11227218831,
    Int.ofNat 52417800078, Int.ofNat 3955606771, Int.negSucc 74032539590, Int.negSucc 10526170682, Int.ofNat 64849441172, Int.ofNat 14005878936, Int.negSucc 43406958236, Int.negSucc 11087258569,
    Int.ofNat 25146336429, Int.ofNat 7159028557, Int.negSucc 14532000485, Int.negSucc 5510655262, Int.ofNat 9191867107, Int.ofNat 5838761894, Int.negSucc 5206108852, Int.negSucc 6391344442,
    Int.ofNat 464158389, Int.ofNat 4773287717, Int.ofNat 3380426075, Int.negSucc 182109242, Int.negSucc 2167950544, Int.negSucc 1939739323, Int.negSucc 828909710, Int.ofNat 55318903,
    Int.ofNat 398152345, Int.ofNat 379556644, Int.ofNat 245393069, Int.ofNat 125964871, Int.ofNat 54690267, Int.ofNat 20602968, Int.ofNat 6875401, Int.ofNat 2049614,
    Int.ofNat 551164, Int.ofNat 133981, Int.ofNat 29479, Int.ofNat 5824, Int.ofNat 1006, Int.ofNat 142, Int.ofNat 11, Int.negSucc 1
],
  [
    Int.ofNat 170578805677694675, Int.negSucc 339800612314926121, Int.ofNat 326984771525075346, Int.negSucc 285868856178827325, Int.ofNat 210612634672291871, Int.negSucc 116762990954734887, Int.ofNat 32988199307565977, Int.ofNat 18118565511690135,
    Int.negSucc 33163394440104807, Int.ofNat 25401031552181739, Int.negSucc 11880621125915160, Int.ofNat 2734151894625303, Int.ofNat 569099568166389, Int.negSucc 747591739576829, Int.ofNat 278346385449919, Int.negSucc 40008622918497,
    Int.negSucc 2064446083479, Int.ofNat 347116245885, Int.negSucc 147635032023, Int.ofNat 239352873567, Int.ofNat 111594878548, Int.negSucc 14331489072, Int.negSucc 47279035859, Int.negSucc 2944511192,
    Int.negSucc 12817496043, Int.negSucc 6671914027, Int.negSucc 4865915997, Int.negSucc 29592646408, Int.ofNat 10921880271, Int.ofNat 3674421120, Int.ofNat 4645308521, Int.ofNat 40935519460,
    Int.negSucc 5032726719, Int.negSucc 6851844748, Int.ofNat 11962228682, Int.negSucc 44283921060, Int.negSucc 17523027290, Int.ofNat 40515967271, Int.negSucc 10289333888, Int.negSucc 10511311839,
    Int.ofNat 54735105437, Int.negSucc 2750295600, Int.negSucc 75844612115, Int.negSucc 1348265660, Int.ofNat 65512686808, Int.ofNat 7224664532, Int.negSucc 43318467828, Int.negSucc 8160706775,
    Int.ofNat 25744838652, Int.ofNat 6017980769, Int.negSucc 15820173720, Int.negSucc 4363205544, Int.ofNat 10246569140, Int.ofNat 4750161005, Int.negSucc 5797745866, Int.negSucc 5946201234,
    Int.ofNat 898807875, Int.ofNat 4935086178, Int.ofNat 3142663654, Int.negSucc 456660287, Int.negSucc 2226619405, Int.negSucc 1882070615, Int.negSucc 739184078, Int.ofNat 107826250,
    Int.ofNat 409958025, Int.ofNat 373139853, Int.ofNat 234513587, Int.ofNat 118385682, Int.ofNat 50506906, Int.ofNat 18780826, Int.ofNat 6175581, Int.ofNat 1818189,
    Int.ofNat 482137, Int.ofNat 115633, Int.ofNat 25065, Int.ofNat 4860, Int.ofNat 821, Int.ofNat 109, Int.ofNat 7, Int.negSucc 2
],
  [
    Int.negSucc 152192025217753697, Int.ofNat 290614100656358803, Int.negSucc 248146251784446218, Int.ofNat 178194572987916840, Int.negSucc 92380185161431118, Int.ofNat 12908553189802229, Int.ofNat 38477273327923048, Int.negSucc 53801163954806885,
    Int.ofNat 42363624281166260, Int.negSucc 21903463358756107, Int.ofNat 6206674268843307, Int.ofNat 674370775507512, Int.negSucc 1639440704327865, Int.ofNat 773662579660166, Int.negSucc 145790355481696, Int.negSucc 12069698797644,
    Int.ofNat 6511071781261, Int.ofNat 1070672095389, Int.ofNat 274834588854, Int.negSucc 213479604022, Int.negSucc 170948182056, Int.ofNat 2988878829, Int.ofNat 42051919267, Int.ofNat 24729863225,
    Int.negSucc 23499195584, Int.negSucc 23620474538, Int.negSucc 14371456905, Int.negSucc 18254156697, Int.ofNat 13391304703, Int.ofNat 7076480000, Int.ofNat 9166649045, Int.ofNat 32779051951,
    Int.negSucc 4406139977, Int.negSucc 7607451147, Int.ofNat 5015352301, Int.negSucc 39361919282, Int.negSucc 10163114374, Int.ofNat 34910866518, Int.negSucc 13934240189, Int.negSucc 407516026,
    Int.ofNat 53778401740, Int.negSucc 15697253406, Int.negSucc 73630623761, Int.ofNat 9337749960, Int.ofNat 65791752943, Int.negSucc 352554236, Int.negSucc 45482709453, Int.negSucc 2324971673,
    Int.ofNat 27105400927, Int.ofNat 1922003382, Int.negSucc 15820967780, Int.negSucc 2291515419, Int.ofNat 10164293456, Int.ofNat 3981204664, Int.negSucc 6334154577, Int.negSucc 5673469893,
    Int.ofNat 1625909648, Int.ofNat 5012462478, Int.ofNat 2811574927, Int.negSucc 723848684, Int.negSucc 2307137547, Int.negSucc 1793227664, Int.negSucc 635650914, Int.ofNat 163732541,
    Int.ofNat 422612461, Int.ofNat 363201187, Int.ofNat 222193318, Int.ofNat 109566572, Int.ofNat 45934942, Int.ofNat 16780184, Int.ofNat 5431562, Int.ofNat 1573739,
    Int.ofNat 410648, Int.ofNat 96916, Int.ofNat 20608, Int.ofNat 3915, Int.ofNat 638, Int.ofNat 79, Int.ofNat 3, Int.negSucc 2
]
]

private def c2_LL_6_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 57262371868045605, Int.negSucc 101501677063639539, Int.ofNat 65066027481878606, Int.negSucc 14117170940157236, Int.negSucc 36013125673160783, Int.ofNat 68567416508406410, Int.negSucc 74331974257723567, Int.ofNat 57289340190702984,
    Int.negSucc 31224084874912874, Int.ofNat 9891890708293014, Int.ofNat 775371616201192, Int.negSucc 2922596027061783, Int.ofNat 1646611317278820, Int.negSucc 389959528796202, Int.negSucc 30619533168333, Int.ofNat 33386849071058,
    Int.ofNat 1950469264873, Int.negSucc 2668890578058, Int.negSucc 918740073728, Int.ofNat 129580726300, Int.ofNat 282092145691, Int.ofNat 78241841752, Int.negSucc 57848057543, Int.negSucc 36085102619,
    Int.negSucc 28518024545, Int.negSucc 1043611551, Int.ofNat 467237128, Int.negSucc 23274054733, Int.ofNat 16719178048, Int.ofNat 2533248852, Int.ofNat 9207642674, Int.ofNat 39260052575,
    Int.negSucc 14071831515, Int.negSucc 5519318251, Int.ofNat 7026070590, Int.negSucc 48004344858, Int.negSucc 4392629513, Int.ofNat 40710220974, Int.negSucc 15831877045, Int.ofNat 895224638,
    Int.ofNat 51286683330, Int.negSucc 23882088879, Int.negSucc 71311047548, Int.ofNat 21163755749, Int.ofNat 63782698160, Int.negSucc 10291379457, Int.negSucc 43258068699, Int.ofNat 2779589634,
    Int.ofNat 25970549950, Int.ofNat 5291423, Int.negSucc 16243488064, Int.negSucc 950662952, Int.ofNat 11115461894, Int.ofNat 2603771832, Int.negSucc 7090426209, Int.negSucc 4897470646,
    Int.ofNat 2235161902, Int.ofNat 5059150034, Int.ofNat 2455493739, Int.negSucc 1064007542, Int.negSucc 2348800460, Int.negSucc 1687449984, Int.negSucc 519456326, Int.ofNat 224997016,
    Int.ofNat 431159115, Int.ofNat 351332613, Int.ofNat 207670190, Int.ofNat 100006364, Int.ofNat 41022299, Int.ofNat 14695151, Int.ofNat 4669924, Int.ofNat 1327380,
    Int.ofNat 340329, Int.ofNat 78649, Int.ofNat 16398, Int.ofNat 3022, Int.ofNat 474, Int.ofNat 52, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 24846430878514784, Int.negSucc 55386488976474166, Int.ofNat 69744186809094995, Int.negSucc 85262438469841217, Int.ofNat 92356867246117827, Int.negSucc 84366831538327079, Int.ofNat 62170615272048340, Int.negSucc 34216351467426091,
    Int.ofNat 11025459495301194, Int.ofNat 1500500634698049, Int.negSucc 4435656054534191, Int.ofNat 2764252103619292, Int.negSucc 767829177664784, Int.negSucc 55752366577951, Int.ofNat 98584400997877, Int.negSucc 5002598422093,
    Int.negSucc 12857558034832, Int.ofNat 366660848636, Int.ofNat 2017124716268, Int.ofNat 324334298472, Int.negSucc 299607402390, Int.negSucc 174415938717, Int.ofNat 11780186724, Int.ofNat 52247133254,
    Int.negSucc 6745692372, Int.negSucc 16623425529, Int.negSucc 26161382401, Int.negSucc 12985932152, Int.ofNat 21317205229, Int.ofNat 5012419430, Int.ofNat 20762870398, Int.ofNat 25068970388,
    Int.negSucc 15533702557, Int.negSucc 1473005746, Int.negSucc 6898255731, Int.negSucc 41179755514, Int.ofNat 11263926939, Int.ofNat 31322559229, Int.negSucc 23398151302, Int.ofNat 14092175570,
    Int.ofNat 49358467699, Int.negSucc 40122380394, Int.negSucc 64935078284, Int.ofNat 34555448819, Int.ofNat 59766331545, Int.negSucc 19081258604, Int.negSucc 43243016904, Int.ofNat 9257843195,
    Int.ofNat 26890380597, Int.negSucc 5075196137, Int.negSucc 16075347478, Int.ofNat 2181081539, Int.ofNat 10634366732, Int.ofNat 1168279098, Int.negSucc 7364422931, Int.negSucc 4327824511,
    Int.ofNat 3034648127, Int.ofNat 5047994731, Int.ofNat 1955188201, Int.negSucc 1369906898, Int.negSucc 2385410756, Int.negSucc 1553536542, Int.negSucc 388382146, Int.ofNat 283150968,
    Int.ofNat 437877500, Int.ofNat 335563577, Int.ofNat 191707261, Int.ofNat 89776020, Int.ofNat 35941325, Int.ofNat 12602212, Int.ofNat 3915097, Int.ofNat 1091423,
    Int.ofNat 273297, Int.ofNat 61906, Int.ofNat 12537, Int.ofNat 2244, Int.ofNat 331, Int.ofNat 31, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 49596433749252013, Int.ofNat 98801149310359455, Int.negSucc 96358387146309805, Int.ofNat 88864084612585016, Int.negSucc 73813132716937999, Int.ofNat 51823909270008847, Int.negSucc 27598938454334542, Int.ofNat 7747908833636959,
    Int.ofNat 3287376741498643, Int.negSucc 5802624403000630, Int.ofNat 3711312693751576, Int.negSucc 1123664020970156, Int.negSucc 97632643893707, Int.ofNat 202803096941648, Int.negSucc 27071266317236, Int.negSucc 32775556190801,
    Int.ofNat 8900500028684, Int.ofNat 5603494912269, Int.negSucc 1596250555094, Int.negSucc 1185153999912, Int.ofNat 143407637839, Int.ofNat 290613062562, Int.ofNat 39075589049, Int.negSucc 62730570909,
    Int.negSucc 63747159022, Int.negSucc 7691063303, Int.ofNat 7671079220, Int.negSucc 6744151027, Int.ofNat 21673086127, Int.ofNat 2593030253, Int.ofNat 12866525842, Int.ofNat 30004906755,
    Int.negSucc 21034123847, Int.negSucc 4561649015, Int.negSucc 1485694432, Int.negSucc 43281053599, Int.ofNat 11569915512, Int.ofNat 32766217041, Int.negSucc 18236618851, Int.ofNat 17097997468,
    Int.ofNat 37816948513, Int.negSucc 48264756429, Int.negSucc 54718516727, Int.ofNat 46938389872, Int.ofNat 52613732725, Int.negSucc 31104427367, Int.negSucc 37348026430, Int.ofNat 16429419565,
    Int.ofNat 22794935263, Int.negSucc 7796601849, Int.negSucc 14671686442, Int.ofNat 3569088947, Int.ofNat 10929100524, Int.negSucc 383851910, Int.negSucc 8050338104, Int.negSucc 3165482804,
    Int.ofNat 3745254444, Int.ofNat 4861297142, Int.ofNat 1466343925, Int.negSucc 1723645073, Int.negSucc 2373867142, Int.negSucc 1389834631, Int.negSucc 254563738, Int.ofNat 342354852,
    Int.ofNat 437901502, Int.ofNat 317029840, Int.ofNat 174259894, Int.ofNat 79137294, Int.ofNat 30884790, Int.ofNat 10543718, Int.ofNat 3205213, Int.ofNat 869905,
    Int.ofNat 213288, Int.ofNat 46876, Int.ofNat 9253, Int.ofNat 1580, Int.ofNat 216, Int.ofNat 15, Int.negSucc 4, Int.negSucc 2
],
  [
    Int.ofNat 33215775561382939, Int.negSucc 64099431059813319, Int.ofNat 57010947626055787, Int.negSucc 45277279949492630, Int.ofNat 30087605960838855, Int.negSucc 14250100080713091, Int.ofNat 1498885429845505, Int.ofNat 5409111452523915,
    Int.negSucc 6401133219362869, Int.ofNat 3969945865558269, Int.negSucc 1213739536714059, Int.negSucc 176114784212594, Int.ofNat 312339994795403, Int.negSucc 55631624420226, Int.negSucc 61061511511083, Int.ofNat 28103390675997,
    Int.ofNat 9262638470083, Int.negSucc 7697889018914, Int.negSucc 1472795382106, Int.ofNat 1670773402211, Int.ofNat 451248894947, Int.negSucc 322813436848, Int.negSucc 179392341341, Int.ofNat 23272720607,
    Int.ofNat 30753030163, Int.ofNat 15235030239, Int.negSucc 31845379029, Int.negSucc 9743584856, Int.ofNat 25173861676, Int.ofNat 1459298659, Int.ofNat 32503422203, Int.ofNat 12927995879,
    Int.negSucc 27089157806, Int.ofNat 6178909810, Int.negSucc 20256121547, Int.negSucc 37648499036, Int.ofNat 34649673441, Int.ofNat 22910657649, Int.negSucc 29156395933, Int.ofNat 28623817946,
    Int.ofNat 34010534000, Int.negSucc 62867480784, Int.negSucc 42369103318, Int.ofNat 59438164059, Int.ofNat 41672464047, Int.negSucc 38571635989, Int.negSucc 32857730245, Int.ofNat 21621625151,
    Int.ofNat 22125358820, Int.negSucc 12698989872, Int.negSucc 13985692697, Int.ofNat 7372827096, Int.ofNat 9828713314, Int.negSucc 2500024370, Int.negSucc 7785377124, Int.negSucc 2188101689,
    Int.ofNat 4440647252, Int.ofNat 4654554726, Int.ofNat 810241853, Int.negSucc 2014796712, Int.negSucc 2323629445, Int.negSucc 1207077037, Int.negSucc 108958856, Int.ofNat 391621622,
    Int.ofNat 433333953, Int.ofNat 294952203, Int.ofNat 155676369, Int.ofNat 68506976, Int.ofNat 25903543, Int.ofNat 8627772, Int.ofNat 2544117, Int.ofNat 675016,
    Int.ofNat 160206, Int.ofNat 34356, Int.ofNat 6499, Int.ofNat 1059, Int.ofNat 128, Int.ofNat 3, Int.negSucc 4, Int.negSucc 2
],
  [
    Int.negSucc 10798498030235865, Int.ofNat 19977172602925489, Int.negSucc 15409032441331431, Int.ofNat 8821322719484121, Int.negSucc 1802726346116790, Int.negSucc 3720201789302958, Int.ofNat 6277213799784474, Int.negSucc 5709466518884736,
    Int.ofNat 3310871184496948, Int.negSucc 931608771409504, Int.negSucc 274812259966166, Int.ofNat 365107079525912, Int.negSucc 62468318127673, Int.negSucc 93145774253737, Int.ofNat 52904096403341, Int.ofNat 11960834503593,
    Int.negSucc 18482440001936, Int.ofNat 532988222155, Int.ofNat 4745120034605, Int.negSucc 492358626754, Int.negSucc 1139505584821, Int.ofNat 33930404761, Int.ofNat 274472716581, Int.ofNat 35649916756,
    Int.negSucc 84624911388, Int.negSucc 43886189717, Int.ofNat 2154261591, Int.ofNat 20022722070, Int.ofNat 25618902312, Int.ofNat 6446002189, Int.ofNat 13937015876, Int.ofNat 9235661673,
    Int.negSucc 21731419684, Int.negSucc 4397434275, Int.negSucc 13845580011, Int.negSucc 24630309237, Int.ofNat 27382372233, Int.ofNat 13234020196, Int.negSucc 14385112446, Int.ofNat 34937772156,
    Int.ofNat 11010872966, Int.negSucc 68187334941, Int.negSucc 21939347530, Int.ofNat 67974024713, Int.ofNat 28014351228, Int.negSucc 49481120291, Int.negSucc 22730622739, Int.ofNat 29620610462,
    Int.ofNat 14437424268, Int.negSucc 15897955331, Int.negSucc 9898280809, Int.ofNat 8498518976, Int.ofNat 8772240763, Int.negSucc 3926567930, Int.negSucc 8023672909, Int.negSucc 707521526,
    Int.ofNat 5095557043, Int.ofNat 4130613297, Int.ofNat 209623080, Int.negSucc 2301947720, Int.negSucc 2224032953, Int.negSucc 987937124, Int.ofNat 26885380, Int.ofNat 436101673,
    Int.ofNat 420758203, Int.ofNat 269877130, Int.ofNat 136679035, Int.ofNat 57904102, Int.ofNat 21277092, Int.ofNat 6845269, Int.ofNat 1969087, Int.ofNat 504139,
    Int.ofNat 116723, Int.ofNat 24003, Int.ofNat 4382, Int.ofNat 661, Int.ofNat 66, Int.negSucc 3, Int.negSucc 5, Int.negSucc 2
],
  [
    Int.negSucc 215713864902670, Int.ofNat 962037729343609, Int.negSucc 2340675769688021, Int.ofNat 3981669472148604, Int.negSucc 5114805391591516, Int.ofNat 5124414295955304, Int.negSucc 3921987849639019, Int.ofNat 2071823877785384,
    Int.negSucc 459565806420979, Int.negSucc 316619538425344, Int.ofNat 312055373448860, Int.negSucc 26588924800023, Int.negSucc 118862289404945, Int.ofNat 68457733378107, Int.ofNat 16372844683163, Int.negSucc 31618564915527,
    Int.ofNat 4984653587716, Int.ofNat 8819908374326, Int.negSucc 3349881795394, Int.negSucc 2035689880526, Int.ofNat 1079456568563, Int.ofNat 508883771206, Int.negSucc 256461503850, Int.negSucc 186708438735,
    Int.ofNat 5199687203, Int.ofNat 71515962927, Int.negSucc 3981265159, Int.negSucc 4094430679, Int.ofNat 18925598230, Int.negSucc 5102946324, Int.ofNat 36464683686, Int.negSucc 483902987,
    Int.negSucc 34039396594, Int.ofNat 11191855019, Int.negSucc 28522749586, Int.negSucc 25298633997, Int.ofNat 49332434761, Int.ofNat 10522908696, Int.negSucc 24079471325, Int.ofNat 35446020430,
    Int.ofNat 4428125058, Int.negSucc 72021712995, Int.negSucc 3882698137, Int.ofNat 73049360789, Int.ofNat 9294234508, Int.negSucc 51416867610, Int.negSucc 12034805432, Int.ofNat 30409487484,
    Int.ofNat 11004796782, Int.negSucc 18423650292, Int.negSucc 8401651617, Int.ofNat 11872041000, Int.ofNat 6980676067, Int.negSucc 6400474050, Int.negSucc 6979323244, Int.ofNat 677759452,
    Int.ofNat 5435386026, Int.ofNat 3633989527, Int.negSucc 524706397, Int.negSucc 2503887988, Int.negSucc 2054141393, Int.negSucc 766209884, Int.ofNat 166035427, Int.ofNat 465228369,
    Int.ofNat 401608295, Int.ofNat 242572528, Int.ofNat 117195082, Int.ofNat 47979668, Int.ofNat 16944228, Int.ofNat 5303057, Int.ofNat 1466497, Int.ofNat 365855,
    Int.ofNat 81099, Int.ofNat 16168, Int.ofNat 2770, Int.ofNat 381, Int.ofNat 26, Int.negSucc 7, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.ofNat 1865334168646254, Int.negSucc 3746168934045677, Int.ofNat 3722838795119828, Int.negSucc 3493775921919737, Int.ofNat 2910099490472558, Int.negSucc 1978958727521580, Int.ofNat 928390765972593, Int.negSucc 108730396019095,
    Int.negSucc 240917804035273, Int.ofNat 172754258027831, Int.ofNat 31823124975320, Int.negSucc 120515499862099, Int.ofNat 59556617982482, Int.ofNat 26025516953673, Int.negSucc 42022794060922, Int.ofNat 8703685042165,
    Int.ofNat 13322564690563, Int.negSucc 7818946521766, Int.negSucc 2447637491325, Int.ofNat 3070939144494, Int.ofNat 302947265109, Int.negSucc 947723550834, Int.negSucc 90247953056, Int.ofNat 233160761623,
    Int.ofNat 55105283740, Int.negSucc 67125619616, Int.negSucc 39384755386, Int.ofNat 35810869204, Int.ofNat 26029196553, Int.ofNat 17044331504, Int.ofNat 13154183095, Int.negSucc 21849533496,
    Int.negSucc 14359413500, Int.negSucc 4441370559, Int.negSucc 27150377584, Int.ofNat 7119255882, Int.ofNat 38199867064, Int.negSucc 14573069140, Int.negSucc 3997172953, Int.ofNat 45512036055,
    Int.negSucc 25379829242, Int.negSucc 70711247857, Int.ofNat 23592580363, Int.ofNat 71431845272, Int.negSucc 8574096339, Int.negSucc 55675916955, Int.ofNat 265757004, Int.ofNat 36394512982,
    Int.ofNat 883649794, Int.negSucc 21181111920, Int.negSucc 1632303978, Int.ofNat 12248880069, Int.ofNat 4072370959, Int.negSucc 7199609585, Int.negSucc 6338897539, Int.ofNat 2210571135,
    Int.ofNat 5790223700, Int.ofNat 2744396609, Int.negSucc 1156953778, Int.negSucc 2629505703, Int.negSucc 1847160838, Int.negSucc 513352192, Int.ofNat 282609843, Int.ofNat 483615897,
    Int.ofNat 375208053, Int.ofNat 212923639, Int.ofNat 98554210, Int.ofNat 38536883, Int.ofNat 13190529, Int.ofNat 3951488, Int.ofNat 1062804, Int.ofNat 253137,
    Int.ofNat 54480, Int.ofNat 10242, Int.ofNat 1655, Int.ofNat 194, Int.ofNat 1, Int.negSucc 8, Int.negSucc 4, Int.negSucc 1
],
  [
    Int.negSucc 860308196714920, Int.ofNat 1656959655132405, Int.negSucc 1461808958364753, Int.ofNat 1136553102702133, Int.negSucc 718832277767677, Int.ofNat 300807161360025, Int.negSucc 2774823410767, Int.negSucc 98992821009046,
    Int.ofNat 37341784133136, Int.ofNat 62413886981430, Int.negSucc 86447911977139, Int.ofNat 26760058302693, Int.ofNat 37335703682746, Int.negSucc 43088140259594, Int.ofNat 6960945276267, Int.ofNat 17873390421030,
    Int.negSucc 11981463228578, Int.negSucc 2626242606791, Int.ofNat 5680714949185, Int.negSucc 629996508931, Int.negSucc 1850249111824, Int.ofNat 446302243875, Int.ofNat 533993627950, Int.negSucc 152904812098,
    Int.negSucc 193097295369, Int.ofNat 33654512215, Int.ofNat 62047082935, Int.ofNat 26639334771, Int.ofNat 8029580658, Int.negSucc 15103212757, Int.ofNat 19648201302, Int.negSucc 10003640473,
    Int.negSucc 28872917150, Int.ofNat 7427770178, Int.negSucc 22996671764, Int.negSucc 2347745347, Int.ofNat 41416985402, Int.negSucc 2586176922, Int.negSucc 2879149800, Int.ofNat 25419226077,
    Int.negSucc 35005224227, Int.negSucc 54013500914, Int.ofNat 42799642596, Int.ofNat 62047890026, Int.negSucc 31394844610, Int.negSucc 47963197149, Int.ofNat 16337786784, Int.ofNat 29715236419,
    Int.negSucc 5642095968, Int.negSucc 18663283242, Int.ofNat 632335059, Int.ofNat 13418896696, Int.ofNat 1853670382, Int.negSucc 9234772381, Int.negSucc 4477218746, Int.ofNat 3776272788,
    Int.ofNat 5517186209, Int.ofNat 1937245315, Int.negSucc 1817837554, Int.negSucc 2662877900, Int.negSucc 1554439510, Int.negSucc 280324618, Int.ofNat 389855809, Int.ofNat 484632361,
    Int.ofNat 341966976, Int.ofNat 183175770, Int.ofNat 80306033, Int.ofNat 30280239, Int.ofNat 9870494, Int.ofNat 2868598, Int.ofNat 733899, Int.ofNat 169679,
    Int.ofNat 34457, Int.ofNat 6198, Int.ofNat 899, Int.ofNat 78, Int.negSucc 9, Int.negSucc 8, Int.negSucc 3, Int.negSucc 1
]
]

private def c2_LL_6_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 215437417017388, Int.negSucc 401955947037917, Int.ofNat 321274143173000, Int.negSucc 207987576093700, Int.ofNat 94298493074294, Int.negSucc 16410422684092, Int.negSucc 4794161651134, Int.negSucc 17791652853208,
    Int.ofNat 42400584217821, Int.negSucc 32390618559686, Int.negSucc 7970400741569, Int.ofNat 38960358821662, Int.negSucc 31019538304505, Int.negSucc 1392339490774, Int.ofNat 20974867920287, Int.negSucc 13027528448273,
    Int.negSucc 3635589666657, Int.ofNat 8190864605213, Int.negSucc 1838875834397, Int.negSucc 2794639655653, Int.ofNat 1481561195779, Int.ofNat 688017309840, Int.negSucc 618694759113, Int.negSucc 224289069132,
    Int.ofNat 215120026017, Int.ofNat 84893412863, Int.negSucc 58261891345, Int.ofNat 4562338525, Int.ofNat 4359294462, Int.ofNat 27683313637, Int.ofNat 15836429198, Int.negSucc 48910913783,
    Int.negSucc 3738121426, Int.negSucc 2867061685, Int.negSucc 32856458483, Int.ofNat 37887558520, Int.ofNat 38176007243, Int.negSucc 35445056047, Int.ofNat 7149684877, Int.ofNat 35231350341,
    Int.negSucc 55492138024, Int.negSucc 42828747886, Int.ofNat 65120774528, Int.ofNat 45101255746, Int.negSucc 45443615032, Int.negSucc 39604249732, Int.ofNat 24931654488, Int.ofNat 29777157285,
    Int.negSucc 14189029086, Int.negSucc 19560183105, Int.ofNat 8291804841, Int.ofNat 12539321223, Int.negSucc 2633105486, Int.negSucc 8830230434, Int.negSucc 2720463665, Int.ofNat 4886404263,
    Int.ofNat 5306910867, Int.ofNat 797742795, Int.negSucc 2337317476, Int.negSucc 2551165334, Int.negSucc 1253015252, Int.negSucc 35372803, Int.ofNat 465239410, Int.ofNat 471157230,
    Int.ofNat 304500859, Int.ofNat 152580780, Int.ofNat 64028769, Int.ofNat 22852783, Int.ofNat 7202552, Int.ofNat 1982383, Int.ofNat 491669, Int.ofNat 107069,
    Int.ofNat 20938, Int.ofNat 3449, Int.ofNat 436, Int.ofNat 16, Int.negSucc 15, Int.negSucc 6, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 39942759185199, Int.ofNat 72839014385645, Int.negSucc 54359020403979, Int.ofNat 31793915769783, Int.negSucc 13939173075963, Int.ofNat 6304702655431, Int.negSucc 6370006794036, Int.ofNat 4917462308909,
    Int.ofNat 5462332737112, Int.negSucc 20148179748107, Int.ofNat 24726915137812, Int.negSucc 10794411229388, Int.negSucc 10744027628887, Int.ofNat 19611122964142, Int.negSucc 9203629758423, Int.negSucc 5966829291589,
    Int.ofNat 9584054848628, Int.negSucc 2294016696294, Int.negSucc 3750609322447, Int.ofNat 2657368220630, Int.ofNat 684804505140, Int.negSucc 1300150658529, Int.negSucc 23837167183, Int.ofNat 478265819560,
    Int.negSucc 25281507048, Int.negSucc 161383372221, Int.ofNat 24622651663, Int.ofNat 69306944224, Int.ofNat 22865943875, Int.negSucc 13405230079, Int.negSucc 24057639938, Int.negSucc 15589454345,
    Int.negSucc 7407170636, Int.negSucc 6653941562, Int.negSucc 938493036, Int.ofNat 27150898234, Int.ofNat 6718831619, Int.negSucc 12730227125, Int.ofNat 27910164754, Int.negSucc 3137935165,
    Int.negSucc 65869911639, Int.negSucc 5318253349, Int.ofNat 75549294501, Int.ofNat 20510632031, Int.negSucc 62255980770, Int.negSucc 22598499452, Int.ofNat 40954106458, Int.ofNat 15635358513,
    Int.negSucc 22153460044, Int.negSucc 10692044482, Int.ofNat 10605068093, Int.ofNat 9822087286, Int.negSucc 4526117504, Int.negSucc 9304482416, Int.negSucc 404218874, Int.ofNat 6125658505,
    Int.ofNat 4299541371, Int.negSucc 197543230, Int.negSucc 2729424947, Int.negSucc 2366290973, Int.negSucc 879848112, Int.ofNat 166785561, Int.ofNat 518845731, Int.ofNat 443075170,
    Int.ofNat 262108672, Int.ofNat 124268186, Int.ofNat 48984302, Int.ofNat 16827873, Int.ofNat 4997297, Int.ofNat 1330495, Int.ofNat 309817, Int.ofNat 65118,
    Int.ofNat 11746, Int.ofNat 1782, Int.ofNat 172, Int.negSucc 16, Int.negSucc 13, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1839814619267, Int.negSucc 2368705822264, Int.negSucc 818900248900, Int.ofNat 4412444313211, Int.negSucc 6881745345979, Int.ofNat 8063070459155, Int.negSucc 8813774730220, Int.ofNat 9855678056691,
    Int.negSucc 9490719714087, Int.ofNat 4748971372267, Int.ofNat 4718021549197, Int.negSucc 12959174668495, Int.ofNat 12227621406877, Int.negSucc 1965198480647, Int.negSucc 8212769542570, Int.ofNat 8747455205865,
    Int.negSucc 1176950086512, Int.negSucc 4675081752076, Int.ofNat 3389246470104, Int.ofNat 741364264745, Int.negSucc 2003266688308, Int.ofNat 326880239616, Int.ofNat 772176986975, Int.negSucc 312797802557,
    Int.negSucc 239193604891, Int.ofNat 151833141155, Int.ofNat 92526369961, Int.negSucc 4486861782, Int.negSucc 51262944139, Int.ofNat 2796796903, Int.ofNat 19934622169, Int.negSucc 43128642231,
    Int.ofNat 1405413671, Int.ofNat 1507411900, Int.negSucc 19037977816, Int.ofNat 42769452932, Int.ofNat 22378342276, Int.negSucc 27569947441, Int.ofNat 8802669036, Int.negSucc 3587609405,
    Int.negSucc 54881130631, Int.ofNat 14689160617, Int.ofNat 74844217655, Int.negSucc 9616388545, Int.negSucc 61094909528, Int.negSucc 226489363, Int.ofNat 37900781525, Int.ofNat 7202855389,
    Int.negSucc 22968360005, Int.negSucc 8615788897, Int.ofNat 15334010542, Int.ofNat 7582503266, Int.negSucc 9038347012, Int.negSucc 7385354312, Int.ofNat 2160093075, Int.ofNat 6265714953,
    Int.ofNat 3396920825, Int.negSucc 1298781269, Int.negSucc 2964886658, Int.negSucc 2007804526, Int.negSucc 538735556, Int.ofNat 352767985, Int.ofNat 539010189, Int.ofNat 401089891,
    Int.ofNat 220028343, Int.ofNat 96975749, Int.ofNat 36564961, Int.ofNat 11765457, Int.ofNat 3369736, Int.ofNat 838778, Int.ofNat 188517, Int.ofNat 36613,
    Int.ofNat 6227, Int.ofNat 799, Int.ofNat 31, Int.negSucc 23, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1895537171443, Int.negSucc 3796319628589, Int.ofNat 3794160378052, Int.negSucc 3431604502548, Int.ofNat 2624687080131, Int.negSucc 1289170045765, Int.negSucc 373110580140, Int.ofNat 2478056799706,
    Int.negSucc 4906075820520, Int.ofNat 6956608365897, Int.negSucc 6640955000452, Int.ofNat 2502150717927, Int.ofNat 3956653881862, Int.negSucc 7794561285376, Int.ofNat 5290663701007, Int.ofNat 1210421946133,
    Int.negSucc 5141034773776, Int.ofNat 3125053651495, Int.ofNat 1139859094738, Int.negSucc 2536063529686, Int.ofNat 609857462028, Int.ofNat 1032184653276, Int.negSucc 673764329265, Int.negSucc 269710259333,
    Int.ofNat 370432159778, Int.ofNat 55722741951, Int.negSucc 98436186286, Int.negSucc 23869940377, Int.ofNat 36166565555, Int.ofNat 32239094200, Int.negSucc 58406863971, Int.negSucc 24134546949,
    Int.ofNat 18419707798, Int.negSucc 19662524139, Int.ofNat 24209385600, Int.ofNat 48252640287, Int.negSucc 32332020436, Int.negSucc 18412807660, Int.ofNat 42287209385, Int.negSucc 33818293776,
    Int.negSucc 58671580545, Int.ofNat 52468445846, Int.ofNat 64670059279, Int.negSucc 36114231139, Int.negSucc 58226004895, Int.ofNat 16518840749, Int.ofNat 44352355025, Int.negSucc 7880440721,
    Int.negSucc 28411476820, Int.ofNat 3912163159, Int.ofNat 16282735581, Int.ofNat 951968710, Int.negSucc 9474999232, Int.negSucc 5490476656, Int.ofNat 4090271990, Int.ofNat 6541982200,
    Int.ofNat 1836376842, Int.negSucc 2194664836, Int.negSucc 2932397244, Int.negSucc 1626768726, Int.negSucc 171126104, Int.ofNat 481206586, Int.ofNat 531183821, Int.ofNat 351738572,
    Int.ofNat 176595556, Int.ofNat 73784077, Int.ofNat 25871738, Int.ofNat 7997268, Int.ofNat 2130628, Int.ofNat 511161, Int.ofNat 106011, Int.ofNat 19622,
    Int.ofNat 2931, Int.ofNat 282, Int.negSucc 22, Int.negSucc 27, Int.negSucc 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1061792065598, Int.negSucc 2146652391169, Int.ofNat 2314846381027, Int.negSucc 2514646284044, Int.ofNat 2781727902104, Int.negSucc 2903147387159, Int.ofNat 2825806733809, Int.negSucc 2300254938868,
    Int.ofNat 1222316054620, Int.ofNat 627629689064, Int.negSucc 2926871877774, Int.ofNat 4618388404813, Int.negSucc 4059447176593, Int.ofNat 763066556739, Int.ofNat 3165421090922, Int.negSucc 4364798614704,
    Int.ofNat 1679983649781, Int.ofNat 1861331360886, Int.negSucc 2675819799174, Int.ofNat 552019365207, Int.ofNat 1287617116406, Int.negSucc 981164279144, Int.negSucc 255733349539, Int.ofNat 595640438038,
    Int.negSucc 34599518851, Int.negSucc 214798066968, Int.ofNat 52150834968, Int.ofNat 97861752341, Int.negSucc 20063462633, Int.negSucc 66334077834, Int.negSucc 9322996741, Int.ofNat 4820801692,
    Int.ofNat 2086453250, Int.ofNat 7493446014, Int.ofNat 16395260784, Int.ofNat 9474834331, Int.negSucc 8822993592, Int.ofNat 12209880428, Int.negSucc 2953585481, Int.negSucc 52440594203,
    Int.negSucc 11168464653, Int.ofNat 70857674039, Int.ofNat 33703265365, Int.negSucc 63895861319, Int.negSucc 37572846225, Int.ofNat 43644924796, Int.ofNat 26639777119, Int.negSucc 22261176077,
    Int.negSucc 17399194797, Int.ofNat 8311116671, Int.ofNat 13979684611, Int.negSucc 1772569818, Int.negSucc 11460666942, Int.negSucc 2488437317, Int.ofNat 6419627295, Int.ofNat 5412085236,
    Int.ofNat 443489345, Int.negSucc 2872294907, Int.negSucc 2773905278, Int.negSucc 1112242171, Int.ofNat 124029751, Int.ofNat 568967881, Int.ofNat 498157778, Int.ofNat 293784320,
    Int.ofNat 137900361, Int.ofNat 53100568, Int.ofNat 17794023, Int.ofNat 5086495, Int.ofNat 1302939, Int.ofNat 287487, Int.ofNat 57072, Int.ofNat 9426,
    Int.ofNat 1214, Int.ofNat 47, Int.negSucc 46, Int.negSucc 19, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 33984838663, Int.ofNat 53682819675, Int.ofNat 78914007310, Int.negSucc 253183045279, Int.ofNat 562538096222, Int.negSucc 929892683270, Int.ofNat 1399112061261, Int.negSucc 1832678574707,
    Int.ofNat 2143326583023, Int.negSucc 2073246819685, Int.ofNat 1366507963246, Int.ofNat 103940245206, Int.negSucc 1948158773750, Int.ofNat 2995205243578, Int.negSucc 2201489106280, Int.negSucc 274974820633,
    Int.ofNat 2327787751424, Int.negSucc 2141699625868, Int.ofNat 16277521210, Int.ofNat 1531815361347, Int.negSucc 1079445804590, Int.negSucc 303368543588, Int.ofNat 794091036061, Int.negSucc 159046445700,
    Int.negSucc 299220867178, Int.ofNat 157639038117, Int.ofNat 139369653460, Int.negSucc 92650062519, Int.negSucc 82109694926, Int.ofNat 50446798325, Int.negSucc 13165014081, Int.negSucc 19746031464,
    Int.ofNat 22008103886, Int.negSucc 13384947386, Int.ofNat 25955032714, Int.ofNat 37337868872, Int.negSucc 32867964985, Int.negSucc 18560102904, Int.ofNat 11018234499, Int.negSucc 35985070039,
    Int.ofNat 1176377134, Int.ofNat 73433001869, Int.ofNat 470239465, Int.negSucc 68088886239, Int.negSucc 8890072688, Int.ofNat 43644661451, Int.ofNat 15978246718, Int.negSucc 25960396137,
    Int.negSucc 16183037495, Int.ofNat 16851630872, Int.ofNat 12336243184, Int.negSucc 9259362307, Int.negSucc 9571856882, Int.ofNat 1304324481, Int.ofNat 6913982828, Int.ofNat 4376175379,
    Int.negSucc 1125042208, Int.negSucc 3312435771, Int.negSucc 2309874530, Int.negSucc 648440977, Int.ofNat 386924700, Int.ofNat 601043858, Int.ofNat 441241409, Int.ofNat 237647405,
    Int.ofNat 101574480, Int.ofNat 37116768, Int.ofNat 11423613, Int.ofNat 3129175, Int.ofNat 733763, Int.ofNat 155112, Int.ofNat 27641, Int.ofNat 4155,
    Int.ofNat 374, Int.negSucc 56, Int.negSucc 39, Int.negSucc 17, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 431583654440, Int.ofNat 868768969343, Int.negSucc 841373745032, Int.ofNat 810425210857, Int.negSucc 723406362731, Int.ofNat 586000256996, Int.negSucc 347471423273, Int.negSucc 2891482432,
    Int.ofNat 465076968727, Int.negSucc 1000801830975, Int.ofNat 1437918261210, Int.negSucc 1569001021692, Int.ofNat 1041758383250, Int.ofNat 104010009872, Int.negSucc 1440526078224, Int.ofNat 1881983451252,
    Int.negSucc 962056136602, Int.negSucc 731532455566, Int.ofNat 1555561874400, Int.negSucc 821154882224, Int.negSucc 498306374539, Int.ofNat 920777091118, Int.negSucc 217480724864, Int.negSucc 378124205516,
    Int.ofNat 283751385142, Int.ofNat 135175563931, Int.negSucc 168955914282, Int.negSucc 64640248440, Int.ofNat 99227446607, Int.negSucc 25202063665, Int.negSucc 60974831443, Int.ofNat 32386742503,
    Int.ofNat 4458185033, Int.ofNat 12085559484, Int.ofNat 48577505895, Int.negSucc 30274759469, Int.negSucc 41003424135, Int.ofNat 41465693045, Int.negSucc 14097986780, Int.negSucc 59827755538,
    Int.ofNat 47730194631, Int.ofNat 70308431228, Int.negSucc 37187360302, Int.negSucc 68204298956, Int.ofNat 15396062144, Int.ofNat 55788945661, Int.negSucc 5497575085, Int.negSucc 37038427451,
    Int.ofNat 2096077469, Int.ofNat 20343544545, Int.ofNat 2605539143, Int.negSucc 10489569800, Int.negSucc 7156124161, Int.ofNat 3969857093, Int.ofNat 7627224759, Int.ofNat 2297798023,
    Int.negSucc 2426389247, Int.negSucc 3284292551, Int.negSucc 1809378207, Int.negSucc 151750451, Int.ofNat 556506569, Int.ofNat 585251923, Int.ofNat 374822615, Int.ofNat 180612576,
    Int.ofNat 72536041, Int.ofNat 24147269, Int.ofNat 7090716, Int.ofNat 1767912, Int.ofNat 396709, Int.ofNat 75331, Int.ofNat 12524, Int.ofNat 1496,
    Int.ofNat 8, Int.negSucc 66, Int.negSucc 35, Int.negSucc 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 232485424782, Int.ofNat 477187120430, Int.negSucc 504477738752, Int.ofNat 550322650201, Int.negSucc 606319313597, Int.ofNat 656556254233, Int.negSucc 694314420922, Int.ofNat 666087033322,
    Int.negSucc 569847195589, Int.ofNat 315071070529, Int.ofNat 49233815392, Int.negSucc 563671413107, Int.ofNat 976015140857, Int.negSucc 1127211229903, Int.ofNat 653728624831, Int.ofNat 250932834170,
    Int.negSucc 1120507584787, Int.ofNat 1137929464042, Int.negSucc 247938378410, Int.negSucc 734664930253, Int.ofNat 874515550763, Int.negSucc 113418163588, Int.negSucc 470901946105, Int.ofNat 365244305044,
    Int.ofNat 138245077729, Int.negSucc 257952891742, Int.negSucc 8813816414, Int.ofNat 134245654289, Int.negSucc 66792908926, Int.negSucc 70194139231, Int.ofNat 35843018824, Int.ofNat 23927438638,
    Int.ofNat 9020574358, Int.ofNat 15164846913, Int.negSucc 5045771536, Int.negSucc 15393147175, Int.ofNat 14092214786, Int.negSucc 7368643931, Int.negSucc 48317592100, Int.ofNat 2817758606,
    Int.ofNat 71815061195, Int.ofNat 26001110123, Int.negSucc 71882719542, Int.negSucc 40008065505, Int.ofNat 53743645760, Int.ofNat 31874256849, Int.negSucc 28561156150, Int.negSucc 21152754880,
    Int.ofNat 9655563072, Int.ofNat 16698860796, Int.negSucc 917241218, Int.negSucc 13536092861, Int.negSucc 3417927463, Int.ofNat 7482517228, Int.ofNat 6131934610, Int.ofNat 362942175,
    Int.negSucc 3293740512, Int.negSucc 3067199400, Int.negSucc 1113567735, Int.ofNat 227530599, Int.ofNat 653460405, Int.ofNat 534064788, Int.ofNat 297243764, Int.ofNat 132629787,
    Int.ofNat 48043256, Int.ofNat 15173762, Int.ofNat 4028783, Int.ofNat 958815, Int.ofNat 192778, Int.ofNat 34535, Int.ofNat 4798, Int.ofNat 350,
    Int.negSucc 90, Int.negSucc 69, Int.negSucc 21, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_6_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 19376644437, Int.negSucc 45235831115, Int.ofNat 7034894190, Int.ofNat 17958592721, Int.negSucc 95378336487, Int.ofNat 156101550054, Int.negSucc 277042912735, Int.ofNat 362732858109,
    Int.negSucc 494311805965, Int.ofNat 531725990559, Int.negSucc 547007852172, Int.ofNat 364373761528, Int.negSucc 81725859710, Int.negSucc 378408137845, Int.ofNat 733749034001, Int.negSucc 812844220670,
    Int.ofNat 386494516717, Int.ofNat 330699582999, Int.negSucc 781574249476, Int.ofNat 593097044768, Int.ofNat 122256962114, Int.negSucc 525967635629, Int.ofNat 329829167203, Int.ofNat 190863429921,
    Int.negSucc 327774458285, Int.ofNat 29316823895, Int.ofNat 179867288090, Int.negSucc 134485877901, Int.negSucc 61744809543, Int.ofNat 64370405854, Int.ofNat 5626562266, Int.ofNat 12273100749,
    Int.negSucc 2448880588, Int.ofNat 1381626900, Int.ofNat 31844234965, Int.negSucc 18169110816, Int.negSucc 40765337777, Int.ofNat 5062850805, Int.negSucc 4306601215, Int.ofNat 8589300141,
    Int.ofNat 59323019533, Int.negSucc 9869808520, Int.negSucc 71810295316, Int.negSucc 487802511, Int.ofNat 51149477185, Int.ofNat 13913091870, Int.negSucc 31002153019, Int.negSucc 18938239665,
    Int.ofNat 20287897488, Int.ofNat 15536138951, Int.negSucc 11603662235, Int.negSucc 11409141193, Int.ofNat 2230227323, Int.ofNat 7973683538, Int.ofNat 4594772203, Int.negSucc 1640643264,
    Int.negSucc 3821035584, Int.negSucc 2384241580, Int.negSucc 508152173, Int.ofNat 533163660, Int.ofNat 670535371, Int.ofNat 449533249, Int.ofNat 226370803, Int.ofNat 89934476,
    Int.ofNat 30681077, Int.ofNat 8694903, Int.ofNat 2195771, Int.ofNat 466058, Int.ofNat 88769, Int.ofNat 13598, Int.ofNat 1495, Int.negSucc 52,
    Int.negSucc 122, Int.negSucc 43, Int.negSucc 17, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 123726911660, Int.negSucc 270919508355, Int.ofNat 241534747468, Int.negSucc 257492536180, Int.ofNat 213330965671, Int.negSucc 209046392292, Int.ofNat 131167042094, Int.negSucc 84314931992,
    Int.negSucc 47648779674, Int.ofNat 149474480822, Int.negSucc 317454107803, Int.ofNat 413975528376, Int.negSucc 481119237336, Int.ofNat 378019917064, Int.negSucc 130670248895, Int.negSucc 235210130153,
    Int.ofNat 537349321201, Int.negSucc 512843551849, Int.ofNat 164912182670, Int.ofNat 340018233890, Int.negSucc 461507193055, Int.ofNat 170951334402, Int.ofNat 275031386766, Int.negSucc 335867509213,
    Int.ofNat 10229109492, Int.ofNat 226135767823, Int.negSucc 183279308488, Int.negSucc 66865844994, Int.ofNat 111098334239, Int.negSucc 23826101657, Int.negSucc 5150305368, Int.ofNat 18493343308,
    Int.ofNat 1394394224, Int.ofNat 42470848562, Int.negSucc 22460862751, Int.negSucc 67333184954, Int.ofNat 34891298205, Int.ofNat 16559945944, Int.negSucc 49891554263, Int.ofNat 42956059111,
    Int.ofNat 61436136713, Int.negSucc 50886114700, Int.negSucc 66251491994, Int.ofNat 28037632218, Int.ofNat 62113718251, Int.negSucc 12127587073, Int.negSucc 46271307487, Int.ofNat 5917676175,
    Int.ofNat 26767805768, Int.ofNat 488089094, Int.negSucc 13484059521, Int.negSucc 6913930457, Int.ofNat 5406875671, Int.ofNat 8558135833, Int.ofNat 1812742327, Int.negSucc 3294253761,
    Int.negSucc 3578613327, Int.negSucc 1672761136, Int.ofNat 92433661, Int.ofNat 700952211, Int.ofNat 616981466, Int.ofNat 359277227, Int.ofNat 158251394, Int.ofNat 58630834,
    Int.ofNat 17788504, Int.ofNat 4773035, Int.ofNat 1068426, Int.ofNat 214889, Int.ofNat 35341, Int.ofNat 4711, Int.ofNat 208, Int.negSucc 185,
    Int.negSucc 83, Int.negSucc 36, Int.negSucc 8, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 75220599434, Int.negSucc 180548252252, Int.ofNat 162308920370, Int.negSucc 203827098333, Int.ofNat 194193324184, Int.negSucc 241205256761, Int.ofNat 230065299755, Int.negSucc 264921735181,
    Int.ofNat 229160625561, Int.negSucc 216782707969, Int.ofNat 122472667891, Int.negSucc 27255683704, Int.negSucc 126160613158, Int.ofNat 260021965559, Int.negSucc 334424316032, Int.ofNat 298742405320,
    Int.negSucc 78672481750, Int.negSucc 168465473122, Int.ofNat 372772303326, Int.negSucc 244680114233, Int.negSucc 48431645856, Int.ofNat 328908761257, Int.negSucc 265657594138, Int.negSucc 64970086054,
    Int.ofNat 254262895966, Int.negSucc 188990183704, Int.negSucc 83571222704, Int.ofNat 144282675655, Int.negSucc 36324343669, Int.negSucc 32788082691, Int.ofNat 43355471515, Int.ofNat 17204841362,
    Int.ofNat 16830775735, Int.negSucc 20818163343, Int.negSucc 47933963201, Int.ofNat 28660527299, Int.ofNat 13867704379, Int.negSucc 55779339699, Int.ofNat 17462289291, Int.ofNat 80194621242,
    Int.negSucc 1909456442, Int.negSucc 87517817550, Int.negSucc 23446200053, Int.ofNat 74851854041, Int.ofNat 26573151721, Int.negSucc 46696134515, Int.negSucc 19518170830, Int.ofNat 19495331540,
    Int.ofNat 16753601544, Int.negSucc 4580729574, Int.negSucc 15280722965, Int.negSucc 2161817815, Int.ofNat 9714629810, Int.ofNat 6161028429, Int.negSucc 887732661, Int.negSucc 4051425985,
    Int.negSucc 3088733357, Int.negSucc 767389665, Int.ofNat 506826905, Int.ofNat 750387074, Int.ofNat 526896826, Int.ofNat 261324630, Int.ofNat 105886110, Int.ofNat 34522336,
    Int.ofNat 9860627, Int.ofNat 2328184, Int.ofNat 492867, Int.ofNat 85786, Int.ofNat 12806, Int.ofNat 1092, Int.negSucc 217, Int.negSucc 148,
    Int.negSucc 71, Int.negSucc 17, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 37858809019, Int.ofNat 42763572796, Int.negSucc 66880034688, Int.ofNat 25622534835, Int.negSucc 37866401065, Int.negSucc 12417750565, Int.ofNat 16260517909, Int.negSucc 73232613797,
    Int.ofNat 92716244088, Int.negSucc 141561568670, Int.ofNat 159590851774, Int.negSucc 161764271586, Int.ofNat 137779004332, Int.negSucc 45975129033, Int.negSucc 39073274554, Int.ofNat 182387857718,
    Int.negSucc 202347107746, Int.ofNat 177528437940, Int.ofNat 33392715853, Int.negSucc 212024167391, Int.ofNat 280646117443, Int.negSucc 121457190478, Int.negSucc 165771902990, Int.ofNat 253992031903,
    Int.negSucc 149327577578, Int.negSucc 106186154003, Int.ofNat 155787221347, Int.negSucc 36718503756, Int.negSucc 48177725751, Int.ofNat 51311271695, Int.ofNat 35969973004, Int.negSucc 4473687491,
    Int.negSucc 31984043379, Int.negSucc 5667970850, Int.ofNat 19100507266, Int.negSucc 27160054852, Int.negSucc 27142890266, Int.ofNat 25030929243, Int.ofNat 41623862108, Int.ofNat 26448877718,
    Int.negSucc 46842587781, Int.negSucc 62164817048, Int.ofNat 34864199861, Int.ofNat 55751174357, Int.negSucc 9804523422, Int.negSucc 36978501279, Int.negSucc 9488857034, Int.ofNat 25617649060,
    Int.ofNat 14044523795, Int.negSucc 16761808271, Int.negSucc 12053755826, Int.ofNat 5961431842, Int.ofNat 9384904715, Int.ofNat 3342055339, Int.negSucc 3078708724, Int.negSucc 4316553851,
    Int.negSucc 2032615488, Int.negSucc 40748930, Int.ofNat 766232037, Int.ofNat 706288716, Int.ofNat 403871919, Int.ofNat 180652877, Int.ofNat 63588098, Int.ofNat 19379523,
    Int.ofNat 4830371, Int.ofNat 1074964, Int.ofNat 196478, Int.ofNat 31643, Int.ofNat 3495, Int.negSucc 99, Int.negSucc 236, Int.negSucc 133,
    Int.negSucc 35, Int.negSucc 13, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30716510979, Int.ofNat 49914037901, Int.negSucc 60236404923, Int.ofNat 49555109591, Int.negSucc 54504797066, Int.ofNat 44636725625, Int.negSucc 37649531222, Int.ofNat 26587872074,
    Int.ofNat 78719783, Int.negSucc 14047761427, Int.ofNat 62677700807, Int.negSucc 72112588706, Int.ofNat 123610913762, Int.negSucc 97402709933, Int.ofNat 99848325561, Int.ofNat 2619652626,
    Int.negSucc 77492347482, Int.ofNat 193329283424, Int.negSucc 207532617471, Int.ofNat 117519998359, Int.ofNat 53194905685, Int.negSucc 232509060491, Int.ofNat 205400561251, Int.negSucc 69679480903,
    Int.negSucc 135575902239, Int.ofNat 147226194249, Int.negSucc 27371764430, Int.negSucc 53636759763, Int.ofNat 52882600393, Int.ofNat 42010093775, Int.negSucc 8169998719, Int.negSucc 42596832779,
    Int.ofNat 19458742973, Int.ofNat 21600927120, Int.negSucc 70813306336, Int.negSucc 4363272557, Int.ofNat 57856083955, Int.negSucc 9781844908, Int.ofNat 16448230310, Int.ofNat 20769642627,
    Int.negSucc 60480592529, Int.negSucc 33571518524, Int.ofNat 50697383070, Int.ofNat 47132719865, Int.negSucc 29579757326, Int.negSucc 47255095974, Int.ofNat 17775006128, Int.ofNat 33108741051,
    Int.negSucc 7784081756, Int.negSucc 18588177966, Int.negSucc 2776556317, Int.ofNat 8985688796, Int.ofNat 8327535652, Int.negSucc 208555945, Int.negSucc 4695400455, Int.negSucc 3497024203,
    Int.negSucc 1030741094, Int.ofNat 552470714, Int.ofNat 847881505, Int.ofNat 581587259, Int.ofNat 290933630, Int.ofNat 111207751, Int.ofNat 36263740, Int.ofNat 9553751,
    Int.ofNat 2234674, Int.ofNat 427131, Int.ofNat 72801, Int.ofNat 9254, Int.ofNat 443, Int.negSucc 329, Int.negSucc 230, Int.negSucc 69,
    Int.negSucc 27, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36023053126, Int.ofNat 76780343738, Int.negSucc 72372663373, Int.ofNat 79097360931, Int.negSucc 72088418677, Int.ofNat 80960787615, Int.negSucc 66791850608, Int.ofNat 75538944637,
    Int.negSucc 47575124914, Int.ofNat 50604623619, Int.negSucc 1529207835, Int.negSucc 7820535471, Int.ofNat 77766159978, Int.negSucc 95263861917, Int.ofNat 157945953123, Int.negSucc 147356001672,
    Int.ofNat 134237406668, Int.negSucc 45556460729, Int.negSucc 71126641431, Int.ofNat 162075015431, Int.negSucc 210785499446, Int.ofNat 97441368417, Int.ofNat 21521650254, Int.negSucc 152636181095,
    Int.ofNat 112412543370, Int.ofNat 433658786, Int.negSucc 54984035387, Int.ofNat 50989374450, Int.ofNat 43420077128, Int.negSucc 9096739483, Int.negSucc 42638217059, Int.ofNat 24180537719,
    Int.ofNat 22596854062, Int.negSucc 87168610199, Int.ofNat 3398792321, Int.ofNat 78123287364, Int.negSucc 37802742389, Int.negSucc 5098787004, Int.ofNat 66923705271, Int.negSucc 30307260576,
    Int.negSucc 85267695128, Int.ofNat 14341024686, Int.ofNat 89440585544, Int.ofNat 2320916047, Int.negSucc 70656574054, Int.negSucc 5719640569, Int.ofNat 39262556932, Int.ofNat 9252204505,
    Int.negSucc 15606887532, Int.negSucc 13638789111, Int.ofNat 3251005107, Int.ofNat 12057529960, Int.ofNat 4334751053, Int.negSucc 3528343239, Int.negSucc 4724548677, Int.negSucc 2444163896,
    Int.negSucc 8352744, Int.ofNat 871848428, Int.ofNat 774614654, Int.ofNat 441650370, Int.ofNat 184709489, Int.ofNat 64658179, Int.ofNat 18031867, Int.ofNat 4434715,
    Int.ofNat 884596, Int.ofNat 157931, Int.ofNat 21926, Int.ofNat 1967, Int.negSucc 366, Int.negSucc 366, Int.negSucc 128, Int.negSucc 55,
    Int.negSucc 10, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9963647277, Int.ofNat 38409213257, Int.negSucc 24834050529, Int.ofNat 50507201161, Int.negSucc 39506171093, Int.ofNat 74056031415, Int.negSucc 62926218574, Int.ofNat 105696963356,
    Int.negSucc 90278878095, Int.ofNat 135069379612, Int.negSucc 108252750513, Int.ofNat 139767110108, Int.negSucc 91887330756, Int.ofNat 87563247021, Int.negSucc 15896645224, Int.negSucc 34266792371,
    Int.ofNat 98619779343, Int.negSucc 152527508065, Int.ofNat 129325272484, Int.negSucc 106585637891, Int.negSucc 24863177393, Int.ofNat 76152723054, Int.negSucc 123071530018, Int.ofNat 55225352931,
    Int.ofNat 38040161210, Int.negSucc 43409044215, Int.ofNat 33144558134, Int.ofNat 48247629647, Int.negSucc 10862287217, Int.negSucc 43449791656, Int.ofNat 27569234647, Int.ofNat 15943398762,
    Int.negSucc 85345120727, Int.ofNat 11789833632, Int.ofNat 70115571420, Int.negSucc 45702972015, Int.negSucc 4899721826, Int.ofNat 75044665431, Int.negSucc 7045403475, Int.negSucc 92802942889,
    Int.negSucc 25249555012, Int.ofNat 90972731481, Int.ofNat 39416501611, Int.negSucc 61539291096, Int.negSucc 32129700472, Int.ofNat 23178322046, Int.ofNat 25957917203, Int.negSucc 231744326,
    Int.negSucc 21519058387, Int.negSucc 7406299859, Int.ofNat 12226362243, Int.ofNat 9405725220, Int.negSucc 388095379, Int.negSucc 5100388817, Int.negSucc 4091472773, Int.negSucc 997929053,
    Int.ofNat 673866383, Int.ofNat 941835322, Int.ofNat 630536906, Int.ofNat 291399374, Int.ofNat 109929186, Int.ofNat 32507110, Int.ofNat 8410907, Int.ofNat 1749308,
    Int.ofNat 325413, Int.ofNat 47999, Int.ofNat 5510, Int.negSucc 210, Int.negSucc 529, Int.negSucc 222, Int.negSucc 104, Int.negSucc 20,
    Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56427594903, Int.negSucc 72967866243, Int.ofNat 112182035454, Int.negSucc 70813692643, Int.ofNat 108460376603, Int.negSucc 64002031372, Int.ofNat 96661051206, Int.negSucc 47836450317,
    Int.ofNat 69330462399, Int.negSucc 17168558170, Int.ofNat 20373762560, Int.ofNat 28263248555, Int.negSucc 45630003515, Int.ofNat 73673678016, Int.negSucc 100259871398, Int.ofNat 81941767384,
    Int.negSucc 92855660163, Int.ofNat 18046033146, Int.negSucc 5880125395, Int.negSucc 71203030979, Int.ofNat 60029937281, Int.negSucc 46451783688, Int.ofNat 2224656970, Int.ofNat 50259308343,
    Int.negSucc 10024803198, Int.negSucc 2485818771, Int.ofNat 48227216214, Int.ofNat 627316317, Int.negSucc 54443294208, Int.ofNat 34354350793, Int.ofNat 14054305063, Int.negSucc 88352049473,
    Int.ofNat 25946447114, Int.ofNat 52392050797, Int.negSucc 53827257298, Int.ofNat 20059642178, Int.ofNat 64201915574, Int.negSucc 12470583741, Int.negSucc 65085637731, Int.negSucc 40470262466,
    Int.ofNat 53181214676, Int.ofNat 58003594538, Int.negSucc 19860336373, Int.negSucc 44836206323, Int.negSucc 13535939497, Int.ofNat 32256981755, Int.ofNat 24416593782, Int.negSucc 21410090720,
    Int.negSucc 19858557626, Int.ofNat 7304415097, Int.ofNat 13061480776, Int.ofNat 4564879813, Int.negSucc 3989886852, Int.negSucc 5588681909, Int.negSucc 2411193502, Int.ofNat 143631863,
    Int.ofNat 1018844076, Int.ofNat 843534229, Int.ofNat 436630634, Int.ofNat 178343612, Int.ofNat 56023241, Int.ofNat 15259803, Int.ofNat 3308105, Int.ofNat 639573,
    Int.ofNat 98693, Int.ofNat 12882, Int.ofNat 406, Int.negSucc 679, Int.negSucc 360, Int.negSucc 185, Int.negSucc 40, Int.negSucc 16,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 523046048, Int.ofNat 24320560660, Int.ofNat 498852869, Int.ofNat 18890061539, Int.ofNat 5167343125, Int.ofNat 7666892468, Int.ofNat 12768482955, Int.negSucc 9185637107,
    Int.ofNat 21962112106, Int.negSucc 29141515814, Int.ofNat 28849479048, Int.negSucc 45182432238, Int.ofNat 26443975505, Int.negSucc 46330130743, Int.ofNat 8845444824, Int.negSucc 26370489962,
    Int.negSucc 16426169494, Int.negSucc 31389371, Int.negSucc 20568788941, Int.ofNat 2358564266, Int.ofNat 8894004917, Int.negSucc 3659419891, Int.ofNat 9310063787, Int.ofNat 38427964371,
    Int.negSucc 29032558260, Int.ofNat 28394118623, Int.ofNat 35997301335, Int.negSucc 70340491804, Int.ofNat 30573937171, Int.ofNat 27114197747, Int.negSucc 102596697023, Int.ofNat 35122187240,
    Int.ofNat 48285218094, Int.negSucc 68510174907, Int.ofNat 47873137520, Int.ofNat 58117531106, Int.negSucc 38551205996, Int.negSucc 31081550632, Int.negSucc 26708964697, Int.ofNat 863107268,
    Int.ofNat 48317984704, Int.ofNat 36041527691, Int.negSucc 34942630812, Int.negSucc 57927730593, Int.ofNat 22654046781, Int.ofNat 49624410333, Int.negSucc 11288255386, Int.negSucc 29008537126,
    Int.negSucc 2459011716, Int.ofNat 13121076078, Int.ofNat 10413558540, Int.negSucc 973448853, Int.negSucc 6401751363, Int.negSucc 4113253114, Int.negSucc 804728431, Int.ofNat 922566788,
    Int.ofNat 1051134609, Int.ofNat 621248030, Int.ofNat 276301233, Int.ofNat 92383074, Int.ofNat 26506141, Int.ofNat 5988856, Int.ofNat 1202030, Int.ofNat 192379,
    Int.ofNat 27066, Int.ofNat 1935, Int.negSucc 727, Int.negSucc 544, Int.negSucc 308, Int.negSucc 76, Int.negSucc 30, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15921410113, Int.negSucc 28090660330, Int.ofNat 29558500571, Int.negSucc 25059748717, Int.ofNat 22283177076, Int.negSucc 18241321936, Int.ofNat 9105342286, Int.negSucc 6743550169,
    Int.negSucc 10223931919, Int.ofNat 9107016580, Int.negSucc 33368071023, Int.ofNat 25986009153, Int.negSucc 53591407016, Int.ofNat 36824936632, Int.negSucc 60236902389, Int.ofNat 33256335942,
    Int.negSucc 43289818052, Int.ofNat 10994596881, Int.negSucc 352922508, Int.negSucc 24906492209, Int.ofNat 53469952047, Int.negSucc 48564805819, Int.ofNat 64852901421, Int.negSucc 3934187123,
    Int.negSucc 22680030524, Int.ofNat 81452856351, Int.negSucc 76350453580, Int.negSucc 1491463345, Int.ofNat 55113902456, Int.negSucc 116889050688, Int.ofNat 30322624905, Int.ofNat 64593918835,
    Int.negSucc 82607171166, Int.ofNat 59758429298, Int.ofNat 62789942479, Int.negSucc 64078808084, Int.negSucc 11020946782, Int.negSucc 610114604, Int.negSucc 39785672589, Int.ofNat 20322531029,
    Int.ofNat 82491264561, Int.negSucc 7524880782, Int.negSucc 92791193217, Int.ofNat 166704496, Int.ofNat 64907956271, Int.ofNat 6221560731, Int.negSucc 29748091028, Int.negSucc 14694776668,
    Int.ofNat 7992070917, Int.ofNat 15601446721, Int.ofNat 3928176854, Int.negSucc 5966657007, Int.negSucc 5826623028, Int.negSucc 2197278797, Int.ofNat 564126414, Int.ofNat 1207583434,
    Int.ofNat 838960706, Int.ofNat 409105650, Int.ofNat 145896272, Int.ofNat 44114831, Int.ofNat 10387561, Int.ofNat 2163471, Int.ofNat 357455, Int.ofNat 52753,
    Int.ofNat 5082, Int.negSucc 527, Int.negSucc 759, Int.negSucc 482, Int.negSucc 136, Int.negSucc 59, Int.negSucc 6, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23110862702, Int.negSucc 50330219556, Int.ofNat 50475148806, Int.negSucc 61076482687, Int.ofNat 62321609991, Int.negSucc 80576026595, Int.ofNat 78406829085, Int.negSucc 103448940017,
    Int.ofNat 91552385121, Int.negSucc 119127352154, Int.ofNat 90253046464, Int.negSucc 112192832255, Int.ofNat 62150785724, Int.negSucc 68827642728, Int.ofNat 4352221583, Int.ofNat 8500329715,
    Int.negSucc 62266199713, Int.ofNat 85339649578, Int.negSucc 89793128844, Int.ofNat 100447517311, Int.negSucc 34093018430, Int.ofNat 17497321463, Int.ofNat 74961362418, Int.negSucc 88454234493,
    Int.ofNat 91627263232, Int.negSucc 47899305956, Int.negSucc 65612713215, Int.ofNat 91099169939, Int.negSucc 111212637834, Int.ofNat 6937147618, Int.ofNat 95090604403, Int.negSucc 90800351967,
    Int.ofNat 51307277911, Int.ofNat 73539427386, Int.negSucc 77126626509, Int.negSucc 5993301030, Int.ofNat 19803990927, Int.negSucc 59452592665, Int.negSucc 7219604932, Int.ofNat 106307526454,
    Int.ofNat 22600910607, Int.negSucc 106739329805, Int.negSucc 25143514619, Int.ofNat 63284895517, Int.ofNat 24664275575, Int.negSucc 19240545875, Int.negSucc 25575241072, Int.negSucc 2598913733,
    Int.ofNat 18358893169, Int.ofNat 10148070573, Int.negSucc 3858053532, Int.negSucc 7166182679, Int.negSucc 3972228127, Int.negSucc 131199774, Int.ofNat 1254687444, Int.ofNat 1074544675,
    Int.ofNat 579426440, Int.ofNat 220869145, Int.ofNat 70406260, Int.ofNat 17273821, Int.ofNat 3732371, Int.ofNat 635172, Int.ofNat 96951, Int.ofNat 10872,
    Int.ofNat 126, Int.negSucc 965, Int.negSucc 702, Int.negSucc 231, Int.negSucc 108, Int.negSucc 13, Int.negSucc 4, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 81106026904, Int.ofNat 122331710006, Int.negSucc 159982814357, Int.ofNat 115512058717, Int.negSucc 150944684735, Int.ofNat 98259988125, Int.negSucc 128636882703, Int.ofNat 64885136552,
    Int.negSucc 85004991040, Int.ofNat 11749596889, Int.negSucc 16488042557, Int.negSucc 55251397892, Int.ofNat 66087392161, Int.negSucc 112647212682, Int.ofNat 129419450385, Int.negSucc 120903686843,
    Int.ofNat 126112746244, Int.negSucc 50227139843, Int.ofNat 34423668493, Int.ofNat 70259073180, Int.negSucc 86559169116, Int.ofNat 129381200905, Int.negSucc 104440427221, Int.ofNat 26524216359,
    Int.ofNat 29652143400, Int.negSucc 131087827606, Int.ofNat 110287577356, Int.negSucc 66232531329, Int.negSucc 40185007402, Int.ofNat 124918778637, Int.negSucc 87809925211, Int.ofNat 24510977348,
    Int.ofNat 89281913146, Int.negSucc 77517809904, Int.negSucc 10634913807, Int.ofNat 29478399877, Int.negSucc 64933838591, Int.negSucc 22679534217, Int.ofNat 111026252632, Int.ofNat 41969907554,
    Int.negSucc 100485590018, Int.negSucc 42307280161, Int.ofNat 44956800475, Int.ofNat 36852809559, Int.ofNat 1656021815, Int.negSucc 31299629643, Int.negSucc 17349489514, Int.ofNat 17307937826,
    Int.ofNat 16666324347, Int.ofNat 51232950, Int.negSucc 7723774736, Int.negSucc 5972937046, Int.negSucc 1201444256, Int.ofNat 1130970263, Int.ofNat 1303907708, Int.ofNat 785797587,
    Int.ofNat 320848649, Int.ofNat 107839479, Int.ofNat 27557754, Int.ofNat 6175527, Int.ofNat 1081393, Int.ofNat 169564, Int.ofNat 20705, Int.ofNat 1486,
    Int.negSucc 1091, Int.negSucc 948, Int.negSucc 372, Int.negSucc 186, Int.negSucc 25, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26409542923, Int.ofNat 19863002668, Int.negSucc 60050601136, Int.ofNat 37120338375, Int.negSucc 80590400767, Int.ofNat 69701283991, Int.negSucc 109901079173, Int.ofNat 111286865985,
    Int.negSucc 137449934311, Int.ofNat 147533619725, Int.negSucc 144946647545, Int.ofNat 154984669833, Int.negSucc 110461186626, Int.ofNat 109306158845, Int.negSucc 24261986842, Int.ofNat 8163735711,
    Int.ofNat 85834563954, Int.negSucc 101038346660, Int.ofNat 144100463713, Int.negSucc 127206390723, Int.ofNat 75488109488, Int.negSucc 19731100679, Int.negSucc 82984072133, Int.ofNat 114883330251,
    Int.negSucc 141359949902, Int.ofNat 73199633987, Int.ofNat 13970039330, Int.negSucc 100523116288, Int.ofNat 130661287104, Int.negSucc 59232407476, Int.negSucc 14777456570, Int.ofNat 108329570380,
    Int.negSucc 65888794604, Int.negSucc 26618412690, Int.ofNat 32394803732, Int.negSucc 64009106615, Int.negSucc 27445402024, Int.ofNat 109719113993, Int.ofNat 47164886549, Int.negSucc 85348807059,
    Int.negSucc 46035360170, Int.ofNat 17320143360, Int.ofNat 38550459915, Int.ofNat 28571558934, Int.negSucc 29738957632, Int.negSucc 33766076770, Int.ofNat 12005424578, Int.ofNat 22300408558,
    Int.ofNat 5505662792, Int.negSucc 7183405618, Int.negSucc 7970911485, Int.negSucc 2629782333, Int.ofNat 785191158, Int.ofNat 1496794270, Int.ofNat 1021634864, Int.ofNat 447717082,
    Int.ofNat 158649489, Int.ofNat 42203067, Int.ofNat 9804297, Int.ofNat 1765883, Int.ofNat 283703, Int.ofNat 36396, Int.ofNat 3819, Int.negSucc 1032,
    Int.negSucc 1173, Int.negSucc 567, Int.negSucc 306, Int.negSucc 47, Int.negSucc 19, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77715641418, Int.negSucc 139633436545, Int.ofNat 153869574249, Int.negSucc 133576822070, Int.ofNat 146698472941, Int.negSucc 117223288849, Int.ofNat 126991288943, Int.negSucc 83539715672,
    Int.ofNat 85812520874, Int.negSucc 26889390686, Int.ofNat 18477154594, Int.ofNat 48800812242, Int.negSucc 64764186273, Int.ofNat 120192860482, Int.negSucc 129322753863, Int.ofNat 143509203076,
    Int.negSucc 124330170532, Int.ofNat 79586718014, Int.negSucc 25674723372, Int.negSucc 52196154839, Int.ofNat 103196606680, Int.negSucc 141553876740, Int.ofNat 120941210504, Int.negSucc 72498569094,
    Int.negSucc 24906737490, Int.ofNat 87365806693, Int.negSucc 131705240064, Int.ofNat 95815987708, Int.ofNat 4616094977, Int.negSucc 50307553214, Int.ofNat 114922400324, Int.negSucc 41393041871,
    Int.negSucc 57961206220, Int.ofNat 29892182353, Int.negSucc 53850007067, Int.negSucc 28512967555, Int.ofNat 111609287784, Int.ofNat 44452104498, Int.negSucc 75448556185, Int.negSucc 39189445566,
    Int.negSucc 8516149658, Int.ofNat 30577554477, Int.ofNat 55256764672, Int.negSucc 21432340456, Int.negSucc 49024278022, Int.ofNat 3189340287, Int.ofNat 26094132905, Int.ofNat 11898966283,
    Int.negSucc 5431051323, Int.negSucc 9717221819, Int.negSucc 4337671150, Int.ofNat 191349551, Int.ofNat 1622216897, Int.ofNat 1275247613, Int.ofNat 600817196, Int.ofNat 224362147,
    Int.ofNat 62079274, Int.ofNat 14941300, Int.ofNat 2767472, Int.ofNat 455360, Int.ofNat 60164, Int.ofNat 7370, Int.negSucc 671, Int.negSucc 1303,
    Int.negSucc 815, Int.negSucc 477, Int.negSucc 83, Int.negSucc 35, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18287476230, Int.negSucc 30619812197, Int.ofNat 43176060152, Int.negSucc 44255726439, Int.ofNat 62208281300, Int.negSucc 69764786262, Int.ofNat 90382607597, Int.negSucc 101574441279,
    Int.ofNat 119401145072, Int.negSucc 127286157344, Int.ofNat 133789601809, Int.negSucc 126902069466, Int.ofNat 113236220852, Int.negSucc 80168804779, Int.ofNat 44911375181, Int.ofNat 13290675425,
    Int.negSucc 54417976476, Int.ofNat 109630941576, Int.negSucc 124891739458, Int.ofNat 126600318567, Int.negSucc 95965580340, Int.ofNat 19192957375, Int.ofNat 25070961644, Int.negSucc 115892916718,
    Int.ofNat 105528802267, Int.negSucc 90125739300, Int.ofNat 34455572863, Int.ofNat 80554453700, Int.negSucc 60836949085, Int.ofNat 85003702809, Int.negSucc 10729093572, Int.negSucc 95394600073,
    Int.ofNat 18406172047, Int.negSucc 25054116780, Int.negSucc 28156867240, Int.ofNat 113783575185, Int.ofNat 41932595470, Int.negSucc 78948686094, Int.negSucc 29669676720, Int.negSucc 22614510021,
    Int.ofNat 18109181129, Int.ofNat 75749319638, Int.negSucc 9429896243, Int.negSucc 60883040737, Int.negSucc 7381234644, Int.ofNat 27646130912, Int.ofNat 18415992906, Int.negSucc 2619314860,
    Int.negSucc 11008391621, Int.negSucc 6193147850, Int.negSucc 638964529, Int.ofNat 1655722016, Int.ofNat 1531112839, Int.ofNat 776334676, Int.ofNat 305255944, Int.ofNat 87761083,
    Int.ofNat 21865602, Int.ofNat 4163873, Int.ofNat 702041, Int.ofNat 94551, Int.ofNat 12337, Int.ofNat 102, Int.negSucc 1250, Int.negSucc 1103,
    Int.negSucc 703, Int.negSucc 144, Int.negSucc 64, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 54263188367, Int.ofNat 112071069144, Int.negSucc 106238354201, Int.ofNat 109164901953, Int.negSucc 97631743409, Int.ofNat 100110801743, Int.negSucc 77953716378, Int.ofNat 79219778883,
    Int.negSucc 41456711890, Int.ofNat 40938900460, Int.ofNat 13723578506, Int.negSucc 14609732873, Int.ofNat 77597661200, Int.negSucc 74084284693, Int.ofNat 121811602781, Int.negSucc 107891850953,
    Int.ofNat 106926177254, Int.negSucc 83840256020, Int.ofNat 16518717570, Int.negSucc 2450859525, Int.negSucc 95637957233, Int.ofNat 74723535449, Int.negSucc 113584642110, Int.ofNat 66422445546,
    Int.ofNat 9872737325, Int.negSucc 13972901596, Int.ofNat 115529766539, Int.negSucc 41144556149, Int.ofNat 14438375524, Int.ofNat 9774728136, Int.negSucc 112946342808, Int.negSucc 1782886787,
    Int.ofNat 23667168395, Int.negSucc 22216215458, Int.ofNat 104115916551, Int.ofNat 41980740940, Int.negSucc 93596920709, Int.negSucc 24354987262, Int.negSucc 20036701743, Int.ofNat 7638875115,
    Int.ofNat 86034342999, Int.ofNat 1948400110, Int.negSucc 68215695176, Int.negSucc 17424711358, Int.ofNat 27232049015, Int.ofNat 24229458559, Int.ofNat 839959158, Int.negSucc 11744238571,
    Int.negSucc 8032877292, Int.negSucc 1650962386, Int.ofNat 1586671777, Int.ofNat 1772295930, Int.ofNat 967145676, Int.ofNat 399880637, Int.ofNat 119302654, Int.ofNat 30740172,
    Int.ofNat 6015989, Int.ofNat 1040078, Int.ofNat 142186, Int.ofNat 18871, Int.ofNat 1344, Int.negSucc 925, Int.negSucc 1397, Int.negSucc 977,
    Int.negSucc 236, Int.negSucc 112, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1375263360, Int.ofNat 53437568027, Int.negSucc 7103768691, Int.ofNat 62488087587, Int.negSucc 19961307810, Int.ofNat 78815353995, Int.negSucc 40105412081, Int.ofNat 97604073604,
    Int.negSucc 63650701078, Int.ofNat 109283830973, Int.negSucc 82230230291, Int.ofNat 99643767678, Int.negSucc 83279899901, Int.ofNat 55688215274, Int.negSucc 55815973094, Int.negSucc 20015139371,
    Int.negSucc 2758471454, Int.negSucc 93049591315, Int.ofNat 48661642289, Int.negSucc 102934403316, Int.ofNat 58514155319, Int.negSucc 18013756794, Int.ofNat 17314044368, Int.ofNat 89326733009,
    Int.negSucc 23518519267, Int.ofNat 75075836213, Int.negSucc 11690935321, Int.negSucc 62836074763, Int.ofNat 7961969956, Int.negSucc 86850926105, Int.negSucc 20761743893, Int.ofNat 76045092459,
    Int.negSucc 7432679599, Int.ofNat 72360871109, Int.ofNat 40491116748, Int.negSucc 108573086741, Int.negSucc 24653495908, Int.negSucc 2219305480, Int.ofNat 3447916464, Int.ofNat 84676644429,
    Int.ofNat 8854755902, Int.negSucc 70961706234, Int.negSucc 24774621934, Int.ofNat 25660731253, Int.ofNat 28674850764, Int.ofNat 4357430976, Int.negSucc 11955254623, Int.negSucc 9691337358,
    Int.negSucc 2750331763, Int.ofNat 1423261393, Int.ofNat 1983462897, Int.ofNat 1163242670, Int.ofNat 504762075, Int.ofNat 156033236, Int.ofNat 41532680, Int.ofNat 8348343,
    Int.ofNat 1480663, Int.ofNat 205379, Int.ofNat 27099, Int.ofNat 3028, Int.negSucc 283, Int.negSucc 1641, Int.negSucc 1276, Int.negSucc 371,
    Int.negSucc 187, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38416937444, Int.negSucc 63524375606, Int.ofNat 74359948978, Int.negSucc 64281543332, Int.ofNat 65878374390, Int.negSucc 64097988105, Int.ofNat 48614075852, Int.negSucc 59740261477,
    Int.ofNat 19619718267, Int.negSucc 47287717035, Int.negSucc 20865655569, Int.negSucc 24412052897, Int.negSucc 64403769522, Int.ofNat 5916447497, Int.negSucc 90927124541, Int.ofNat 32728056992,
    Int.negSucc 74761572903, Int.ofNat 40766229545, Int.negSucc 7728010024, Int.ofNat 24031198762, Int.ofNat 70600982926, Int.negSucc 983015822, Int.ofNat 79877669058, Int.negSucc 7612625508,
    Int.negSucc 12717856141, Int.ofNat 821444966, Int.negSucc 95512618472, Int.negSucc 10187499618, Int.negSucc 20420404307, Int.negSucc 25897938275, Int.ofNat 105071220646, Int.ofNat 11867906545,
    Int.ofNat 20521033642, Int.ofNat 32548435445, Int.negSucc 110967594755, Int.negSucc 26634509556, Int.ofNat 24093264003, Int.ofNat 5603368016, Int.ofNat 72595723930, Int.ofNat 9383108285,
    Int.negSucc 69646492458, Int.negSucc 27933401870, Int.ofNat 23922880542, Int.ofNat 31344136651, Int.ofNat 7299216912, Int.negSucc 11787035628, Int.negSucc 11027923586, Int.negSucc 3816172410,
    Int.ofNat 1193292929, Int.ofNat 2153617058, Int.ofNat 1352705317, Int.ofNat 614408108, Int.ofNat 196431674, Int.ofNat 53947360, Int.ofNat 11129284, Int.ofNat 2025168,
    Int.ofNat 285480, Int.ofNat 37157, Int.ofNat 5021, Int.ofNat 652, Int.negSucc 1762, Int.negSucc 1558, Int.negSucc 562, Int.negSucc 299,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14322846115, Int.negSucc 44648312419, Int.negSucc 27117462709, Int.negSucc 49955519905, Int.negSucc 22353248249, Int.negSucc 59119977192, Int.negSucc 14042440457, Int.negSucc 68582927384,
    Int.negSucc 2412455742, Int.negSucc 71932589357, Int.ofNat 10840546314, Int.negSucc 60511903283, Int.ofNat 22015736890, Int.negSucc 27611575784, Int.ofNat 26469666198, Int.ofNat 22578001529,
    Int.ofNat 22008005047, Int.ofNat 65920045291, Int.ofNat 12442872054, Int.ofNat 63955417982, Int.ofNat 5340625246, Int.negSucc 268325023, Int.ofNat 1480619361, Int.negSucc 74963502032,
    Int.negSucc 9326009762, Int.negSucc 60362680108, Int.negSucc 25300096490, Int.ofNat 51404509473, Int.negSucc 14194165423, Int.ofNat 91939788855, Int.ofNat 25857699534, Int.negSucc 35388744316,
    Int.ofNat 18366504566, Int.negSucc 93115729343, Int.negSucc 25075608601, Int.ofNat 49525483018, Int.ofNat 10483772913, Int.ofNat 52499593281, Int.ofNat 4175783888, Int.negSucc 64844674644,
    Int.negSucc 26394136200, Int.ofNat 22782728195, Int.ofNat 32085175676, Int.ofNat 9132245170, Int.negSucc 11445452280, Int.negSucc 11944163972, Int.negSucc 4720539484, Int.ofNat 939811060,
    Int.ofNat 2277675286, Int.ofNat 1523035258, Int.ofNat 721679235, Int.ofNat 238133921, Int.ofNat 67389166, Int.ofNat 14256197, Int.ofNat 2660811, Int.ofNat 382104,
    Int.ofNat 49172, Int.ofNat 7102, Int.ofNat 1766, Int.negSucc 1682, Int.negSucc 1759, Int.negSucc 817, Int.negSucc 460, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18427955102, Int.ofNat 1318337738, Int.negSucc 34874672474, Int.ofNat 3361476905, Int.negSucc 28412048730, Int.ofNat 7195901791, Int.negSucc 16215194634, Int.ofNat 12206030848,
    Int.ofNat 2639762039, Int.ofNat 17313607183, Int.ofNat 26675174493, Int.ofNat 21108039572, Int.ofNat 49288435209, Int.ofNat 22338143134, Int.ofNat 57545536472, Int.ofNat 20452958489,
    Int.ofNat 37049124588, Int.ofNat 15328463320, Int.negSucc 13391473436, Int.ofNat 5971014586, Int.negSucc 64334963633, Int.negSucc 8962390820, Int.negSucc 62337860427, Int.negSucc 24561784394,
    Int.ofNat 13306224425, Int.negSucc 23687087610, Int.ofNat 86005441489, Int.ofNat 4506864383, Int.ofNat 41542854899, Int.ofNat 27790491293, Int.negSucc 73697993901, Int.ofNat 3813715455,
    Int.negSucc 56998125527, Int.negSucc 17961509619, Int.ofNat 65371316813, Int.ofNat 13309427981, Int.ofNat 28328268632, Int.negSucc 4011345094, Int.negSucc 56937772705, Int.negSucc 20690321856,
    Int.ofNat 22485347541, Int.ofNat 30941318109, Int.ofNat 9542386997, Int.negSucc 11121878366, Int.negSucc 12388036503, Int.negSucc 5350204452, Int.ofNat 712262473, Int.ofNat 2356336528,
    Int.ofNat 1662582114, Int.ofNat 818509835, Int.ofNat 278106671, Int.ofNat 80979236, Int.ofNat 17551274, Int.ofNat 3358080, Int.ofNat 492381, Int.ofNat 63177,
    Int.ofNat 9015, Int.ofNat 2859, Int.negSucc 1335, Int.negSucc 1804, Int.negSucc 1141, Int.negSucc 679, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8791894048, Int.ofNat 40340844684, Int.ofNat 18268466954, Int.ofNat 42297539048, Int.ofNat 20180161431, Int.ofNat 45067072854, Int.ofNat 22864283459, Int.ofNat 46106132715,
    Int.ofNat 25492152719, Int.ofNat 41347334458, Int.ofNat 26820031668, Int.ofNat 26074030160, Int.ofNat 25243364175, Int.negSucc 2039151633, Int.ofNat 19055901288, Int.negSucc 37464915305,
    Int.ofNat 7168932979, Int.negSucc 62263174705, Int.negSucc 9242412531, Int.negSucc 51284697199, Int.negSucc 24235593250, Int.ofNat 4359254726, Int.negSucc 26707286366, Int.ofNat 67432089001,
    Int.negSucc 8803408771, Int.ofNat 65898972270, Int.ofNat 17142945877, Int.negSucc 18882841056, Int.ofNat 19786362468, Int.negSucc 79971774641, Int.negSucc 4554685816, Int.negSucc 13539223719,
    Int.negSucc 8017970306, Int.ofNat 66579937635, Int.ofNat 11062272808, Int.ofNat 4668417540, Int.negSucc 11533884343, Int.negSucc 46273081954, Int.negSucc 12211507959, Int.ofNat 22696718759,
    Int.ofNat 28086915672, Int.ofNat 8497313654, Int.negSucc 10926008134, Int.negSucc 12348120747, Int.negSucc 5625906195, Int.ofNat 555328842, Int.ofNat 2394291400, Int.ofNat 1761788713,
    Int.ofNat 896882301, Int.ofNat 312984164, Int.ofNat 93631859, Int.ofNat 20772003, Int.ofNat 4071152, Int.ofNat 610498, Int.ofNat 78944, Int.ofNat 10544,
    Int.ofNat 3689, Int.negSucc 688, Int.negSucc 1625, Int.negSucc 1530, Int.negSucc 963, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4336165435, Int.ofNat 30351713806, Int.ofNat 6670943563, Int.ofNat 30260567532, Int.ofNat 473258202, Int.ofNat 29619524400, Int.negSucc 10258066195, Int.ofNat 27540156035,
    Int.negSucc 25218310859, Int.ofNat 22838336229, Int.negSucc 42097564166, Int.ofNat 14413643664, Int.negSucc 55058261339, Int.ofNat 2024366919, Int.negSucc 54564778643, Int.negSucc 12554982877,
    Int.negSucc 31308707724, Int.negSucc 24548061682, Int.ofNat 13905957871, Int.negSucc 26910960792, Int.ofNat 59079995342, Int.negSucc 14892249404, Int.ofNat 65082000400, Int.ofNat 6204626986,
    Int.ofNat 11439748935, Int.ofNat 18889383048, Int.negSucc 57631278415, Int.ofNat 10035885643, Int.negSucc 55690875887, Int.negSucc 4969077016, Int.ofNat 22795731658, Int.negSucc 437525476,
    Int.ofNat 53473937091, Int.ofNat 4104263356, Int.negSucc 14079477097, Int.negSucc 15337366409, Int.negSucc 33538517069, Int.negSucc 2851286046, Int.ofNat 22689624621, Int.ofNat 23799056890,
    Int.ofNat 6243186890, Int.negSucc 10850972575, Int.negSucc 11844019670, Int.negSucc 5515307792, Int.ofNat 498452320, Int.ofNat 2397446040, Int.ofNat 1814071052, Int.ofNat 949891118,
    Int.ofNat 339522477, Int.ofNat 104188715, Int.ofNat 23637399, Int.ofNat 4741968, Int.ofNat 727820, Int.ofNat 95800, Int.ofNat 11583, Int.ofNat 4049,
    Int.ofNat 234, Int.negSucc 1172, Int.negSucc 1974, Int.negSucc 1314, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8829232584, Int.negSucc 51315156685, Int.ofNat 16695415441, Int.negSucc 52231772930, Int.ofNat 13695346893, Int.negSucc 53001284779, Int.ofNat 8411926558, Int.negSucc 51395546237,
    Int.ofNat 736221098, Int.negSucc 44104823181, Int.negSucc 8836023953, Int.negSucc 27594189574, Int.negSucc 18641068227, Int.negSucc 445429278, Int.negSucc 25545064206, Int.ofNat 32785667727,
    Int.negSucc 25598658408, Int.ofNat 58447865620, Int.negSucc 16352000853, Int.ofNat 57034065163, Int.negSucc 373019394, Int.ofNat 18375276583, Int.ofNat 13263224978, Int.negSucc 37146358501,
    Int.ofNat 14628681693, Int.negSucc 59140458719, Int.ofNat 4899709873, Int.negSucc 16896105663, Int.negSucc 1446064834, Int.ofNat 41191892665, Int.ofNat 1119957305, Int.ofNat 31430604850,
    Int.negSucc 4301088406, Int.negSucc 24789065604, Int.negSucc 14090178379, Int.negSucc 20020519389, Int.ofNat 5440546314, Int.ofNat 21684607705, Int.ofNat 18466810655, Int.ofNat 3240572848,
    Int.negSucc 10782818047, Int.negSucc 10919352381, Int.negSucc 5037532402, Int.ofNat 548985305, Int.ofNat 2370218814, Int.ofNat 1816277422, Int.ofNat 972705604, Int.ofNat 355088894,
    Int.ofNat 111589725, Int.ofNat 25866864, Int.ofNat 5307665, Int.ofNat 833761, Int.ofNat 112520, Int.ofNat 12176, Int.ofNat 3842, Int.ofNat 1344,
    Int.negSucc 443, Int.negSucc 2447, Int.negSucc 1723, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8649495375, Int.negSucc 11316663502, Int.negSucc 15301704724, Int.negSucc 13110579699, Int.negSucc 9135165931, Int.negSucc 16411923811, Int.ofNat 1523874607, Int.negSucc 20530868130,
    Int.ofNat 16510609779, Int.negSucc 24218690908, Int.ofNat 34089822120, Int.negSucc 25655205368, Int.ofNat 49731467493, Int.negSucc 22859707164, Int.ofNat 55776913153, Int.negSucc 14755686378,
    Int.ofNat 43860623259, Int.negSucc 2668620165, Int.ofNat 11547980513, Int.ofNat 8910791437, Int.negSucc 29189566625, Int.ofNat 14186571981, Int.negSucc 51309160389, Int.ofNat 10953396279,
    Int.negSucc 31808735007, Int.ofNat 4073338875, Int.ofNat 15993907890, Int.ofNat 164939138, Int.ofNat 39467178715, Int.negSucc 2890890094, Int.ofNat 8474679885, Int.negSucc 10083099513,
    Int.negSucc 26570626143, Int.negSucc 8539989555, Int.negSucc 7494968193, Int.ofNat 11115750571, Int.ofNat 19196177536, Int.ofNat 12603798844, Int.ofNat 57238923, Int.negSucc 10549305127,
    Int.negSucc 9640023945, Int.negSucc 4258908085, Int.ofNat 690864637, Int.ofNat 2313936732, Int.ofNat 1768779541, Int.ofNat 963255312, Int.ofNat 358085600, Int.ofNat 115046605,
    Int.ofNat 27224612, Int.ofNat 5710091, Int.ofNat 917339, Int.ofNat 127401, Int.ofNat 12493, Int.ofNat 3134, Int.ofNat 2496, Int.ofNat 507,
    Int.negSucc 2918, Int.negSucc 2172, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 12479409002, Int.ofNat 42885712177, Int.negSucc 25009790514, Int.ofNat 44802966768, Int.negSucc 24969366616, Int.ofNat 47806169594, Int.negSucc 24278529724, Int.ofNat 50097841154,
    Int.negSucc 22109319019, Int.ofNat 48846777844, Int.negSucc 17620828418, Int.ofNat 40617567235, Int.negSucc 10440953131, Int.ofNat 22861842696, Int.negSucc 1287301504, Int.negSucc 3306539036,
    Int.ofNat 7668140818, Int.negSucc 30190826591, Int.ofNat 13349906307, Int.negSucc 43858639541, Int.ofNat 13576141573, Int.negSucc 32042092605, Int.ofNat 9033203380, Int.ofNat 1472957878,
    Int.ofNat 2878112922, Int.ofNat 29944510540, Int.negSucc 2825757196, Int.ofNat 24128808906, Int.negSucc 8486972237, Int.negSucc 8202464860, Int.negSucc 10708457712, Int.negSucc 21056780675,
    Int.negSucc 1000771811, Int.ofNat 2252839818, Int.ofNat 13385904062, Int.ofNat 15242295234, Int.ofNat 6821324940, Int.negSucc 2756616590, Int.negSucc 9988449943, Int.negSucc 8095729477,
    Int.negSucc 3281046644, Int.ofNat 889083274, Int.ofNat 2226910601, Int.ofNat 1675292413, Int.ofNat 922515164, Int.ofNat 348214737, Int.ofNat 114180149, Int.ofNat 27560173,
    Int.ofNat 5905424, Int.ofNat 969125, Int.ofNat 138550, Int.ofNat 12757, Int.ofNat 2153, Int.ofNat 3514, Int.ofNat 1566, Int.negSucc 3346,
    Int.negSucc 2634, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16642502330, Int.negSucc 16140028121, Int.ofNat 32116166170, Int.negSucc 14931467578, Int.ofNat 28353324913, Int.negSucc 12386003686, Int.ofNat 21351075519, Int.negSucc 8355520882,
    Int.ofNat 10488406156, Int.negSucc 2883646697, Int.negSucc 4056471919, Int.ofNat 3526635657, Int.negSucc 20255113016, Int.ofNat 9726823173, Int.negSucc 33442688749, Int.ofNat 14047676299,
    Int.negSucc 36988991243, Int.ofNat 14912715731, Int.negSucc 25768921135, Int.ofNat 11759199281, Int.negSucc 2053892347, Int.ofNat 5551308572, Int.ofNat 20807742636, Int.negSucc 1778088140,
    Int.ofNat 24884477091, Int.negSucc 8234352885, Int.ofNat 5844153114, Int.negSucc 11142533915, Int.negSucc 15091933857, Int.negSucc 6410592377, Int.negSucc 11720342036, Int.ofNat 5745980586,
    Int.ofNat 8040134207, Int.ofNat 12370449979, Int.ofNat 10342107049, Int.ofNat 1742316706, Int.negSucc 4781724950, Int.negSucc 9010926736, Int.negSucc 6399587691, Int.negSucc 2223549734,
    Int.ofNat 1098556871, Int.ofNat 2106089913, Int.ofNat 1542495665, Int.ofNat 854343792, Int.ofNat 326525205, Int.ofNat 109088286, Int.ofNat 26835530, Int.ofNat 5871772,
    Int.ofNat 983059, Int.ofNat 144333, Int.ofNat 13139, Int.ofNat 1221, Int.ofNat 4223, Int.ofNat 2577, Int.negSucc 3690, Int.negSucc 3074,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1110234953, Int.negSucc 13128555694, Int.ofNat 2841835047, Int.negSucc 15456858583, Int.ofNat 4648074394, Int.negSucc 19748377675, Int.ofNat 7433053279, Int.negSucc 25103301099,
    Int.ofNat 10762101322, Int.negSucc 29853249204, Int.ofNat 13899587529, Int.negSucc 31516811642, Int.ofNat 15836487584, Int.negSucc 27352161499, Int.ofNat 15512922887, Int.negSucc 15870524083,
    Int.ofNat 12248408852, Int.ofNat 936454179, Int.ofNat 6218861780, Int.ofNat 16260557714, Int.negSucc 1310374177, Int.ofNat 20858106716, Int.negSucc 8141084322, Int.ofNat 10489114959,
    Int.negSucc 11508860098, Int.negSucc 6551721475, Int.negSucc 8781657356, Int.negSucc 13188957133, Int.ofNat 251683543, Int.negSucc 2470011758, Int.ofNat 9609091037, Int.ofNat 9703979530,
    Int.ofNat 8975206363, Int.ofNat 5320352046, Int.negSucc 2124767034, Int.negSucc 5805037148, Int.negSucc 7634412239, Int.negSucc 4681149296, Int.negSucc 1204503736, Int.ofNat 1274801877,
    Int.ofNat 1949577081, Int.ofNat 1379473819, Int.ofNat 764911082, Int.ofNat 295231665, Int.ofNat 100327999, Int.ofNat 25132221, Int.ofNat 5613041, Int.ofNat 957651,
    Int.ofNat 143826, Int.ofNat 13677, Int.ofNat 652, Int.ofNat 4496, Int.ofNat 3373, Int.negSucc 3915, Int.negSucc 3450, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13125433612, Int.ofNat 15459614317, Int.negSucc 26101730011, Int.ofNat 15828966559, Int.negSucc 25435417815, Int.ofNat 16353734038, Int.negSucc 23633494164, Int.ofNat 16613238621,
    Int.negSucc 19832688240, Int.ofNat 16022785784, Int.negSucc 13291700995, Int.ofNat 13956208185, Int.negSucc 4032040565, Int.ofNat 9978870852, Int.ofNat 6397405310, Int.ofNat 4164145647,
    Int.ofNat 14598102229, Int.negSucc 2623008304, Int.ofNat 16371039540, Int.negSucc 8658400713, Int.ofNat 9657435655, Int.negSucc 11682592567, Int.negSucc 2046588834, Int.negSucc 9753954383,
    Int.negSucc 9852856802, Int.negSucc 2732049310, Int.negSucc 6588089341, Int.ofNat 6018499207, Int.ofNat 3805103502, Int.ofNat 9893650715, Int.ofNat 8108411147, Int.ofNat 4539244293,
    Int.ofNat 1014453817, Int.negSucc 4503242459, Int.negSucc 5839729089, Int.negSucc 5979946379, Int.negSucc 3071471238, Int.negSucc 322396137, Int.ofNat 1383508365, Int.ofNat 1758971751,
    Int.ofNat 1196957447, Int.ofNat 661823666, Int.ofNat 257348430, Int.ofNat 88815717, Int.ofNat 22636552, Int.ofNat 5158197, Int.ofNat 896210, Int.ofNat 137090,
    Int.ofNat 14245, Int.ofNat 637, Int.ofNat 4285, Int.ofNat 3810, Int.negSucc 3995, Int.negSucc 3726, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6953800412, Int.negSucc 6526171154, Int.ofNat 13619468732, Int.negSucc 5165971999, Int.ofNat 12687685483, Int.negSucc 2455316343, Int.ofNat 10934788049, Int.ofNat 1465833986,
    Int.ofNat 8151820136, Int.ofNat 6114558409, Int.ofNat 4237157146, Int.ofNat 10454565384, Int.negSucc 616058560, Int.ofNat 12893984309, Int.negSucc 5738990975, Int.ofNat 11778010044,
    Int.negSucc 9925564034, Int.ofNat 6515997840, Int.negSucc 11641061785, Int.negSucc 1113419339, Int.negSucc 9620605945, Int.negSucc 6827709792, Int.negSucc 3822726060, Int.negSucc 6358799116,
    Int.ofNat 3650893733, Int.ofNat 82008641, Int.ofNat 8643045702, Int.ofNat 6060370187, Int.ofNat 7309510534, Int.ofNat 4752812899, Int.ofNat 383552495, Int.negSucc 1990772245,
    Int.negSucc 5405583803, Int.negSucc 5088264840, Int.negSucc 4235068377, Int.negSucc 1683437112, Int.ofNat 357087306, Int.ofNat 1406656753, Int.ofNat 1540630147, Int.ofNat 1006365325,
    Int.ofNat 553107123, Int.ofNat 216220484, Int.ofNat 75670726, Int.ofNat 19606514, Int.ofNat 4556110, Int.ofNat 806071, Int.ofNat 125156, Int.ofNat 14595,
    Int.ofNat 1176, Int.ofNat 3629, Int.ofNat 3810, Int.negSucc 3921, Int.negSucc 3872, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4083058362, Int.ofNat 1043089614, Int.ofNat 8399719964, Int.ofNat 181779159, Int.ofNat 9000752025, Int.negSucc 1500803579, Int.ofNat 9664137177, Int.negSucc 3878325491,
    Int.ofNat 9885062014, Int.negSucc 6659219187, Int.ofNat 9039878357, Int.negSucc 9309478928, Int.ofNat 6622366948, Int.negSucc 11039822974, Int.ofNat 2657683721, Int.negSucc 10941290220,
    Int.negSucc 1868196408, Int.negSucc 8336346982, Int.negSucc 4998410837, Int.negSucc 3315793905, Int.negSucc 4735681907, Int.ofNat 2769243436, Int.negSucc 852030055, Int.ofNat 7345631460,
    Int.ofNat 3839808736, Int.ofNat 7747117668, Int.ofNat 5001845591, Int.ofNat 3398145155, Int.ofNat 1192170766, Int.negSucc 2567463383, Int.negSucc 3503728102, Int.negSucc 5105426198,
    Int.negSucc 3863863674, Int.negSucc 2599832475, Int.negSucc 593525582, Int.ofNat 806943409, Int.ofNat 1344042742, Int.ofNat 1305385669, Int.ofNat 818715238, Int.ofNat 446221991,
    Int.ofNat 175050385, Int.ofNat 62038466, Int.ofNat 16328361, Int.ofNat 3867182, Int.ofNat 697089, Int.ofNat 109731, Int.ofNat 14452, Int.ofNat 2079,
    Int.ofNat 2648, Int.ofNat 3370, Int.negSucc 3703, Int.negSucc 3872, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4640177896, Int.ofNat 5810191790, Int.negSucc 9452285061, Int.ofNat 5459477262, Int.negSucc 9902491721, Int.ofNat 4684227080, Int.negSucc 10430762690, Int.ofNat 3385766338,
    Int.negSucc 10701344369, Int.ofNat 1542371165, Int.negSucc 10271789238, Int.negSucc 648803611, Int.negSucc 8689483847, Int.negSucc 2653663968, Int.negSucc 5684549301, Int.negSucc 3644070956,
    Int.negSucc 1440245871, Int.negSucc 2860190802, Int.ofNat 3173365816, Int.negSucc 285994039, Int.ofNat 6630671787, Int.ofNat 2787552972, Int.ofNat 7302687784, Int.ofNat 4129176094,
    Int.ofNat 4548288649, Int.ofNat 2296831286, Int.negSucc 252584496, Int.negSucc 1457525173, Int.negSucc 3964281116, Int.negSucc 3710293653, Int.negSucc 4036736067, Int.negSucc 2497497628,
    Int.negSucc 1235705726, Int.ofNat 168765893, Int.ofNat 1036731407, Int.ofNat 1210491083, Int.ofNat 1066869693, Int.ofNat 643550611, Int.ofNat 347273236, Int.ofNat 136510564,
    Int.ofNat 48931754, Int.ofNat 13072867, Int.ofNat 3153609, Int.ofNat 579838, Int.ofNat 92734, Int.ofNat 13624, Int.ofNat 3033, Int.ofNat 1513,
    Int.ofNat 2574, Int.negSucc 3363, Int.negSucc 3726, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1478119184, Int.negSucc 11544486671, Int.ofNat 2664637307, Int.negSucc 11103685695, Int.ofNat 1809485428, Int.negSucc 10134574307, Int.ofNat 470865449, Int.negSucc 8497304928,
    Int.negSucc 1157349955, Int.negSucc 6073362663, Int.negSucc 2715996671, Int.negSucc 2875947706, Int.negSucc 3693688419, Int.ofNat 824608584, Int.negSucc 3579333088, Int.ofNat 4416302323,
    Int.negSucc 2177944728, Int.ofNat 6991931995, Int.ofNat 41178874, Int.ofNat 7617233237, Int.ofNat 1898591042, Int.ofNat 5829382444, Int.ofNat 2108977654, Int.ofNat 2175483052,
    Int.ofNat 397875200, Int.negSucc 1657747779, Int.negSucc 1858144837, Int.negSucc 3616547179, Int.negSucc 2620577231, Int.negSucc 2831747220, Int.negSucc 1328804797, Int.negSucc 597974064,
    Int.ofNat 400823150, Int.ofNat 836732910, Int.ofNat 905004313, Int.ofNat 757035258, Int.ofNat 456428051, Int.ofNat 247177666, Int.ofNat 98758106, Int.ofNat 36084232,
    Int.ofNat 9856429, Int.ofNat 2432275, Int.ofNat 458640, Int.ofNat 75462, Int.ofNat 9169, Int.ofNat 6230, Int.negSucc 1949, Int.ofNat 4199,
    Int.negSucc 2937, Int.negSucc 3450, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r1_e0_M : List (List Int) := c2_LL_6_r1_e0_p0 ++ c2_LL_6_r1_e0_p1 ++ c2_LL_6_r1_e0_p2 ++ c2_LL_6_r1_e0_p3 ++ c2_LL_6_r1_e0_p4 ++ c2_LL_6_r1_e0_p5 ++ c2_LL_6_r1_e0_p6
private def c2_LL_6_r1_e0 : List (List Int) × Nat := (c2_LL_6_r1_e0_M, 138286108622128219)
private def c2_LL_6_r1 : List (List (List Int) × Nat) := [c2_LL_6_r1_e0]

private def c2_LL_6_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 76262861148426943, Int.negSucc 27862243615496284, Int.negSucc 241377229029675138, Int.ofNat 438891500886637157, Int.negSucc 428506374782525615, Int.ofNat 249989995461831644, Int.negSucc 48160165217005960, Int.negSucc 64314184608941398,
    Int.ofNat 74654865330186581, Int.negSucc 36336959711632525, Int.ofNat 1664860933908397, Int.ofNat 11339692599487090, Int.negSucc 9767517805419158, Int.ofNat 4803242008246695, Int.negSucc 1603000753945575, Int.ofNat 376500191201518,
    Int.negSucc 62072893660591, Int.ofNat 6333300505545, Int.negSucc 95635174217, Int.ofNat 51068081850, Int.negSucc 11082983787, Int.negSucc 19592186589, Int.negSucc 24479033746, Int.ofNat 6258465350,
    Int.negSucc 8210488366, Int.negSucc 1874429260, Int.ofNat 5231865433, Int.negSucc 12319563346, Int.ofNat 14048349111, Int.ofNat 4668940628, Int.negSucc 3077245637, Int.ofNat 19248249723,
    Int.negSucc 9870743230, Int.negSucc 11045080876, Int.ofNat 9939898798, Int.negSucc 20564803143, Int.negSucc 5792132933, Int.ofNat 29354206524, Int.negSucc 6222924894, Int.negSucc 10447354826,
    Int.ofNat 25920721316, Int.negSucc 8382909655, Int.negSucc 40544950624, Int.ofNat 13073876792, Int.ofNat 42042709443, Int.negSucc 9369005667, Int.negSucc 34147614524, Int.ofNat 4939671492,
    Int.ofNat 24478582118, Int.negSucc 1649101435, Int.negSucc 17262875146, Int.negSucc 1448576878, Int.ofNat 12326681433, Int.ofNat 4812235139, Int.negSucc 7409607587, Int.negSucc 7247095932,
    Int.ofNat 1124836396, Int.ofNat 5981675666, Int.ofNat 4052344331, Int.negSucc 280454741, Int.negSucc 2664727825, Int.negSucc 2426245288, Int.negSucc 1080520709, Int.ofNat 25137349,
    Int.ofNat 480190383, Int.ofNat 481343044, Int.ofNat 321754688, Int.ofNat 170681529, Int.ofNat 76562264, Int.ofNat 29850207, Int.ofNat 10330848, Int.ofNat 3200005,
    Int.ofNat 898186, Int.ofNat 228985, Int.ofNat 53586, Int.ofNat 11534, Int.ofNat 2314, Int.ofNat 437, Int.ofNat 79, Int.ofNat 14
],
  [
    Int.ofNat 225309731928248585, Int.negSucc 595195457820310992, Int.ofNat 877970133537457089, Int.negSucc 998450943705193804, Int.ofNat 798057321696689494, Int.negSucc 388453458593418440, Int.ofNat 16616696658468203, Int.ofNat 156418712040297338,
    Int.negSucc 144779324641687571, Int.ofNat 60605082256728750, Int.ofNat 3938039653718658, Int.negSucc 24333904749473079, Int.ofNat 18750086355398932, Int.negSucc 8663501550703175, Int.ofNat 2724935699504443, Int.negSucc 594992590371013,
    Int.ofNat 88161673082480, Int.negSucc 6905147459509, Int.negSucc 343435317970, Int.negSucc 96503644496, Int.ofNat 9670345529, Int.ofNat 55723514235, Int.negSucc 5809639451, Int.ofNat 7528772133,
    Int.negSucc 30991876816, Int.negSucc 18689368881, Int.ofNat 15688236721, Int.negSucc 22338467754, Int.ofNat 29132754677, Int.ofNat 14549495700, Int.negSucc 12083681838, Int.ofNat 39426010556,
    Int.negSucc 18872106177, Int.negSucc 26867438215, Int.ofNat 24690597929, Int.negSucc 38053356210, Int.negSucc 17240091804, Int.ofNat 57908742168, Int.negSucc 7957794341, Int.negSucc 21506453393,
    Int.ofNat 49383657949, Int.negSucc 16369966147, Int.negSucc 80311867049, Int.ofNat 26984866445, Int.ofNat 83392005391, Int.negSucc 19732390433, Int.negSucc 67370991719, Int.ofNat 10046920565,
    Int.ofNat 48616315862, Int.negSucc 3172335438, Int.negSucc 34804192797, Int.negSucc 2694094711, Int.ofNat 24935253528, Int.ofNat 9292954935, Int.negSucc 14907811905, Int.negSucc 14373493860,
    Int.ofNat 2319607434, Int.ofNat 12017132090, Int.ofNat 8041730273, Int.negSucc 620432985, Int.negSucc 5340727210, Int.negSucc 4845118308, Int.negSucc 2137938821, Int.ofNat 61379310,
    Int.ofNat 963990798, Int.ofNat 961790250, Int.ofNat 640816949, Int.ofNat 339756153, Int.ofNat 151977201, Int.ofNat 59272201, Int.ofNat 20452852, Int.ofNat 6340413,
    Int.ofNat 1773868, Int.ofNat 452753, Int.ofNat 105586, Int.ofNat 22754, Int.ofNat 4553, Int.ofNat 861, Int.ofNat 157, Int.ofNat 27
],
  [
    Int.negSucc 829253977786097362, Int.ofNat 1586782754783985319, Int.negSucc 1352763688446366531, Int.ofNat 949260557714662901, Int.negSucc 457563254296760793, Int.ofNat 35265257082166911, Int.ofNat 190071786467484354, Int.negSucc 209831526888553743,
    Int.ofNat 118362016990153797, Int.negSucc 23405615269557404, Int.negSucc 23193405995647492, Int.ofNat 27451098915521059, Int.negSucc 15833893312503267, Int.ofNat 5884996676898304, Int.negSucc 1420965682551532, Int.ofNat 195973464175443,
    Int.negSucc 4363995620247, Int.negSucc 5037206857946, Int.ofNat 1263271455865, Int.ofNat 130404950339, Int.ofNat 122775141, Int.negSucc 39382843180, Int.negSucc 55689466951, Int.ofNat 8912514809,
    Int.negSucc 17928080600, Int.negSucc 1089837742, Int.ofNat 10986502806, Int.negSucc 24296309340, Int.ofNat 29518088186, Int.ofNat 7676443894, Int.negSucc 5468010892, Int.ofNat 38496826753,
    Int.negSucc 21991493845, Int.negSucc 20650642837, Int.ofNat 19781786084, Int.negSucc 42626672459, Int.negSucc 9026316492, Int.ofNat 59233444909, Int.negSucc 14530777905, Int.negSucc 19602514469,
    Int.ofNat 51995044736, Int.negSucc 19850202386, Int.negSucc 80047137145, Int.ofNat 29920600671, Int.ofNat 82982038231, Int.negSucc 22052352363, Int.negSucc 67622592793, Int.ofNat 12320241322,
    Int.ofNat 48680894109, Int.negSucc 4999388642, Int.negSucc 34514641645, Int.negSucc 1714805139, Int.ofNat 24873602774, Int.ofNat 8865723999, Int.negSucc 15249108424, Int.negSucc 14178083669,
    Int.ofNat 2719739021, Int.ofNat 12061407996, Int.ofNat 7884846089, Int.negSucc 786854746, Int.negSucc 5398752143, Int.negSucc 4799422338, Int.negSucc 2081844162, Int.ofNat 99202271,
    Int.ofNat 974262180, Int.ofNat 957617223, Int.ofNat 634073844, Int.ofNat 334090004, Int.ofNat 149017098, Int.ofNat 57807866, Int.ofNat 19910794, Int.ofNat 6139550,
    Int.ofNat 1715355, Int.ofNat 435404, Int.ofNat 101428, Int.ofNat 21741, Int.ofNat 4345, Int.ofNat 819, Int.ofNat 149, Int.ofNat 26
],
  [
    Int.ofNat 764184648209438929, Int.negSucc 1320469898457804300, Int.ofNat 791696068320489716, Int.negSucc 174728065496976653, Int.negSucc 286888649045972936, Int.ofNat 464842299706625026, Int.negSucc 392323812228388397, Int.ofNat 206889111363540904,
    Int.negSucc 43921894114344579, Int.negSucc 35848362892245994, Int.ofNat 45718181772706487, Int.negSucc 27098478643344260, Int.ofNat 9657418497408193, Int.negSucc 1615953988811532, Int.negSucc 279176528561504, Int.ofNat 245354665242836,
    Int.negSucc 69309619437215, Int.ofNat 11791707540607, Int.negSucc 936708487556, Int.negSucc 324216959670, Int.negSucc 38086566215, Int.ofNat 47948806795, Int.ofNat 7507490641, Int.ofNat 16058586243,
    Int.negSucc 30735067018, Int.negSucc 17878639651, Int.ofNat 12487794982, Int.negSucc 20622220065, Int.ofNat 31137016846, Int.ofNat 12591681434, Int.negSucc 9688123936, Int.ofNat 37826636511,
    Int.negSucc 22167174065, Int.negSucc 24509386226, Int.ofNat 22849548005, Int.negSucc 39025555974, Int.negSucc 11309698063, Int.ofNat 56937402626, Int.negSucc 12096757754, Int.negSucc 17681277604,
    Int.ofNat 49211479252, Int.negSucc 22947206136, Int.negSucc 77799573789, Int.ofNat 34586147873, Int.ofNat 80951775613, Int.negSucc 26458358139, Int.negSucc 65801937080, Int.ofNat 15029649051,
    Int.ofNat 47810109117, Int.negSucc 6564753896, Int.negSucc 34618226434, Int.negSucc 383017186, Int.ofNat 25325428761, Int.ofNat 7780604355, Int.negSucc 15758130193, Int.negSucc 13709483103,
    Int.ofNat 3255228261, Int.ofNat 12190923167, Int.ofNat 7597007534, Int.negSucc 1069924917, Int.negSucc 5472059097, Int.negSucc 4735059925, Int.negSucc 1980105855, Int.ofNat 157980612,
    Int.ofNat 990347585, Int.ofNat 951158116, Int.ofNat 621910335, Int.ofNat 325310248, Int.ofNat 143895714, Int.ofNat 55551433, Int.ofNat 18989399, Int.ofNat 5832051,
    Int.ofNat 1617213, Int.ofNat 408993, Int.ofNat 94561, Int.ofNat 20197, Int.ofNat 4012, Int.ofNat 754, Int.ofNat 137, Int.ofNat 24
],
  [
    Int.ofNat 80380098314831660, Int.negSucc 328891449846245751, Int.ofNat 706232944157594925, Int.negSucc 1014175132265635873, Int.ofNat 1038454256491379320, Int.negSucc 772851623610959895, Int.ofNat 386194039130498098, Int.negSucc 71459368643390921,
    Int.negSucc 80560911712708101, Int.ofNat 97159483275239891, Int.negSucc 56387922996566780, Int.ofNat 17771714589569608, Int.negSucc 44225756220183, Int.negSucc 3111277998372342, Int.ofNat 1708590217192601, Int.negSucc 493969169876509,
    Int.ofNat 82153390534303, Int.negSucc 7315302394843, Int.negSucc 548793496371, Int.ofNat 480820318390, Int.ofNat 113823450504, Int.negSucc 25581279296, Int.negSucc 72609575418, Int.negSucc 4626379488,
    Int.negSucc 24257859404, Int.ofNat 6171674284, Int.ofNat 12872298650, Int.negSucc 22563354331, Int.ofNat 33400553132, Int.ofNat 2796787049, Int.negSucc 3471562021, Int.ofNat 37952985201,
    Int.negSucc 28336787223, Int.negSucc 16286265486, Int.ofNat 19268697519, Int.negSucc 46381475177, Int.negSucc 1464711573, Int.ofNat 59970927691, Int.negSucc 20321042920, Int.negSucc 15433875625,
    Int.ofNat 51634438383, Int.negSucc 28884825667, Int.negSucc 75895044235, Int.ofNat 40878262802, Int.ofNat 78691563985, Int.negSucc 31717928696, Int.negSucc 64836764335, Int.ofNat 19481165425,
    Int.ofNat 47326741650, Int.negSucc 10033681978, Int.negSucc 34140377402, Int.ofNat 1840055869, Int.ofNat 25314870143, Int.ofNat 6520396333, Int.negSucc 16417385645, Int.negSucc 13132598403,
    Int.ofNat 4102709565, Int.ofNat 12282919097, Int.ofNat 7193505810, Int.negSucc 1448546962, Int.negSucc 5578638716, Int.negSucc 4626124641, Int.negSucc 1844987018, Int.ofNat 239710813,
    Int.ofNat 1010891720, Int.ofNat 940342628, Int.ofNat 605602902, Int.ofNat 312758068, Int.ofNat 137167448, Int.ofNat 52416583, Int.ofNat 17795021, Int.ofNat 5412923,
    Int.ofNat 1491505, Int.ofNat 373621, Int.ofNat 85848, Int.ofNat 18174, Int.ofNat 3588, Int.ofNat 671, Int.ofNat 121, Int.ofNat 21
],
  [
    Int.negSucc 912954068345588393, Int.ofNat 1849221587615308499, Int.negSucc 1834767937371119396, Int.ofNat 1623353333461987676, Int.negSucc 1161466591413967237, Int.ofNat 578524897765904426, Int.negSucc 89936915199456037, Int.negSucc 165336035165613826,
    Int.ofNat 199703448473714853, Int.negSucc 123064006397620098, Int.ofNat 40968791280570980, Int.ofNat 1635174741801409, Int.negSucc 10586408528095249, Int.ofNat 6525773749161000, Int.negSucc 2208078038977930, Int.ofNat 421133944958595,
    Int.negSucc 32943041716524, Int.negSucc 2210496819793, Int.ofNat 1694732273881, Int.negSucc 405667665769, Int.negSucc 241171064353, Int.negSucc 5899281655, Int.ofNat 26290965378, Int.ofNat 36783283356,
    Int.negSucc 24983795836, Int.negSucc 14256291107, Int.ofNat 4864987449, Int.negSucc 17172222625, Int.ofNat 34155570111, Int.ofNat 8298550095, Int.negSucc 4142876109, Int.ofNat 33554857861,
    Int.negSucc 28192765027, Int.negSucc 18932525157, Int.ofNat 18082978101, Int.negSucc 40184625759, Int.ofNat 1231139560, Int.ofNat 53609223193, Int.negSucc 20155476345, Int.negSucc 9480842587,
    Int.ofNat 47627420424, Int.negSucc 35660619908, Int.negSucc 70906853595, Int.ofNat 48987456439, Int.ofNat 74217932369, Int.negSucc 39262761072, Int.negSucc 61218820212, Int.ofNat 24635567975,
    Int.ofNat 45190031515, Int.negSucc 13207853751, Int.negSucc 33557847424, Int.ofNat 4241799218, Int.ofNat 25648179574, Int.ofNat 4638603777, Int.negSucc 17205503872, Int.negSucc 12198110315,
    Int.ofNat 5066514861, Int.ofNat 12392877676, Int.ofNat 6647330115, Int.negSucc 1933637039, Int.negSucc 5679141831, Int.negSucc 4487830328, Int.negSucc 1666716896, Int.ofNat 338429222,
    Int.ofNat 1033241702, Int.ofNat 925920117, Int.ofNat 583871906, Int.ofNat 297415220, Int.ofNat 128668525, Int.ofNat 48672067, Int.ofNat 16327213, Int.ofNat 4921186,
    Int.ofNat 1340471, Int.ofNat 332782, Int.ofNat 75617, Int.ofNat 15865, Int.ofNat 3105, Int.ofNat 576, Int.ofNat 104, Int.ofNat 18
],
  [
    Int.ofNat 1002339488917048867, Int.negSucc 1915323497415219410, Int.ofNat 1627166663760156388, Int.negSucc 1133432526976511490, Int.ofNat 526782176806255729, Int.ofNat 7945259370645411, Int.negSucc 309357663346168027, Int.ofNat 348991110672821916,
    Int.negSucc 229250163255285683, Int.ofNat 86609684890565187, Int.negSucc 635354426479454, Int.negSucc 23716493989299477, Int.ofNat 17424152625977568, Int.negSucc 6981587978272393, Int.ofNat 1582069417628533, Int.negSucc 124981816019366,
    Int.negSucc 21719752700470, Int.ofNat 4317495603816, Int.negSucc 1279270754263, Int.ofNat 55556856659, Int.ofNat 360878224222, Int.ofNat 78051242517, Int.negSucc 76894864268, Int.negSucc 32420355697,
    Int.negSucc 41419267480, Int.ofNat 14168652694, Int.ofNat 16506618686, Int.negSucc 17223416237, Int.ofNat 38557180598, Int.negSucc 4648254810, Int.negSucc 449928479, Int.ofNat 35163634526,
    Int.negSucc 37237510329, Int.negSucc 9121583737, Int.ofNat 17629437050, Int.negSucc 49888441350, Int.ofNat 10489459199, Int.ofNat 58302115517, Int.negSucc 28176924451, Int.negSucc 7671135654,
    Int.ofNat 48282709360, Int.negSucc 42849316577, Int.negSucc 65712104346, Int.ofNat 57512036573, Int.ofNat 68441546329, Int.negSucc 46540314662, Int.negSucc 57746245189, Int.ofNat 30618727954,
    Int.ofNat 43371713574, Int.negSucc 18020962344, Int.negSucc 32394373784, Int.ofNat 7678021907, Int.ofNat 25307924114, Int.ofNat 2448833363, Int.negSucc 17932591018, Int.negSucc 11095018499,
    Int.ofNat 6287717259, Int.ofNat 12410039680, Int.ofNat 5950881738, Int.negSucc 2487805438, Int.negSucc 5785854195, Int.negSucc 4295067275, Int.negSucc 1455874951, Int.ofNat 452395343,
    Int.ofNat 1055916991, Int.ofNat 905394701, Int.ofNat 557977951, Int.ofNat 278913893, Int.ofNat 118961057, Int.ofNat 44337034, Int.ofNat 14692689, Int.ofNat 4368423,
    Int.ofNat 1175909, Int.ofNat 288106, Int.ofNat 64686, Int.ofNat 13414, Int.ofNat 2596, Int.ofNat 479, Int.ofNat 86, Int.ofNat 15
],
  [
    Int.negSucc 429880951525812223, Int.ofNat 757628233946922271, Int.negSucc 470819768744844787, Int.ofNat 72782053223297968, Int.ofNat 302788178682597682, Int.negSucc 515644020457485180, Int.ofNat 507594325175403841, Int.negSucc 340170235149132381,
    Int.ofNat 139944966840814661, Int.negSucc 5251426565271159, Int.negSucc 42132430049653007, Int.ofNat 35868451514537244, Int.negSucc 16662558734740670, Int.ofNat 4443679075063054, Int.negSucc 397436959488035, Int.negSucc 116252355782374,
    Int.ofNat 21662439908795, Int.ofNat 2723438686550, Int.ofNat 1168862053216, Int.ofNat 216302611564, Int.negSucc 400399126198, Int.negSucc 204511017779, Int.ofNat 3186666617, Int.ofNat 66456830551,
    Int.negSucc 2740522723, Int.negSucc 1258216065, Int.negSucc 7669648301, Int.negSucc 12456002792, Int.ofNat 35781414819, Int.ofNat 1045538561, Int.ofNat 5492438896, Int.ofNat 24934123743,
    Int.negSucc 35540356295, Int.negSucc 8849582537, Int.ofNat 8828814873, Int.negSucc 40031579561, Int.ofNat 20735560283, Int.ofNat 45650707011, Int.negSucc 31093621691, Int.ofNat 3432033434,
    Int.ofNat 42204990053, Int.negSucc 52722977584, Int.negSucc 56301179735, Int.ofNat 67692629147, Int.ofNat 59891419828, Int.negSucc 56108409572, Int.negSucc 51011369478, Int.ofNat 37614199452,
    Int.ofNat 38898152945, Int.negSucc 22472698432, Int.negSucc 30310021009, Int.ofNat 10967366382, Int.ofNat 24981719804, Int.negSucc 235084944, Int.negSucc 18693147007, Int.negSucc 9533322349,
    Int.ofNat 7576138582, Int.ofNat 12335325731, Int.ofNat 5103902900, Int.negSucc 3122565671, Int.negSucc 5853053119, Int.negSucc 4058894997, Int.negSucc 1208453536, Int.ofNat 576258629,
    Int.ofNat 1074481417, Int.ofNat 879590314, Int.ofNat 526960716, Int.ofNat 258215639, Int.ofNat 108095348, Int.ofNat 39661127, Int.ofNat 12932633, Int.ofNat 3788723,
    Int.ofNat 1004459, Int.ofNat 242434, Int.ofNat 53664, Int.ofNat 10964, Int.ofNat 2101, Int.ofNat 384, Int.ofNat 69, Int.ofNat 12
]
]

private def c2_LL_6_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 175793386998949051, Int.ofNat 400245360337697340, Int.negSucc 521438801663845633, Int.ofNat 646119134812190372, Int.negSucc 687602507717929360, Int.ofNat 593664171830101115, Int.negSucc 388718980558077088, Int.ofNat 160874258338868797,
    Int.ofNat 1438735847565275, Int.negSucc 66041242828418219, Int.ofNat 60198679927658925, Int.negSucc 31217361145527694, Int.ofNat 9523332044234814, Int.negSucc 983296522614762, Int.negSucc 385458850111239, Int.ofNat 101327774290245,
    Int.ofNat 23568697790917, Int.negSucc 4248570085680, Int.negSucc 3051555107802, Int.negSucc 795536817668, Int.ofNat 357404430795, Int.ofNat 326178259597, Int.ofNat 19636016109, Int.negSucc 56443447709,
    Int.negSucc 76528179384, Int.ofNat 11178434701, Int.ofNat 19558845264, Int.negSucc 4981809607, Int.ofNat 43034483675, Int.negSucc 12476186476, Int.ofNat 2920360785, Int.ofNat 27261779264,
    Int.negSucc 45255410986, Int.negSucc 135189804, Int.ofNat 13551533683, Int.negSucc 48339942576, Int.ofNat 25052012835, Int.ofNat 49829135102, Int.negSucc 34807611855, Int.ofNat 4254118144,
    Int.ofNat 38076864911, Int.negSucc 58909481507, Int.negSucc 45433692024, Int.ofNat 76023353397, Int.ofNat 48434648281, Int.negSucc 63431583319, Int.negSucc 43267259287, Int.ofNat 43701074631,
    Int.ofNat 34582474756, Int.negSucc 27786644774, Int.negSucc 27721891404, Int.ofNat 15282757018, Int.ofNat 23748123243, Int.negSucc 3349204520, Int.negSucc 19076524893, Int.negSucc 7736973264,
    Int.ofNat 9000852030, Int.ofNat 12091064204, Int.ofNat 4077889008, Int.negSucc 3779204397, Int.negSucc 5887391971, Int.negSucc 3759958461, Int.negSucc 933194083, Int.ofNat 703811005,
    Int.ofNat 1087984312, Int.ofNat 846034337, Int.ofNat 492110332, Int.ofNat 235337245, Int.ofNat 96573640, Int.ofNat 34758938, Int.ofNat 11132664, Int.ofNat 3204980,
    Int.ofNat 834534, Int.ofNat 198145, Int.ofNat 43055, Int.ofNat 8677, Int.ofNat 1636, Int.ofNat 298, Int.ofNat 53, Int.ofNat 9
],
  [
    Int.ofNat 378300936899837119, Int.negSucc 752956066958844312, Int.ofNat 729679139643502972, Int.negSucc 658044831872770136, Int.ofNat 516510085975907220, Int.negSucc 317605208237839402, Int.ofNat 113244557458817223, Int.ofNat 34449945419570192,
    Int.negSucc 94834764637338274, Int.ofNat 84774513973494117, Int.negSucc 46953044041304872, Int.ofNat 15800327483370645, Int.negSucc 1798575905550313, Int.negSucc 907565257332936, Int.ofNat 313093457328344, Int.ofNat 70494342408040,
    Int.negSucc 38396781368203, Int.negSucc 10036598166420, Int.ofNat 3831951015766, Int.ofNat 2186610431729, Int.negSucc 18397636804, Int.negSucc 482085700349, Int.negSucc 175970953569, Int.ofNat 51304231455,
    Int.ofNat 40797833430, Int.ofNat 35140340662, Int.negSucc 18899910231, Int.negSucc 7216604814, Int.ofNat 31788392324, Int.negSucc 9842424998, Int.ofNat 18821256389, Int.ofNat 10907633291,
    Int.negSucc 41562298116, Int.ofNat 6269403196, Int.negSucc 5356068732, Int.negSucc 36581655911, Int.ofNat 44995657162, Int.ofNat 31158505963, Int.negSucc 41923123606, Int.ofNat 19602983773,
    Int.ofNat 29775772927, Int.negSucc 69409935366, Int.negSucc 30463183615, Int.ofNat 85041095116, Int.ofNat 34491484631, Int.negSucc 72344561003, Int.negSucc 32304929821, Int.ofNat 50917060029,
    Int.ofNat 26772582139, Int.negSucc 32625145372, Int.negSucc 23217203288, Int.ofNat 18950485716, Int.ofNat 22024167562, Int.negSucc 6653481665, Int.negSucc 19313645412, Int.negSucc 5431147478,
    Int.ofNat 10392722127, Int.ofNat 11616755922, Int.ofNat 2915175529, Int.negSucc 4465561033, Int.negSucc 5842261385, Int.negSucc 3406210723, Int.negSucc 634604614, Int.ofNat 831005114,
    Int.ofNat 1090851598, Int.ofNat 805904677, Int.ofNat 453062853, Int.ofNat 211150160, Int.ofNat 84651413, Int.ofNat 29819729, Int.ofNat 9360944, Int.ofNat 2638754,
    Int.ofNat 674455, Int.ofNat 156668, Int.ofNat 33483, Int.ofNat 6605, Int.ofNat 1234, Int.ofNat 222, Int.ofNat 40, Int.ofNat 7
],
  [
    Int.negSucc 237152835632223581, Int.ofNat 452638126020118524, Int.negSucc 386823323961096897, Int.ofNat 278667193556743941, Int.negSucc 142021541142568264, Int.ofNat 7531240600068526, Int.ofNat 87467810847754484, Int.negSucc 120844380247270695,
    Int.ofNat 100573114496746976, Int.negSucc 57163092864851322, Int.ofNat 20421824607210685, Int.negSucc 2347669280399566, Int.negSucc 1627357038842651, Int.ofNat 656806068886166, Int.ofNat 144936881339867, Int.negSucc 128866227343527,
    Int.negSucc 12893569455589, Int.ofNat 22390616976035, Int.ofNat 2418873643957, Int.negSucc 3536411467071, Int.negSucc 966344847594, Int.ofNat 416128557859, Int.ofNat 319500334790, Int.ofNat 23689086236,
    Int.negSucc 107078440998, Int.negSucc 22194852589, Int.ofNat 10147139313, Int.ofNat 14638514431, Int.ofNat 44216119029, Int.negSucc 15742368419, Int.ofNat 5780421395, Int.ofNat 10931303668,
    Int.negSucc 46676003053, Int.ofNat 8191609507, Int.ofNat 5208656686, Int.negSucc 35103562996, Int.ofNat 38697059359, Int.ofNat 29504979919, Int.negSucc 35414434693, Int.ofNat 19549329413,
    Int.ofNat 17199222313, Int.negSucc 71172852116, Int.negSucc 12008827450, Int.ofNat 89061516837, Int.ofNat 15879103518, Int.negSucc 76303820722, Int.negSucc 18874898597, Int.ofNat 54562538690,
    Int.ofNat 18878127024, Int.negSucc 36736818597, Int.negSucc 18469866655, Int.ofNat 23235006528, Int.ofNat 19273686934, Int.negSucc 10386480756, Int.negSucc 18798453142, Int.negSucc 2864506065,
    Int.ofNat 11707041633, Int.ofNat 10893209326, Int.ofNat 1578425865, Int.negSucc 5102841849, Int.negSucc 5719379960, Int.negSucc 2990413999, Int.negSucc 319647124, Int.ofNat 947521835,
    Int.ofNat 1083247864, Int.ofNat 757427585, Int.ofNat 411122970, Int.ofNat 186091212, Int.ofNat 72703567, Int.ofNat 25020748, Int.ofNat 7665961, Int.ofNat 2116191,
    Int.ofNat 527473, Int.ofNat 120212, Int.ofNat 25034, Int.ofNat 4869, Int.ofNat 892, Int.ofNat 161, Int.ofNat 29, Int.ofNat 5
],
  [
    Int.ofNat 36500806940623071, Int.negSucc 58424885553782723, Int.ofNat 17868473736490734, Int.ofNat 38562836603692612, Int.negSucc 93815503960449799, Int.ofNat 128179451743559239, Int.negSucc 128890667290590129, Int.ofNat 98957693058520176,
    Int.negSucc 56082804581769412, Int.ofNat 20495205785856998, Int.negSucc 2058571970058479, Int.negSucc 2278932838171139, Int.ofNat 967620420570019, Int.ofNat 251454306938208, Int.negSucc 275725021308393, Int.negSucc 2515447179680,
    Int.ofNat 61789096060772, Int.negSucc 6895389159502, Int.negSucc 12050235740937, Int.ofNat 1346422311256, Int.ofNat 2411770202466, Int.ofNat 41474023870, Int.negSucc 478095032860, Int.negSucc 157446399780,
    Int.ofNat 44929992818, Int.ofNat 100989605318, Int.negSucc 6937762994, Int.ofNat 2061782159, Int.ofNat 17921175798, Int.negSucc 24732441727, Int.ofNat 31274891088, Int.negSucc 6958313853,
    Int.negSucc 42243033441, Int.ofNat 24014758194, Int.negSucc 21103055571, Int.negSucc 27784143017, Int.ofNat 66145479168, Int.ofNat 10656264370, Int.negSucc 46630941113, Int.ofNat 33854987872,
    Int.ofNat 7902231776, Int.negSucc 76736813531, Int.ofNat 7497339960, Int.ofNat 91221642994, Int.negSucc 2909878836, Int.negSucc 79842664465, Int.negSucc 3966357429, Int.ofNat 58947157193,
    Int.ofNat 7630459592, Int.negSucc 40220812650, Int.negSucc 11023325535, Int.ofNat 26235688291, Int.ofNat 15447294271, Int.negSucc 13757640234, Int.negSucc 17878376512, Int.ofNat 118410465,
    Int.ofNat 12824355676, Int.ofNat 9810485427, Int.ofNat 162654213, Int.negSucc 5689980520, Int.negSucc 5481748249, Int.negSucc 2519061489, Int.negSucc 2748010, Int.ofNat 1051349753,
    Int.ofNat 1059778041, Int.ofNat 702270140, Int.ofNat 366736029, Int.ofNat 160845373, Int.ofNat 61132978, Int.ofNat 20460275, Int.ofNat 6121962, Int.ofNat 1642820,
    Int.ofNat 400788, Int.ofNat 88648, Int.ofNat 18135, Int.ofNat 3432, Int.ofNat 625, Int.ofNat 112, Int.ofNat 20, Int.ofNat 3
],
  [
    Int.ofNat 56378755194375529, Int.negSucc 116149611391855590, Int.ofNat 124044478805581731, Int.negSucc 130271037251895044, Int.ofNat 127098000060868952, Int.negSucc 109352977791085959, Int.ofNat 78596086956074878, Int.negSucc 43688972836680532,
    Int.ofNat 15768871837405143, Int.negSucc 1002764417802583, Int.negSucc 2467732586862894, Int.ofNat 992652302329669, Int.ofNat 390190292110663, Int.negSucc 422944266223308, Int.ofNat 10991951727896, Int.ofNat 119456585662251,
    Int.negSucc 31282428439677, Int.negSucc 24765885779388, Int.ofNat 10832087159613, Int.ofNat 4834150595341, Int.negSucc 2400838648077, Int.negSucc 1207706222667, Int.ofNat 352578944607, Int.ofNat 338400209909,
    Int.ofNat 800925103, Int.negSucc 70739431124, Int.negSucc 34723991567, Int.ofNat 27764871271, Int.ofNat 36834812974, Int.negSucc 7254996353, Int.ofNat 8438539471, Int.negSucc 14890585133,
    Int.negSucc 35150904693, Int.ofNat 12283880937, Int.negSucc 8786808447, Int.negSucc 5375989006, Int.ofNat 46512842211, Int.negSucc 4596034969, Int.negSucc 25738621727, Int.ofNat 34218376282,
    Int.negSucc 14517267800, Int.negSucc 70376001991, Int.ofNat 32354715612, Int.ofNat 85813637638, Int.negSucc 27198163185, Int.negSucc 76038245308, Int.ofNat 14596857155, Int.ofNat 56722633757,
    Int.negSucc 3890372381, Int.negSucc 40569260802, Int.negSucc 3919255660, Int.ofNat 28838812188, Int.ofNat 10802226997, Int.negSucc 17292837472, Int.negSucc 15896492771, Int.ofNat 3276522158,
    Int.ofNat 13563342693, Int.ofNat 8434603339, Int.negSucc 1358191645, Int.negSucc 6139661039, Int.negSucc 5128845113, Int.negSucc 2003045225, Int.ofNat 311179456, Int.ofNat 1129976681,
    Int.ofNat 1022136990, Int.ofNat 640052457, Int.ofNat 321099422, Int.ofNat 136201801, Int.ofNat 50130012, Int.ofNat 16329903, Int.ofNat 4734223, Int.ofNat 1240287,
    Int.ofNat 292613, Int.ofNat 63386, Int.ofNat 12535, Int.ofNat 2344, Int.ofNat 420, Int.ofNat 76, Int.ofNat 14, Int.ofNat 2
],
  [
    Int.negSucc 53763037186153688, Int.ofNat 105762039829436034, Int.negSucc 99849986333067666, Int.ofNat 88453067195441107, Int.negSucc 70909814066590923, Int.ofNat 48808369401968473, Int.negSucc 26449863806097202, Int.ofNat 9134404297287245,
    Int.ofNat 8417667420114, Int.negSucc 1979959483233424, Int.ofNat 650888336158891, Int.ofNat 509374791185191, Int.negSucc 474833905391231, Int.negSucc 4413269010785, Int.ofNat 180470874970247, Int.negSucc 62466644751246,
    Int.negSucc 39740266738861, Int.ofNat 29031430347314, Int.ofNat 5493138942245, Int.negSucc 8466664807259, Int.negSucc 733417072449, Int.ofNat 1993679106857, Int.ofNat 312016329458, Int.negSucc 443586392878,
    Int.negSucc 176885010052, Int.ofNat 110314124858, Int.ofNat 49136356329, Int.ofNat 32596678911, Int.negSucc 526108074, Int.negSucc 41344448366, Int.ofNat 31232727165, Int.negSucc 23131328903,
    Int.negSucc 33049419945, Int.ofNat 36714396761, Int.negSucc 29094864595, Int.negSucc 12043693980, Int.ofNat 69289237326, Int.negSucc 11108483822, Int.negSucc 36923212465, Int.ofNat 36909257155,
    Int.negSucc 22022401398, Int.negSucc 62770569358, Int.ofNat 51468317860, Int.ofNat 74044880045, Int.negSucc 46530738334, Int.negSucc 68268895912, Int.ofNat 30252966045, Int.ofNat 54140980983,
    Int.negSucc 16610922829, Int.negSucc 40202928279, Int.ofNat 5763462635, Int.ofNat 29574735034, Int.ofNat 4694817076, Int.negSucc 19687888515, Int.negSucc 13258814991, Int.ofNat 6522931021,
    Int.ofNat 13896193991, Int.ofNat 6644583325, Int.negSucc 2839867869, Int.negSucc 6440661664, Int.negSucc 4647529831, Int.negSucc 1448884004, Int.ofNat 599222137, Int.ofNat 1184255359,
    Int.ofNat 966829369, Int.ofNat 572815906, Int.ofNat 275482210, Int.ofNat 112546234, Int.ofNat 40144979, Int.ofNat 12625679, Int.ofNat 3563135, Int.ofNat 899673,
    Int.ofNat 207294, Int.ofNat 43178, Int.ofNat 8395, Int.ofNat 1523, Int.ofNat 273, Int.ofNat 50, Int.ofNat 9, Int.ofNat 1
],
  [
    Int.ofNat 25344196166069035, Int.negSucc 48714651640581009, Int.ofNat 42932288206958643, Int.negSucc 33910885997365595, Int.ofNat 22960531407080841, Int.negSucc 12198243550659737, Int.ofNat 3966707310402367, Int.ofNat 322397970820307,
    Int.negSucc 1078950451738374, Int.ofNat 182616484109444, Int.ofNat 502833483251276, Int.negSucc 370469846389623, Int.negSucc 64404973330289, Int.ofNat 217776015944937, Int.negSucc 77085222381122, Int.negSucc 57123827817571,
    Int.ofNat 51154800955069, Int.ofNat 3808903603658, Int.negSucc 17787561525902, Int.ofNat 2398081498577, Int.ofNat 4743568116814, Int.negSucc 1020689346309, Int.negSucc 1215466337617, Int.ofNat 158706421803,
    Int.ofNat 358202227847, Int.ofNat 30877051174, Int.negSucc 90971069234, Int.ofNat 632654085, Int.ofNat 4553728069, Int.ofNat 13917861486, Int.ofNat 14180443257, Int.negSucc 43215439289,
    Int.negSucc 8820790499, Int.ofNat 10049964599, Int.negSucc 26585347651, Int.ofNat 35617092932, Int.ofNat 43971096182, Int.negSucc 44499946247, Int.negSucc 6519853073, Int.ofNat 39678113361,
    Int.negSucc 48244027931, Int.negSucc 46672444038, Int.ofNat 74895697894, Int.ofNat 55849273761, Int.negSucc 69321930410, Int.negSucc 53507189748, Int.ofNat 49379880338, Int.ofNat 43242555304,
    Int.negSucc 29462022665, Int.negSucc 34200947613, Int.ofNat 14101477955, Int.ofNat 28381633512, Int.negSucc 1466928038, Int.negSucc 21646301765, Int.negSucc 9530601895, Int.ofNat 9676152800,
    Int.ofNat 13535111971, Int.ofNat 4610299410, Int.negSucc 4278261597, Int.negSucc 6520919821, Int.negSucc 4039935844, Int.negSucc 888062090, Int.ofNat 859647890, Int.ofNat 1202897013,
    Int.ofNat 897127556, Int.ofNat 501964022, Int.ofNat 230745170, Int.ofNat 90838482, Int.ofNat 31155089, Int.ofNat 9505085, Int.ofNat 2576622, Int.ofNat 633582,
    Int.ofNat 139762, Int.ofNat 28506, Int.ofNat 5320, Int.ofNat 960, Int.ofNat 172, Int.ofNat 32, Int.ofNat 6, Int.ofNat 0
],
  [
    Int.negSucc 7505323968274847, Int.ofNat 14098574671346563, Int.negSucc 11563389214298537, Int.ofNat 7994821007429618, Int.negSucc 4284029618073746, Int.ofNat 1376043496691760, Int.ofNat 133189433912962, Int.negSucc 332036331628356,
    Int.negSucc 77396001800237, Int.ofNat 327593731489000, Int.negSucc 162106100401542, Int.negSucc 129070673488692, Int.ofNat 201280627771944, Int.negSucc 54867887442475, Int.negSucc 75747534158101, Int.ofNat 66184878697481,
    Int.ofNat 3570495897716, Int.negSucc 28445392508750, Int.ofNat 7938372437144, Int.ofNat 7824576524473, Int.negSucc 4165695622537, Int.negSucc 1852400435862, Int.ofNat 1354777544631, Int.ofNat 507334021656,
    Int.negSucc 337229410570, Int.negSucc 152316079825, Int.ofNat 52065152932, Int.ofNat 90726021530, Int.ofNat 7182997675, Int.negSucc 44396383768, Int.ofNat 4209420776, Int.negSucc 30819515770,
    Int.negSucc 11969228941, Int.ofNat 32311534519, Int.negSucc 17225447859, Int.ofNat 10933392098, Int.ofNat 38760620417, Int.negSucc 26121157309, Int.negSucc 7750302545, Int.ofNat 19986625459,
    Int.negSucc 50581048247, Int.negSucc 19913529300, Int.ofNat 84632363194, Int.ofNat 26352195110, Int.negSucc 80500431657, Int.negSucc 30757026721, Int.ofNat 58951784134, Int.ofNat 30493501743,
    Int.negSucc 38826344524, Int.negSucc 27756034635, Int.ofNat 23264142553, Int.ofNat 25201524758, Int.negSucc 8835460805, Int.negSucc 21681569367, Int.negSucc 5099397479, Int.ofNat 12338678849,
    Int.ofNat 12593568048, Int.ofNat 2257775924, Int.negSucc 5505853577, Int.negSucc 6366471649, Int.negSucc 3329869135, Int.negSucc 326903538, Int.ofNat 1066270784, Int.ofNat 1190279182,
    Int.ofNat 812912735, Int.ofNat 429490469, Int.ofNat 188713444, Int.ofNat 71075255, Int.ofNat 23545672, Int.ofNat 6875726, Int.ofNat 1809527, Int.ofNat 424363,
    Int.ofNat 91338, Int.ofNat 17737, Int.ofNat 3271, Int.ofNat 577, Int.ofNat 105, Int.ofNat 20, Int.ofNat 3, Int.ofNat 0
]
]

private def c2_LL_6_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 1491544129095734, Int.negSucc 2724400553805587, Int.ofNat 2040138457754144, Int.negSucc 1173668095625699, Int.ofNat 425724867406268, Int.negSucc 14759330389583, Int.negSucc 43168841921346, Int.negSucc 63006811584213,
    Int.ofNat 98978427811541, Int.ofNat 9266555747529, Int.negSucc 133847357801387, Int.ofNat 126165410576575, Int.negSucc 4316107569400, Int.negSucc 85407352434264, Int.ofNat 62215064556275, Int.ofNat 9971901017939,
    Int.negSucc 37278388607990, Int.ofNat 12676038952559, Int.ofNat 10988250377284, Int.negSucc 8670023180502, Int.negSucc 1787935950543, Int.ofNat 3342538899605, Int.ofNat 154858642925, Int.negSucc 1079797468042,
    Int.ofNat 9538984953, Int.ofNat 309085662017, Int.ofNat 40542305684, Int.negSucc 38100100353, Int.negSucc 74200048700, Int.ofNat 19644626787, Int.ofNat 23686982242, Int.negSucc 53523201917,
    Int.ofNat 23303613972, Int.ofNat 4906198183, Int.negSucc 38739399988, Int.ofNat 64440317204, Int.ofNat 29099871428, Int.negSucc 67340167563, Int.ofNat 12518797512, Int.ofNat 25121098791,
    Int.negSucc 63709374141, Int.ofNat 2281028556, Int.ofNat 91089603083, Int.negSucc 1503480504, Int.negSucc 88429091063, Int.negSucc 7144414663, Int.ofNat 69327913142, Int.ofNat 11796528212,
    Int.negSucc 47637395136, Int.negSucc 14815733068, Int.ofNat 29818688136, Int.ofNat 18715962775, Int.negSucc 14869201398, Int.negSucc 20502635006, Int.negSucc 69354947, Int.ofNat 14459345495,
    Int.ofNat 10781478256, Int.negSucc 146131827, Int.negSucc 6486307116, Int.negSucc 5952499907, Int.negSucc 2526592535, Int.ofNat 187216906, Int.ofNat 1222557177, Int.ofNat 1140262188,
    Int.ofNat 718469997, Int.ofNat 358363926, Int.ofNat 149646127, Int.ofNat 54139977, Int.ofNat 17099593, Int.ofNat 4830423, Int.ofNat 1208069, Int.ofNat 275509,
    Int.ofNat 56106, Int.ofNat 10704, Int.ofNat 1894, Int.ofNat 337, Int.ofNat 64, Int.ofNat 12, Int.ofNat 2, Int.ofNat 0
],
  [
    Int.negSucc 194650508238264, Int.ofNat 339799088652811, Int.negSucc 216289217983602, Int.ofNat 79604209434116, Int.ofNat 10417886271812, Int.negSucc 33465989729497, Int.ofNat 20844790104952, Int.negSucc 22587622727508,
    Int.ofNat 52608634685176, Int.negSucc 70609644131091, Int.ofNat 33972626891728, Int.ofNat 36970928488073, Int.negSucc 71966401867045, Int.ofNat 36979762407176, Int.ofNat 21822609950704, Int.negSucc 39639935672100,
    Int.ofNat 12075344710857, Int.ofNat 14551185924799, Int.negSucc 12787633343648, Int.negSucc 1457430396899, Int.ofNat 5802602340676, Int.negSucc 962574756571, Int.negSucc 1931158156128, Int.ofNat 608510452445,
    Int.ofNat 610430156918, Int.negSucc 191437477010, Int.negSucc 175585473576, Int.ofNat 33941361224, Int.ofNat 53434870418, Int.ofNat 5823383670, Int.negSucc 40423016075, Int.negSucc 28028474325,
    Int.ofNat 14566819892, Int.ofNat 3263837232, Int.ofNat 15892899460, Int.ofNat 37455098396, Int.negSucc 23007930739, Int.negSucc 28497994860, Int.ofNat 31562375470, Int.negSucc 14059164019,
    Int.negSucc 58787786053, Int.ofNat 41488373056, Int.ofNat 82328541046, Int.negSucc 41031723377, Int.negSucc 81743838876, Int.ofNat 25862422473, Int.ofNat 64645130187, Int.negSucc 9492472058,
    Int.negSucc 47065596032, Int.negSucc 2528591328, Int.ofNat 33775825589, Int.ofNat 11159576493, Int.negSucc 20877023600, Int.negSucc 17091230914, Int.ofNat 5265969341, Int.ofNat 15413044006,
    Int.ofNat 8393170416, Int.negSucc 2581306067, Int.negSucc 7081389496, Int.negSucc 5277621563, Int.negSucc 1694393455, Int.ofNat 651612611, Int.ofNat 1307270011, Int.ofNat 1060588694,
    Int.ofNat 617456037, Int.ofNat 289878321, Int.ofNat 115424304, Int.ofNat 39629882, Int.ofNat 12056231, Int.ofNat 3224853, Int.ofNat 781615, Int.ofNat 167817,
    Int.ofNat 33404, Int.ofNat 6026, Int.ofNat 1069, Int.ofNat 194, Int.ofNat 37, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 926351518992, Int.ofNat 4340395200975, Int.negSucc 18222015179883, Int.ofNat 29723376162913, Int.negSucc 31630663540120, Int.ofNat 25605881848131, Int.negSucc 18807800093942, Int.ofNat 13824229291703,
    Int.negSucc 3563193084916, Int.negSucc 17845060240824, Int.ofNat 39067227863407, Int.negSucc 36597442689111, Int.ofNat 4478219184694, Int.ofNat 29373443454901, Int.negSucc 31674062669954, Int.ofNat 4606543935438,
    Int.ofNat 17716903689087, Int.negSucc 14057834786988, Int.negSucc 2082745274507, Int.ofNat 8137323077735, Int.negSucc 2301442277381, Int.negSucc 2788513924470, Int.ofNat 1710998354937, Int.ofNat 713321525745,
    Int.negSucc 670029573338, Int.negSucc 199122202315, Int.ofNat 223924957294, Int.ofNat 107619036846, Int.negSucc 107593088901, Int.negSucc 38200536952, Int.ofNat 11424389944, Int.negSucc 24570161962,
    Int.ofNat 41758271686, Int.ofNat 6475841617, Int.negSucc 27491438890, Int.ofNat 46986443125, Int.ofNat 2983340637, Int.negSucc 45137670471, Int.ofNat 16543433983, Int.negSucc 11851713838,
    Int.negSucc 39071270989, Int.ofNat 59466407813, Int.ofNat 56676059238, Int.negSucc 65423823662, Int.negSucc 61742942640, Int.ofNat 47377391835, Int.ofNat 55976437559, Int.negSucc 28329683010,
    Int.negSucc 45103020004, Int.ofNat 13364718284, Int.ofNat 34294254268, Int.ofNat 325173228, Int.negSucc 23919821297, Int.negSucc 12025585351, Int.ofNat 10111697788, Int.ofNat 15367746108,
    Int.ofNat 5285796224, Int.negSucc 4737907011, Int.negSucc 7249205682, Int.negSucc 4391152579, Int.negSucc 848368760, Int.ofNat 1016359576, Int.ofNat 1330868414, Int.ofNat 952842213,
    Int.ofNat 513906998, Int.ofNat 227684855, Int.ofNat 85543886, Int.ofNat 28140227, Int.ofNat 8075303, Int.ofNat 2085414, Int.ofNat 473834, Int.ofNat 98996,
    Int.ofNat 18425, Int.ofNat 3303, Int.ofNat 577, Int.ofNat 107, Int.ofNat 23, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1084074306049, Int.negSucc 2172730606403, Int.ofNat 1650540339273, Int.ofNat 395854059542, Int.negSucc 4065477431471, Int.ofNat 8261771394314, Int.negSucc 11815839479167, Int.ofNat 14562628747300,
    Int.negSucc 16108349865286, Int.ofNat 13368846670926, Int.negSucc 2442569234146, Int.negSucc 14104002340414, Int.ofNat 23704952999017, Int.negSucc 15206353955400, Int.negSucc 5465852832939, Int.ofNat 17890229209348,
    Int.negSucc 10892775722204, Int.negSucc 4244409699204, Int.ofNat 9481703323842, Int.negSucc 2828538344896, Int.negSucc 3667551972318, Int.ofNat 2906392546798, Int.ofNat 679621990875, Int.negSucc 1383483220842,
    Int.ofNat 34348810859, Int.ofNat 493125827087, Int.ofNat 3883603884, Int.negSucc 209352493525, Int.negSucc 28188501631, Int.ofNat 89861854796, Int.negSucc 37582177215, Int.negSucc 10007929485,
    Int.ofNat 30191882583, Int.negSucc 37533904015, Int.ofNat 43373220928, Int.ofNat 53669187555, Int.negSucc 74824945793, Int.negSucc 20139230522, Int.ofNat 50260225038, Int.negSucc 41247427771,
    Int.negSucc 27330766590, Int.ofNat 83743493991, Int.ofNat 28807895820, Int.negSucc 90486243346, Int.negSucc 35395227570, Int.ofNat 73093765504, Int.ofNat 34428937627, Int.negSucc 48257352606,
    Int.negSucc 30774643742, Int.ofNat 26474854403, Int.ofNat 28725446038, Int.negSucc 9283222641, Int.negSucc 25031737001, Int.negSucc 5476077744, Int.ofNat 14354207281, Int.ofNat 13747244983,
    Int.ofNat 1926048690, Int.negSucc 6511600968, Int.negSucc 6948710132, Int.negSucc 3316802142, Int.negSucc 79109267, Int.ofNat 1288570297, Int.ofNat 1285035991, Int.ofNat 826432630,
    Int.ofNat 414060352, Int.ofNat 171766517, Int.ofNat 61415591, Int.ofNat 18976016, Int.ofNat 5234611, Int.ofNat 1262300, Int.ofNat 277928, Int.ofNat 53850,
    Int.ofNat 9879, Int.ofNat 1694, Int.ofNat 305, Int.ofNat 64, Int.ofNat 12, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2659735313868, Int.negSucc 5310160700050, Int.ofNat 5279411333162, Int.negSucc 5157394308832, Int.ofNat 4682935999196, Int.negSucc 3525591749457, Int.ofNat 1474338423587, Int.ofNat 1432279449905,
    Int.negSucc 5127903982010, Int.ofNat 9068978817634, Int.negSucc 11342324195486, Int.ofNat 8562696968936, Int.ofNat 428366997673, Int.negSucc 10594663887765, Int.ofNat 12821140932555, Int.negSucc 4183089591448,
    Int.negSucc 6814176906122, Int.ofNat 8908087221710, Int.negSucc 1816798009414, Int.negSucc 4528566604376, Int.ofNat 3616681475433, Int.ofNat 730850677555, Int.negSucc 2093705096573, Int.ofNat 384317878120,
    Int.ofNat 823578338619, Int.negSucc 300168591163, Int.negSucc 295350479645, Int.ofNat 118422191755, Int.ofNat 99221504999, Int.negSucc 58948538122, Int.negSucc 50272425942, Int.ofNat 17769202409,
    Int.ofNat 25422664317, Int.ofNat 19588179443, Int.ofNat 18932417790, Int.negSucc 21967419819, Int.negSucc 29707374662, Int.ofNat 20347484204, Int.ofNat 1627092777, Int.negSucc 48696009499,
    Int.ofNat 22277372131, Int.ofNat 84296112781, Int.negSucc 23320645103, Int.negSucc 92648036245, Int.ofNat 9845283335, Int.ofNat 75650776969, Int.ofNat 5452572845, Int.negSucc 53871662164,
    Int.negSucc 15488785582, Int.ofNat 36193016598, Int.ofNat 20607957682, Int.negSucc 19717967742, Int.negSucc 22338569395, Int.ofNat 2137652235, Int.ofNat 16767035578, Int.ofNat 11022572433,
    Int.negSucc 1585886015, Int.negSucc 7660071914, Int.negSucc 6178595358, Int.negSucc 2178984796, Int.ofNat 603599642, Int.ofNat 1433991024, Int.ofNat 1186609715, Int.ofNat 690048169,
    Int.ofNat 320099599, Int.ofNat 125257149, Int.ofNat 41854588, Int.ofNat 12367442, Int.ofNat 3173303, Int.ofNat 738420, Int.ofNat 149832, Int.ofNat 28415,
    Int.ofNat 4868, Int.ofNat 855, Int.ofNat 167, Int.ofNat 34, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1302811205772, Int.negSucc 2680368802259, Int.ofNat 2870422927520, Int.negSucc 3194809430953, Int.ofNat 3584514472403, Int.negSucc 3984168197360, Int.ofNat 4157143260031, Int.negSucc 3890032477713,
    Int.ofNat 2816687200255, Int.negSucc 713944956698, Int.negSucc 2547337277931, Int.ofNat 5994032115474, Int.negSucc 7424103735669, Int.ofNat 4390503207059, Int.ofNat 2209054792274, Int.negSucc 7321889705030,
    Int.ofNat 5919005668154, Int.ofNat 535878860314, Int.negSucc 5044468717376, Int.ofNat 3385586803054, Int.ofNat 1098150223420, Int.negSucc 2597209515925, Int.ofNat 643645778491, Int.ofNat 1104130639772,
    Int.negSucc 650727975773, Int.negSucc 367662940430, Int.ofNat 374920451219, Int.ofNat 65352269278, Int.negSucc 175679061878, Int.negSucc 3474927146, Int.ofNat 17895186475, Int.ofNat 38282705233,
    Int.ofNat 32237832958, Int.negSucc 47586577807, Int.ofNat 19566660240, Int.ofNat 32651546429, Int.negSucc 54354745519, Int.negSucc 6987712462, Int.ofNat 17022331553, Int.negSucc 29094977824,
    Int.ofNat 37387369280, Int.ofNat 60204949057, Int.negSucc 54337361782, Int.negSucc 73940442944, Int.ofNat 40260074562, Int.ofNat 70700114888, Int.negSucc 21662226958, Int.negSucc 57043734976,
    Int.ofNat 7038996423, Int.ofNat 40973764754, Int.ofNat 6056221465, Int.negSucc 25897069187, Int.negSucc 16468822985, Int.ofNat 9231716771, Int.ofNat 17561890477, Int.ofNat 7017542147,
    Int.negSucc 4720032613, Int.negSucc 8084042293, Int.negSucc 5043299622, Int.negSucc 1019157881, Int.ofNat 1115075598, Int.ofNat 1474181902, Int.ofNat 1043145044, Int.ofNat 551539787,
    Int.ofNat 238420854, Int.ofNat 86644209, Int.ofNat 27515299, Int.ofNat 7531417, Int.ofNat 1856370, Int.ofNat 396059, Int.ofNat 78183, Int.ofNat 13598,
    Int.ofNat 2360, Int.ofNat 428, Int.ofNat 87, Int.ofNat 22, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 162127019542, Int.ofNat 261962250351, Int.negSucc 148037454153, Int.negSucc 107736604320, Int.ofNat 442533037115, Int.negSucc 952756279532, Int.ofNat 1546445454407, Int.negSucc 2248293470999,
    Int.ofNat 2818460633598, Int.negSucc 3079620952091, Int.ofNat 2558057894551, Int.negSucc 957676523335, Int.negSucc 1714867289512, Int.ofNat 4223262978816, Int.negSucc 4557533295226, Int.ofNat 1598888011894,
    Int.ofNat 2724245946493, Int.negSucc 4474921187468, Int.ofNat 2009215812061, Int.ofNat 1803293874496, Int.negSucc 2733650253348, Int.ofNat 591764994727, Int.ofNat 1344332944722, Int.negSucc 931462822719,
    Int.negSucc 382374111449, Int.ofNat 612804890227, Int.ofNat 5903422598, Int.negSucc 327257444378, Int.ofNat 72274844208, Int.ofNat 83293374023, Int.negSucc 26539623550, Int.ofNat 26050985031,
    Int.negSucc 34578400533, Int.ofNat 17456596150, Int.ofNat 71435518102, Int.negSucc 73819121073, Int.negSucc 52068700467, Int.ofNat 65727062819, Int.negSucc 12455703693, Int.negSucc 39300096939,
    Int.ofNat 69845454130, Int.ofNat 37485720865, Int.negSucc 90488184063, Int.negSucc 46140435718, Int.ofNat 79184747644, Int.ofNat 45916602412, Int.negSucc 53049546058, Int.negSucc 40116320128,
    Int.ofNat 27272863640, Int.ofNat 35249556715, Int.negSucc 7392158728, Int.negSucc 28820493596, Int.negSucc 8053597434, Int.ofNat 15574804713, Int.ofNat 15783456863, Int.ofNat 2499405845,
    Int.negSucc 7211324360, Int.negSucc 7743303427, Int.negSucc 3608693587, Int.ofNat 3810940, Int.ofNat 1467748373, Int.ofNat 1404030553, Int.ofNat 873129036, Int.ofNat 422597768,
    Int.ofNat 168258909, Int.ofNat 57662882, Int.ofNat 16885397, Int.ofNat 4417401, Int.ofNat 993760, Int.ofNat 205154, Int.ofNat 36659, Int.ofNat 6379,
    Int.ofNat 1091, Int.ofNat 211, Int.ofNat 54, Int.ofNat 11, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 558336305827, Int.ofNat 1096500020241, Int.negSucc 1098071400829, Int.ofNat 1043850263482, Int.negSucc 980739530024, Int.ofNat 811508602767, Int.negSucc 567403939257, Int.ofNat 140144432601,
    Int.ofNat 420474879050, Int.negSucc 1150873249396, Int.ofNat 1848706962513, Int.negSucc 2286740609366, Int.ofNat 1976716416615, Int.negSucc 636511934333, Int.negSucc 1455734014300, Int.ofNat 3008128696770,
    Int.negSucc 2528307201865, Int.ofNat 53288398754, Int.ofNat 2318023310036, Int.negSucc 2221723185738, Int.ofNat 72427421488, Int.ofNat 1575377341047, Int.negSucc 1022003021320, Int.negSucc 432338110572,
    Int.ofNat 808653049034, Int.negSucc 102902348902, Int.negSucc 424838431859, Int.ofNat 159719032637, Int.ofNat 139343488009, Int.negSucc 90587452789, Int.negSucc 21885025889, Int.ofNat 33289989032,
    Int.ofNat 32393378900, Int.ofNat 20753995615, Int.negSucc 47482881583, Int.negSucc 38897470668, Int.ofNat 35139276166, Int.ofNat 10839208038, Int.negSucc 44099345177, Int.ofNat 20489298961,
    Int.ofNat 78621095960, Int.negSucc 27671690725, Int.negSucc 96843857144, Int.ofNat 14306053184, Int.ofNat 84787042838, Int.ofNat 5326849764, Int.negSucc 61717373612, Int.negSucc 19279079337,
    Int.ofNat 41230788077, Int.ofNat 25244754972, Int.negSucc 22164218844, Int.negSucc 25926189985, Int.ofNat 2393658522, Int.ofNat 18980725015, Int.ofNat 12156253147, Int.negSucc 2177808173,
    Int.negSucc 8694844306, Int.negSucc 6660544683, Int.negSucc 2104902795, Int.ofNat 864583154, Int.ofNat 1618790981, Int.ofNat 1256357851, Int.ofNat 694919330, Int.ofNat 306188653,
    Int.ofNat 113833201, Int.ofNat 35781524, Int.ofNat 9955674, Int.ofNat 2366738, Int.ofNat 512548, Int.ofNat 94876, Int.ofNat 16769, Int.ofNat 2753,
    Int.ofNat 508, Int.ofNat 122, Int.ofNat 27, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_6_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 322053855935, Int.ofNat 632070771226, Int.negSucc 693178180963, Int.ofNat 726252106565, Int.negSucc 822616219611, Int.ofNat 872009908644, Int.negSucc 948844197103, Int.ofNat 924588247598,
    Int.negSucc 840614729054, Int.ofNat 558319838733, Int.negSucc 107984709435, Int.negSucc 555013068213, Int.ofNat 1251414037035, Int.negSucc 1678552376865, Int.ofNat 1418648428570, Int.negSucc 252756551603,
    Int.negSucc 1232576204672, Int.ofNat 1966275124830, Int.negSucc 1062040755716, Int.negSucc 668053436644, Int.ofNat 1576487856969, Int.negSucc 753616313098, Int.negSucc 634243482978, Int.ofNat 938697123664,
    Int.negSucc 161085125757, Int.negSucc 509954394358, Int.ofNat 288800926072, Int.ofNat 131493048955, Int.negSucc 149383007958, Int.negSucc 34579898834, Int.ofNat 72272869978, Int.ofNat 67620068921,
    Int.negSucc 49776009241, Int.negSucc 41512400310, Int.ofNat 40001964263, Int.negSucc 19717441232, Int.negSucc 27002995745, Int.ofNat 18985169885, Int.negSucc 3280557824, Int.ofNat 30951905803,
    Int.ofNat 40027687985, Int.negSucc 59470938779, Int.negSucc 65807484759, Int.ofNat 49851978977, Int.ofNat 73696345702, Int.negSucc 28555158299, Int.negSucc 65108174878, Int.ofNat 10577034535,
    Int.ofNat 48315560260, Int.ofNat 5071512706, Int.negSucc 30643193129, Int.negSucc 17507081740, Int.ofNat 11739059989, Int.ofNat 19691464608, Int.ofNat 6700424328, Int.negSucc 6183730099,
    Int.negSucc 8998701434, Int.negSucc 5064803801, Int.negSucc 628254727, Int.ofNat 1441661969, Int.ofNat 1610819735, Int.ofNat 1053659101, Int.ofNat 521126536, Int.ofNat 211626049,
    Int.ofNat 71699630, Int.ofNat 21265499, Int.ofNat 5352447, Int.ofNat 1218507, Int.ofNat 234907, Int.ofNat 42601, Int.ofNat 6855, Int.ofNat 1207,
    Int.ofNat 266, Int.ofNat 61, Int.ofNat 19, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 42208054153, Int.negSucc 91143589761, Int.ofNat 45188693358, Int.negSucc 8355050235, Int.negSucc 82483144227, Int.ofNat 174279126504, Int.negSucc 314706499384, Int.ofNat 458558528860,
    Int.negSucc 615337161493, Int.ofNat 737503329408, Int.negSucc 767490892801, Int.ofNat 656157449329, Int.negSucc 304852565396, Int.negSucc 221854247248, Int.ofNat 841440655889, Int.negSucc 1132041803568,
    Int.ofNat 832846533958, Int.ofNat 134601350322, Int.negSucc 1050079505282, Int.ofNat 1121208639566, Int.negSucc 167853704932, Int.negSucc 857610553055, Int.ofNat 871941405627, Int.negSucc 37133166595,
    Int.negSucc 619665153066, Int.ofNat 384270484326, Int.ofNat 131258544540, Int.negSucc 245053538978, Int.ofNat 16052541099, Int.ofNat 96057187056, Int.ofNat 55312577714, Int.negSucc 68185452118,
    Int.negSucc 46287249452, Int.ofNat 94485768045, Int.negSucc 38621630136, Int.negSucc 88925908502, Int.ofNat 67345021708, Int.ofNat 26494919308, Int.negSucc 39814743724, Int.ofNat 47225907764,
    Int.ofNat 25436039913, Int.negSucc 89400599053, Int.negSucc 34463049068, Int.ofNat 92347953864, Int.ofNat 41236333253, Int.negSucc 68939393444, Int.negSucc 40159301737, Int.ofNat 38547841224,
    Int.ofNat 37727389562, Int.negSucc 13325343609, Int.negSucc 32717697448, Int.negSucc 5870393409, Int.ofNat 19483997033, Int.ofNat 16539747954, Int.ofNat 639885722, Int.negSucc 8971077466,
    Int.negSucc 8169021620, Int.negSucc 3124309557, Int.ofNat 573528288, Int.ofNat 1763988475, Int.ofNat 1457702479, Int.ofNat 826934117, Int.ofNat 370235560, Int.ofNat 135897395,
    Int.ofNat 43080441, Int.ofNat 11502213, Int.ofNat 2756804, Int.ofNat 555375, Int.ofNat 104068, Int.ofNat 16727, Int.ofNat 2837, Int.ofNat 566,
    Int.ofNat 131, Int.ofNat 43, Int.ofNat 8, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 162544467393, Int.negSucc 328819196528, Int.ofNat 322898095077, Int.negSucc 320390135096, Int.ofNat 304356905363, Int.negSucc 278970758375, Int.ofNat 231886072552, Int.negSucc 154842912900,
    Int.ofNat 48746237786, Int.ofNat 102664752951, Int.negSucc 263951828303, Int.ofNat 437976844124, Int.negSucc 522825998455, Int.ofNat 495252609798, Int.negSucc 226495704711, Int.negSucc 192693633585,
    Int.ofNat 654423219450, Int.negSucc 764082632284, Int.ofNat 365074982178, Int.ofNat 390279417045, Int.negSucc 854093274939, Int.ofNat 545459774133, Int.ofNat 210703957959, Int.negSucc 669513399007,
    Int.ofNat 335462660070, Int.ofNat 197728585607, Int.negSucc 329185796856, Int.ofNat 52058710491, Int.ofNat 154236548870, Int.negSucc 10229844042, Int.negSucc 68915045630, Int.negSucc 6669642456,
    Int.ofNat 82636023233, Int.negSucc 46632066896, Int.negSucc 94371626344, Int.ofNat 64997249965, Int.ofNat 48877413679, Int.negSucc 57225617845, Int.ofNat 13862225616, Int.ofNat 73256579774,
    Int.negSucc 47587621034, Int.negSucc 95097769150, Int.ofNat 44190028219, Int.ofNat 92200125761, Int.negSucc 19044653517, Int.negSucc 72262036938, Int.negSucc 6346495959, Int.ofNat 51341600822,
    Int.ofNat 21082921112, Int.negSucc 30799686471, Int.negSucc 26599293867, Int.ofNat 8163315375, Int.ofNat 22306995352, Int.ofNat 10701582907, Int.negSucc 5087114527, Int.negSucc 10119760505,
    Int.negSucc 6350394289, Int.negSucc 1235660473, Int.ofNat 1464770422, Int.ofNat 1804752270, Int.ofNat 1217116915, Int.ofNat 608704417, Int.ofNat 243653612, Int.ofNat 82824418,
    Int.ofNat 23506024, Int.ofNat 5938660, Int.ofNat 1252853, Int.ofNat 243683, Int.ofNat 39701, Int.ofNat 6587, Int.ofNat 1184, Int.ofNat 268,
    Int.ofNat 88, Int.ofNat 19, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62752670384, Int.negSucc 130864252918, Int.ofNat 136367220958, Int.negSucc 149958216684, Int.ofNat 165929584108, Int.negSucc 180754808410, Int.ofNat 200256145022, Int.negSucc 199140514825,
    Int.ofNat 201224645560, Int.negSucc 150679066569, Int.ofNat 98588760044, Int.ofNat 37141833687, Int.negSucc 157765450295, Int.ofNat 336029630852, Int.negSucc 400490205330, Int.ofNat 379798746815,
    Int.negSucc 118407094632, Int.negSucc 252842501275, Int.ofNat 569824216472, Int.negSucc 555235989585, Int.ofNat 97637877900, Int.ofNat 400675642650, Int.negSucc 569043235301, Int.ofNat 161074206003,
    Int.ofNat 280837944719, Int.negSucc 320346079417, Int.ofNat 17058221797, Int.ofNat 215397808819, Int.negSucc 55250356713, Int.negSucc 103563632315, Int.ofNat 68310563410, Int.ofNat 59442420787,
    Int.negSucc 90414162426, Int.negSucc 39644010065, Int.ofNat 54931705122, Int.ofNat 9528649582, Int.negSucc 23255320034, Int.ofNat 7645046280, Int.ofNat 48846763853, Int.ofNat 2533360658,
    Int.negSucc 82563740682, Int.negSucc 28397710285, Int.ofNat 79801543492, Int.ofNat 52545127284, Int.negSucc 54917547715, Int.negSucc 61024625600, Int.ofNat 29709276987, Int.ofNat 53312527110,
    Int.negSucc 7181037810, Int.negSucc 38231734079, Int.negSucc 12143199616, Int.ofNat 18916277642, Int.ofNat 20577150443, Int.ofNat 3040957234, Int.negSucc 9321391758, Int.negSucc 9499089420,
    Int.negSucc 4028165717, Int.ofNat 429540888, Int.ofNat 1918611703, Int.ofNat 1647229292, Int.ofNat 938362023, Int.ofNat 413155765, Int.ofNat 151198140, Int.ofNat 45719539,
    Int.ofNat 12189674, Int.ofNat 2696699, Int.ofNat 545966, Int.ofNat 91083, Int.ofNat 15023, Int.ofNat 2458, Int.ofNat 530, Int.ofNat 174,
    Int.ofNat 40, Int.ofNat 13, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30091478184, Int.negSucc 39736880863, Int.ofNat 69767342657, Int.negSucc 57381493523, Int.ofNat 99239139450, Int.negSucc 94062246394, Int.ofNat 148322821030, Int.negSucc 147340705517,
    Int.ofNat 206510955411, Int.negSucc 197070234038, Int.ofNat 234147267502, Int.negSucc 183895916894, Int.ofNat 146816258315, Int.negSucc 15557098871, Int.negSucc 125502046177, Int.ofNat 290219162938,
    Int.negSucc 394240646585, Int.ofNat 331406559265, Int.negSucc 121937986213, Int.negSucc 233298264748, Int.ofNat 412666873718, Int.negSucc 334118819056, Int.negSucc 33910017231, Int.ofNat 302524471582,
    Int.negSucc 223320370065, Int.negSucc 57736597247, Int.ofNat 221902294837, Int.negSucc 35766028238, Int.negSucc 149036775284, Int.ofNat 116319109845, Int.ofNat 73192786223, Int.negSucc 155443179937,
    Int.ofNat 8841665117, Int.ofNat 76724773394, Int.negSucc 65349450082, Int.ofNat 6313814629, Int.ofNat 53135739096, Int.negSucc 7470916512, Int.ofNat 7277763909, Int.negSucc 15787803715,
    Int.negSucc 66461058178, Int.ofNat 10744932038, Int.ofNat 95374169581, Int.ofNat 7514543102, Int.negSucc 88606844099, Int.negSucc 20465581879, Int.ofNat 60557343140, Int.ofNat 29189821586,
    Int.negSucc 30191391007, Int.negSucc 33056477738, Int.ofNat 4310595788, Int.ofNat 25314429268, Int.ofNat 13885913423, Int.negSucc 4516832573, Int.negSucc 11267594300, Int.negSucc 7471233368,
    Int.negSucc 1560818953, Int.ofNat 1559416899, Int.ofNat 2018059314, Int.ofNat 1351370288, Int.ofNat 662203121, Int.ofNat 262201274, Int.ofNat 84703704, Int.ofNat 23860580,
    Int.ofNat 5540800, Int.ofNat 1169511, Int.ofNat 201090, Int.ofNat 33419, Int.ofNat 5086, Int.ofNat 1020, Int.ofNat 321, Int.ofNat 82,
    Int.ofNat 30, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60050266958, Int.ofNat 140409518647, Int.negSucc 114570439140, Int.ofNat 128134324717, Int.negSucc 95065954515, Int.ofNat 97520149523, Int.negSucc 53364550339, Int.ofNat 38019693652,
    Int.ofNat 20690093872, Int.negSucc 58397409889, Int.ofNat 127029524622, Int.negSucc 177149835769, Int.ofNat 227001330347, Int.negSucc 246089465188, Int.ofNat 213195322386, Int.negSucc 133731285284,
    Int.negSucc 23133100902, Int.ofNat 168773674206, Int.negSucc 289755625826, Int.ofNat 238167804584, Int.negSucc 72626952597, Int.negSucc 161861896578, Int.ofNat 231617016058, Int.negSucc 89050166831,
    Int.negSucc 117233125853, Int.ofNat 177246482887, Int.ofNat 26219653003, Int.negSucc 164823973741, Int.ofNat 109361236545, Int.ofNat 102895731279, Int.negSucc 195228902543, Int.ofNat 14892558790,
    Int.ofNat 113274678327, Int.negSucc 113684177160, Int.ofNat 3455744938, Int.ofNat 108303737264, Int.negSucc 39978392366, Int.negSucc 27386063142, Int.ofNat 45586658321, Int.negSucc 50860690683,
    Int.negSucc 64559266230, Int.ofNat 83191759100, Int.ofNat 76494366361, Int.negSucc 68307563734, Int.negSucc 70906202575, Int.ofNat 32202449835, Int.ofNat 58735278560, Int.negSucc 937001631,
    Int.negSucc 43100339676, Int.negSucc 18188383422, Int.ofNat 20519002886, Int.ofNat 23890914982, Int.ofNat 4423906910, Int.negSucc 10171076740, Int.negSucc 10765334876, Int.negSucc 4527246336,
    Int.ofNat 468566906, Int.ofNat 2167861458, Int.ofNat 1807159824, Int.ofNat 1002199048, Int.ofNat 432078932, Int.ofNat 149597531, Int.ofNat 44579952, Int.ofNat 10874736,
    Int.ofNat 2394979, Int.ofNat 426033, Int.ofNat 72083, Int.ofNat 10471, Int.ofNat 1934, Int.ofNat 561, Int.ofNat 156, Int.ofNat 62,
    Int.ofNat 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 47953960768, Int.ofNat 113670620614, Int.negSucc 101625177110, Int.ofNat 124816982471, Int.negSucc 116966717758, Int.ofNat 142923101254, Int.negSucc 135311829013, Int.ofNat 157316079527,
    Int.negSucc 142355789944, Int.ofNat 148021814721, Int.negSucc 114980118426, Int.ofNat 88688200172, Int.negSucc 31537255321, Int.negSucc 30882192073, Int.ofNat 91291316530, Int.negSucc 152637132274,
    Int.ofNat 147185890032, Int.negSucc 128239258434, Int.ofNat 6241504030, Int.ofNat 75834331347, Int.negSucc 153220595844, Int.ofNat 88882672744, Int.ofNat 46053401393, Int.negSucc 124724363576,
    Int.ofNat 102327810223, Int.ofNat 97654653171, Int.negSucc 159140226200, Int.ofNat 65896221467, Int.ofNat 119847698558, Int.negSucc 198330116230, Int.ofNat 4143018884, Int.ofNat 131610783877,
    Int.negSucc 119496154966, Int.negSucc 9772275028, Int.ofNat 126083614397, Int.negSucc 38287673377, Int.negSucc 53554570600, Int.ofNat 63473333197, Int.negSucc 13904098473, Int.negSucc 98171340397,
    Int.ofNat 33983401341, Int.ofNat 108939856000, Int.negSucc 11609133913, Int.negSucc 89993334191, Int.negSucc 21258256680, Int.ofNat 62233509120, Int.ofNat 39064218730, Int.negSucc 33694359652,
    Int.negSucc 40067746130, Int.ofNat 4862088347, Int.ofNat 28416262113, Int.ofNat 15941374219, Int.negSucc 5101301149, Int.negSucc 12716533733, Int.negSucc 8165390243, Int.negSucc 1550349399,
    Int.ofNat 1883176835, Int.ofNat 2220877045, Int.ofNat 1429733076, Int.ofNat 676730294, Int.ofNat 252059397, Int.ofNat 79571742, Int.ofNat 20404431, Int.ofNat 4690341,
    Int.ofNat 864871, Int.ofNat 150038, Int.ofNat 21316, Int.ofNat 3634, Int.ofNat 938, Int.ofNat 279, Int.ofNat 119, Int.ofNat 22,
    Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30469381225, Int.negSucc 35390251870, Int.ofNat 57737974388, Int.negSucc 30551548136, Int.ofNat 47163096906, Int.negSucc 19677024517, Int.ofNat 26965026714, Int.negSucc 1613198667,
    Int.negSucc 3918299291, Int.ofNat 21638305579, Int.negSucc 40284087011, Int.ofNat 39896894123, Int.negSucc 64394471294, Int.ofNat 32398512976, Int.negSucc 48481905243, Int.negSucc 16505928308,
    Int.ofNat 12094922155, Int.negSucc 67739723620, Int.ofNat 41471380252, Int.negSucc 11160699178, Int.negSucc 46556135497, Int.ofNat 114961613369, Int.negSucc 56668661340, Int.negSucc 10640344707,
    Int.ofNat 155037681831, Int.negSucc 141698020376, Int.ofNat 1012782947, Int.ofNat 140054147170, Int.negSucc 184339834729, Int.negSucc 226386244, Int.ofNat 132623500583, Int.negSucc 117152183248,
    Int.negSucc 7856983858, Int.ofNat 110329317183, Int.negSucc 31163076745, Int.negSucc 40950191286, Int.ofNat 48802939341, Int.negSucc 357716765, Int.negSucc 82396596469, Int.negSucc 9491856391,
    Int.ofNat 89344166306, Int.ofNat 46853740496, Int.negSucc 64353519080, Int.negSucc 73737796580, Int.ofNat 32956858246, Int.ofNat 71724652382, Int.negSucc 4590479052, Int.negSucc 50914271911,
    Int.negSucc 18386251264, Int.ofNat 23573577987, Int.ofNat 26846900910, Int.ofNat 4054025945, Int.negSucc 12014473031, Int.negSucc 11788083731, Int.negSucc 4530891421, Int.ofNat 934684773,
    Int.ofNat 2459768225, Int.ofNat 1917345965, Int.ofNat 1007432670, Int.ofNat 405480583, Int.ofNat 135810029, Int.ofNat 36632384, Int.ofNat 8789519, Int.ofNat 1681394,
    Int.ofNat 300391, Int.ofNat 42563, Int.ofNat 6791, Int.ofNat 1511, Int.ofNat 472, Int.ofNat 213, Int.ofNat 44, Int.ofNat 16,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 16391539584, Int.ofNat 21244761556, Int.negSucc 34892083957, Int.ofNat 22402602584, Int.negSucc 40930219055, Int.ofNat 24450980794, Int.negSucc 49734939885, Int.ofNat 26585929105,
    Int.negSucc 58433089711, Int.ofNat 26896017804, Int.negSucc 61306505642, Int.ofNat 21487900550, Int.negSucc 49098917999, Int.ofNat 3801421865, Int.negSucc 11019697762, Int.negSucc 32569082028,
    Int.ofNat 53711422686, Int.negSucc 76863539132, Int.ofNat 104384658271, Int.negSucc 66483554382, Int.ofNat 41424382158, Int.ofNat 71837500554, Int.negSucc 129927589924, Int.ofNat 162368459411,
    Int.negSucc 75978586449, Int.negSucc 83855636385, Int.ofNat 177415676242, Int.negSucc 159005378986, Int.negSucc 20434832400, Int.ofNat 138839967480, Int.negSucc 129487364275, Int.ofNat 2980959986,
    Int.ofNat 100988610520, Int.negSucc 40573092427, Int.negSucc 6000235188, Int.ofNat 35234973739, Int.negSucc 24279558549, Int.negSucc 45947484917, Int.negSucc 16973159531, Int.ofNat 36983976681,
    Int.ofNat 75312063703, Int.negSucc 6929673072, Int.negSucc 99999146139, Int.negSucc 18653624271, Int.ofNat 81000883016, Int.ofNat 34885461980, Int.negSucc 43400323043, Int.negSucc 41936061539,
    Int.ofNat 8171252723, Int.ofNat 33171496500, Int.ofNat 16021836587, Int.negSucc 7664350483, Int.negSucc 14394206596, Int.negSucc 8257714897, Int.negSucc 863760776, Int.ofNat 2353347743,
    Int.ofNat 2406452748, Int.ofNat 1425346806, Int.ofNat 623254230, Int.ofNat 221847722, Int.ofNat 62982627, Int.ofNat 15772130, Int.ofNat 3130471, Int.ofNat 577345,
    Int.ofNat 82719, Int.ofNat 12611, Int.ofNat 2374, Int.ofNat 755, Int.ofNat 359, Int.ofNat 85, Int.ofNat 34, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43282093259, Int.negSucc 108585192701, Int.ofNat 82689814206, Int.negSucc 100305429146, Int.ofNat 69584645575, Int.negSucc 80504482681, Int.ofNat 43449482547, Int.negSucc 44245723166,
    Int.ofNat 631257287, Int.ofNat 11008951679, Int.negSucc 57028721102, Int.ofNat 77964363173, Int.negSucc 114216577868, Int.ofNat 131098841295, Int.negSucc 136696595740, Int.ofNat 126988141232,
    Int.negSucc 81851294486, Int.ofNat 31091058091, Int.ofNat 56656572122, Int.negSucc 117185686303, Int.ofNat 176212095966, Int.negSucc 151707064633, Int.ofNat 83833370885, Int.ofNat 55810632732,
    Int.negSucc 169036147803, Int.ofNat 189462817274, Int.negSucc 105826830243, Int.negSucc 82808893692, Int.ofNat 156674140193, Int.negSucc 133597624871, Int.negSucc 116821504, Int.ofNat 120874177254,
    Int.negSucc 59992959240, Int.ofNat 12953931705, Int.ofNat 41017270763, Int.negSucc 63165329498, Int.negSucc 21062264377, Int.ofNat 9201617382, Int.negSucc 14519271096, Int.ofNat 65548602172,
    Int.ofNat 54045940563, Int.negSucc 90842595952, Int.negSucc 71311994995, Int.ofNat 61720453544, Int.ofNat 70030975713, Int.negSucc 17186409788, Int.negSucc 57218937386, Int.negSucc 15268552281,
    Int.ofNat 31566102219, Int.ofNat 28245064379, Int.ofNat 577936200, Int.negSucc 14880850202, Int.negSucc 12237804429, Int.negSucc 3586295768, Int.ofNat 1720222117, Int.ofNat 2806202824,
    Int.ofNat 1916060255, Int.ofNat 916110982, Int.ofNat 347162702, Int.ofNat 103792950, Int.ofNat 27121125, Int.ofNat 5583858, Int.ofNat 1064163, Int.ofNat 155506,
    Int.ofNat 23151, Int.ofNat 3693, Int.ofNat 1145, Int.ofNat 568, Int.ofNat 154, Int.ofNat 66, Int.ofNat 6, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45469009149, Int.negSucc 102668104722, Int.ofNat 98858592577, Int.negSucc 118762823561, Int.ofNat 120831208356, Int.negSucc 147029938775, Int.ofNat 150277474481, Int.negSucc 177276161174,
    Int.ofNat 173051315513, Int.negSucc 190198534866, Int.ofNat 166321364039, Int.negSucc 158938833327, Int.ofNat 105580806650, Int.negSucc 62888504937, Int.negSucc 13322823184, Int.ofNat 82030513535,
    Int.negSucc 141944172986, Int.ofNat 193725547849, Int.negSucc 173002188162, Int.ofNat 150758235437, Int.negSucc 25632557315, Int.negSucc 64007525602, Int.ofNat 177845897623, Int.negSucc 205175758362,
    Int.ofNat 119396380882, Int.negSucc 14842916416, Int.negSucc 161393948777, Int.ofNat 167252744352, Int.negSucc 93363490165, Int.negSucc 28186076164, Int.ofNat 151266692476, Int.negSucc 70240028399,
    Int.negSucc 3733663269, Int.ofNat 60368765876, Int.negSucc 85180724748, Int.negSucc 19045980019, Int.ofNat 44025088936, Int.negSucc 43372761197, Int.ofNat 33219851736, Int.ofNat 95073239060,
    Int.negSucc 56355307518, Int.negSucc 105741075991, Int.ofNat 21809358244, Int.ofNat 88136076950, Int.ofNat 20674000106, Int.negSucc 58046463253, Int.negSucc 41125344576, Int.ofNat 20660988946,
    Int.ofNat 37548008941, Int.ofNat 11964713273, Int.negSucc 12353045748, Int.negSucc 15761484534, Int.negSucc 7139710699, Int.ofNat 408737196, Int.ofNat 3001568167, Int.ofNat 2446104527,
    Int.ofNat 1288890152, Int.ofNat 520938441, Int.ofNat 164088256, Int.ofNat 44724620, Int.ofNat 9547324, Int.ofNat 1880434, Int.ofNat 281597, Int.ofNat 41729,
    Int.ofNat 5765, Int.ofNat 1653, Int.ofNat 842, Int.ofNat 262, Int.ofNat 121, Int.ofNat 13, Int.ofNat 5, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 102774849847, Int.ofNat 168567859272, Int.negSucc 200242225146, Int.ofNat 157418715693, Int.negSucc 181106468246, Int.ofNat 129835256389, Int.negSucc 139619178390, Int.ofNat 77745113940,
    Int.negSucc 66369833457, Int.negSucc 3081785658, Int.ofNat 39009681380, Int.negSucc 101238987048, Int.ofNat 152942430278, Int.negSucc 177671817757, Int.ofNat 218508190006, Int.negSucc 170724627860,
    Int.ofNat 166343022467, Int.negSucc 42720311225, Int.negSucc 13107234502, Int.ofNat 138399568228, Int.negSucc 187805251708, Int.ofNat 182501138676, Int.negSucc 146682018066, Int.negSucc 17408527056,
    Int.ofNat 91360525425, Int.negSucc 191748437741, Int.ofNat 143007924623, Int.negSucc 9767124238, Int.negSucc 72739991892, Int.ofNat 155661026295, Int.negSucc 58497233597, Int.negSucc 42712862058,
    Int.ofNat 79662437738, Int.negSucc 76421859677, Int.negSucc 33194370995, Int.ofNat 63563005816, Int.negSucc 48691774113, Int.ofNat 2064528338, Int.ofNat 110253862957, Int.negSucc 16669988432,
    Int.negSucc 115112172383, Int.negSucc 23145598793, Int.ofNat 84682308642, Int.ofNat 59192090178, Int.negSucc 43310517144, Int.negSucc 62809468621, Int.ofNat 1726350825, Int.ofNat 41170325755,
    Int.ofNat 24857389432, Int.negSucc 6428932531, Int.negSucc 18056105262, Int.negSucc 11247186218, Int.negSucc 1658002201, Int.ofNat 2871810815, Int.ofNat 2963556350, Int.ofNat 1737502220,
    Int.ofNat 750341565, Int.ofNat 249066925, Int.ofNat 70782802, Int.ofNat 15657354, Int.ofNat 3185804, Int.ofNat 489928, Int.ofNat 73328, Int.ofNat 9115,
    Int.ofNat 2282, Int.ofNat 1166, Int.ofNat 425, Int.ofNat 210, Int.ofNat 27, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 37710870330, Int.ofNat 72626878176, Int.negSucc 84456813341, Int.ofNat 94840887972, Int.negSucc 109932512077, Int.ofNat 135684165549, Int.negSucc 145548942465, Int.ofNat 184806311949,
    Int.negSucc 176973433416, Int.ofNat 220733773083, Int.negSucc 179925948373, Int.ofNat 210913659305, Int.negSucc 126738290549, Int.ofNat 125616582240, Int.negSucc 9068577080, Int.negSucc 28420089028,
    Int.ofNat 128242230760, Int.negSucc 172764479993, Int.ofNat 180227971282, Int.negSucc 179876008642, Int.ofNat 63404111450, Int.negSucc 7966899196, Int.negSucc 130515970129, Int.ofNat 156769380265,
    Int.negSucc 140802500697, Int.ofNat 70097358292, Int.ofNat 72866838335, Int.negSucc 110304575484, Int.ofNat 118405368427, Int.negSucc 21391785061, Int.negSucc 74660908914, Int.ofNat 88790121510,
    Int.negSucc 46621363473, Int.negSucc 54819022839, Int.ofNat 60171168281, Int.negSucc 39891877067, Int.negSucc 12143428217, Int.ofNat 108777033440, Int.ofNat 10927649385, Int.negSucc 106532722328,
    Int.negSucc 58697053813, Int.ofNat 64904250925, Int.ofNat 88722265324, Int.negSucc 17363665425, Int.negSucc 75440869389, Int.negSucc 21713429478, Int.ofNat 37768900259, Int.ofNat 37178239759,
    Int.ofNat 2578588489, Int.negSucc 18496404381, Int.negSucc 15487437494, Int.negSucc 4446682502, Int.ofNat 2317048809, Int.ofNat 3404183642, Int.ofNat 2247086017, Int.ofNat 1038548646,
    Int.ofNat 363284707, Int.ofNat 107586392, Int.ofNat 24644009, Int.ofNat 5176441, Int.ofNat 817887, Int.ofNat 124887, Int.ofNat 14584, Int.ofNat 3039,
    Int.ofNat 1500, Int.ofNat 652, Int.ofNat 346, Int.ofNat 52, Int.ofNat 21, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 103632016703, Int.negSucc 160570678187, Int.ofNat 204496921157, Int.negSucc 153513368706, Int.ofNat 192998165690, Int.negSucc 134326861785, Int.ofNat 163949667481, Int.negSucc 94655707395,
    Int.ofNat 106305099922, Int.negSucc 28051821263, Int.ofNat 15188088086, Int.ofNat 59968229595, Int.negSucc 94297480481, Int.ofNat 140208881913, Int.negSucc 175971226129, Int.ofNat 160184920959,
    Int.negSucc 165630612537, Int.ofNat 78014637929, Int.negSucc 38840208313, Int.negSucc 71082787625, Int.ofNat 116162601764, Int.negSucc 148627729378, Int.ofNat 129785018102, Int.negSucc 44012585348,
    Int.negSucc 29041500338, Int.ofNat 109782372227, Int.negSucc 110003127515, Int.ofNat 58512286407, Int.ofNat 33860091079, Int.negSucc 80760798586, Int.ofNat 78497645763, Int.negSucc 16746495620,
    Int.negSucc 79313745181, Int.ofNat 42226298067, Int.negSucc 22317151662, Int.negSucc 7092576463, Int.ofNat 102193450111, Int.ofNat 19043964288, Int.negSucc 93860106630, Int.negSucc 77591186530,
    Int.ofNat 40304505363, Int.ofNat 104929248996, Int.ofNat 11949604421, Int.negSucc 77768447937, Int.negSucc 45127335584, Int.ofNat 27968941779, Int.ofNat 47056122742, Int.ofNat 13683155306,
    Int.negSucc 16805202927, Int.negSucc 19386218570, Int.negSucc 7801331833, Int.ofNat 1287060716, Int.ofNat 3703083414, Int.ofNat 2792295831, Int.ofNat 1382946147, Int.ofNat 509604445,
    Int.ofNat 157154092, Int.ofNat 37248731, Int.ofNat 8070264, Int.ofNat 1309526, Int.ofNat 205241, Int.ofNat 23403, Int.ofNat 3953, Int.ofNat 1777,
    Int.ofNat 945, Int.ofNat 539, Int.ofNat 93, Int.ofNat 40, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13036697816, Int.negSucc 19612393724, Int.ofNat 33638091909, Int.negSucc 37094415464, Int.ofNat 55613348532, Int.negSucc 70237315376, Int.ofNat 88678710134, Int.negSucc 112842973932,
    Int.ofNat 123902734792, Int.negSucc 150494466115, Int.ofNat 144001439961, Int.negSucc 159282973860, Int.ofNat 125813877776, Int.negSucc 114199683833, Int.ofNat 54539838292, Int.negSucc 12741531784,
    Int.negSucc 50691911665, Int.ofNat 96943881366, Int.negSucc 122628259008, Int.ofNat 124410120307, Int.negSucc 87058189823, Int.ofNat 24611919599, Int.ofNat 35796323443, Int.negSucc 94689007992,
    Int.ofNat 96711509186, Int.negSucc 55358050338, Int.ofNat 8095931114, Int.ofNat 82921601269, Int.negSucc 66067199009, Int.ofNat 40509604338, Int.negSucc 2025446851, Int.negSucc 98964914782,
    Int.ofNat 25312510319, Int.ofNat 5430066843, Int.ofNat 9539033354, Int.ofNat 93632047783, Int.ofNat 9099136900, Int.negSucc 87730711701, Int.negSucc 79905149001, Int.ofNat 22629261508,
    Int.ofNat 109288033786, Int.ofNat 36395011282, Int.negSucc 72399543687, Int.negSucc 64464369989, Int.ofNat 14234564218, Int.ofNat 53404012434, Int.ofNat 25446705241, Int.negSucc 13172702289,
    Int.negSucc 22534834823, Int.negSucc 11460828706, Int.negSucc 195713350, Int.ofNat 3809752916, Int.ofNat 3340179529, Int.ofNat 1774002137, Int.ofNat 688075895, Int.ofNat 220752895,
    Int.ofNat 54093682, Int.ofNat 12078096, Int.ofNat 2011062, Int.ofNat 324522, Int.ofNat 37165, Int.ofNat 5109, Int.ofNat 1919, Int.ofNat 1292,
    Int.ofNat 796, Int.ofNat 159, Int.ofNat 72, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64136310334, Int.ofNat 127075707437, Int.negSucc 127465837383, Int.ofNat 126115205223, Int.negSucc 123012406773, Int.ofNat 120355252534, Int.negSucc 109187839392, Int.ofNat 102783939852,
    Int.negSucc 78404605080, Int.ofNat 65802759655, Int.negSucc 26142297363, Int.ofNat 7365281518, Int.ofNat 40393000733, Int.negSucc 59970419949, Int.ofNat 94420739611, Int.negSucc 104278713555,
    Int.ofNat 95778587626, Int.negSucc 88226840743, Int.ofNat 25331355239, Int.negSucc 8667134417, Int.negSucc 67562483499, Int.ofNat 70304547327, Int.negSucc 76826865970, Int.ofNat 62138741173,
    Int.ofNat 28049732330, Int.negSucc 19587264066, Int.ofNat 91197907520, Int.negSucc 50020786843, Int.negSucc 19806589344, Int.negSucc 1124936167, Int.negSucc 98637527596, Int.ofNat 22136613434,
    Int.ofNat 42328157781, Int.ofNat 25513928537, Int.ofNat 77267858955, Int.negSucc 13038624109, Int.negSucc 89388897027, Int.negSucc 69018430918, Int.ofNat 18687784537, Int.ofNat 106284269646,
    Int.ofNat 50009415767, Int.negSucc 64283266370, Int.negSucc 77181752261, Int.ofNat 122032629, Int.ofNat 56183888632, Int.ofNat 36315455415, Int.negSucc 8247338484, Int.negSucc 24695430019,
    Int.negSucc 15102912736, Int.negSucc 2026588187, Int.ofNat 3702758774, Int.ofNat 3855307086, Int.ofNat 2195225459, Int.ofNat 894987084, Int.ofNat 298370891, Int.ofNat 75512553,
    Int.ofNat 17360782, Int.ofNat 2963344, Int.ofNat 492852, Int.ofNat 57669, Int.ofNat 6671, Int.ofNat 1855, Int.ofNat 1661, Int.ofNat 1110,
    Int.ofNat 261, Int.ofNat 126, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 14052431961, Int.ofNat 4906314227, Int.ofNat 22973403979, Int.ofNat 13684250431, Int.ofNat 7452569921, Int.ofNat 30360785199, Int.negSucc 18060761969, Int.ofNat 51805705227,
    Int.negSucc 50431612529, Int.ofNat 70555886292, Int.negSucc 80935565792, Int.ofNat 74090167218, Int.negSucc 94322130749, Int.ofNat 49361932970, Int.negSucc 74307850190, Int.negSucc 4228619127,
    Int.negSucc 18323911888, Int.negSucc 59140178028, Int.ofNat 46457904877, Int.negSucc 64303479728, Int.ofNat 69983587619, Int.ofNat 4491152035, Int.ofNat 26918818103, Int.ofNat 79547743943,
    Int.negSucc 35954505832, Int.ofNat 43897610714, Int.negSucc 43143327059, Int.negSucc 74627388041, Int.ofNat 1406272151, Int.negSucc 66150144295, Int.ofNat 34106552395, Int.ofNat 76672357790,
    Int.ofNat 28598948740, Int.ofNat 46808175745, Int.negSucc 39417412883, Int.negSucc 91351801946, Int.negSucc 47918915216, Int.ofNat 28167053350, Int.ofNat 99531881708, Int.ofNat 50369523597,
    Int.negSucc 58251094093, Int.negSucc 82443377928, Int.negSucc 10782119077, Int.ofNat 56251838474, Int.ofNat 44943045935, Int.negSucc 2995831575, Int.negSucc 25853613143, Int.negSucc 18401349995,
    Int.negSucc 4026854267, Int.ofNat 3399425704, Int.ofNat 4305942660, Int.ofNat 2624383094, Int.ofNat 1122353275, Int.ofNat 388253956, Int.ofNat 101369609, Int.ofNat 23976672,
    Int.ofNat 4191708, Int.ofNat 718324, Int.ofNat 86590, Int.ofNat 8897, Int.ofNat 1554, Int.ofNat 1993, Int.ofNat 1454, Int.ofNat 413,
    Int.ofNat 210, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22892522414, Int.negSucc 77175093446, Int.ofNat 44897000669, Int.negSucc 80371405074, Int.ofNat 41363302669, Int.negSucc 84385457452, Int.ofNat 32806939245, Int.negSucc 84356449180,
    Int.ofNat 16363814263, Int.negSucc 73546969475, Int.negSucc 8777156732, Int.negSucc 46054026428, Int.negSucc 37188845736, Int.negSucc 2482838269, Int.negSucc 53940699980, Int.ofNat 43671020116,
    Int.negSucc 39177083906, Int.ofNat 66625433752, Int.ofNat 12443717507, Int.ofNat 45024735109, Int.ofNat 66470929486, Int.negSucc 10417641491, Int.ofNat 57824259110, Int.negSucc 50902164932,
    Int.negSucc 29586071878, Int.negSucc 34647365643, Int.negSucc 88947404095, Int.ofNat 18949042718, Int.negSucc 8508299101, Int.ofNat 48470530965, Int.ofNat 89885855503, Int.ofNat 12011737457,
    Int.ofNat 4788797799, Int.negSucc 60135761636, Int.negSucc 83468520863, Int.negSucc 18955297894, Int.ofNat 44658055323, Int.ofNat 89472900607, Int.ofNat 38508751237, Int.negSucc 56811890420,
    Int.negSucc 80623839633, Int.negSucc 15860399340, Int.ofNat 54865233473, Int.ofNat 50397129269, Int.ofNat 1525306774, Int.negSucc 26196915079, Int.negSucc 21078322309, Int.negSucc 5969222901,
    Int.ofNat 2956769068, Int.ofNat 4669487839, Int.ofNat 3035808230, Int.ofNat 1358060617, Int.ofNat 486639124, Int.ofNat 130908777, Int.ofNat 31829012, Int.ofNat 5694628,
    Int.ofNat 1004502, Int.ofNat 125026, Int.ofNat 12113, Int.ofNat 1068, Int.ofNat 2215, Int.ofNat 1781, Int.ofNat 624, Int.ofNat 336,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24065628353, Int.negSucc 28267677404, Int.negSucc 45342222284, Int.negSucc 31071754033, Int.negSucc 36474475490, Int.negSucc 35775946321, Int.negSucc 20460502526, Int.negSucc 40064537323,
    Int.ofNat 2956869264, Int.negSucc 39602713365, Int.ofNat 30953349985, Int.negSucc 28432976785, Int.ofNat 55392112970, Int.negSucc 2204182282, Int.ofNat 63227198001, Int.ofNat 34718011791,
    Int.ofNat 43040170615, Int.ofNat 62158401196, Int.negSucc 2243241237, Int.ofNat 49722783907, Int.negSucc 46329284291, Int.negSucc 12057428996, Int.negSucc 51966075167, Int.negSucc 73641503650,
    Int.negSucc 7804269362, Int.negSucc 51983886946, Int.ofNat 45793299930, Int.ofNat 45879700135, Int.ofNat 46197803782, Int.ofNat 70732506603, Int.negSucc 19789888902, Int.negSucc 35424474817,
    Int.negSucc 64952255707, Int.negSucc 60252603388, Int.ofNat 13711330086, Int.ofNat 58843660663, Int.ofNat 74012457256, Int.ofNat 18116540971, Int.negSucc 59185529296, Int.negSucc 72613928460,
    Int.negSucc 14111352047, Int.ofNat 53080854947, Int.ofNat 52216839030, Int.ofNat 4418707279, Int.negSucc 26025849357, Int.negSucc 22937286095, Int.negSucc 7615067293, Int.ofNat 2462175527,
    Int.ofNat 4935466082, Int.ofNat 3403323657, Int.ofNat 1586761102, Int.ofNat 587804297, Int.ofNat 162681656, Int.ofNat 40626837, Int.ofNat 7433555, Int.ofNat 1347913,
    Int.ofNat 173008, Int.ofNat 16644, Int.ofNat 537, Int.ofNat 2241, Int.ofNat 2023, Int.ofNat 907, Int.ofNat 517, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6380049793, Int.ofNat 40405611990, Int.negSucc 11001253159, Int.ofNat 44372996758, Int.negSucc 5420242786, Int.ofNat 51020534169, Int.ofNat 4665166100, Int.ofNat 57402648759,
    Int.ofNat 19505034768, Int.ofNat 58634944755, Int.ofNat 37335566968, Int.ofNat 48687231049, Int.ofNat 52320718045, Int.ofNat 23455160564, Int.ofNat 53796300442, Int.negSucc 13775446444,
    Int.ofNat 30590914204, Int.negSucc 47752830952, Int.negSucc 16563996884, Int.negSucc 55033706005, Int.negSucc 60928409547, Int.negSucc 21880909158, Int.negSucc 57267945244, Int.ofNat 32832491789,
    Int.ofNat 8158253726, Int.ofNat 58443819654, Int.ofNat 66423298878, Int.ofNat 18255208815, Int.ofNat 27040533838, Int.negSucc 50539864804, Int.negSucc 56987767913, Int.negSucc 48338658346,
    Int.negSucc 25207169388, Int.ofNat 42447485457, Int.ofNat 62472086280, Int.ofNat 51363854231, Int.negSucc 5443822889, Int.negSucc 61922143369, Int.negSucc 59426517407, Int.negSucc 6318541263,
    Int.ofNat 51309801563, Int.ofNat 50363541944, Int.ofNat 5147913335, Int.negSucc 25630964385, Int.negSucc 23871013592, Int.negSucc 8755050219, Int.ofNat 2015404381, Int.ofNat 5105051370,
    Int.ofNat 3703152870, Int.ofNat 1791452179, Int.ofNat 684501361, Int.ofNat 194596660, Int.ofNat 49874120, Int.ofNat 9326976, Int.ofNat 1736183, Int.ofNat 229133,
    Int.ofNat 22689, Int.ofNat 184, Int.ofNat 2000, Int.ofNat 2095, Int.ofNat 1267, Int.ofNat 764, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20949509384, Int.ofNat 45891271241, Int.ofNat 40354925543, Int.ofNat 47231202444, Int.ofNat 35214010529, Int.ofNat 48884238573, Int.ofNat 25178072429, Int.ofNat 48614431137,
    Int.ofNat 8960124527, Int.ofNat 42926386448, Int.negSucc 13133394048, Int.ofNat 27856304801, Int.negSucc 37019994699, Int.ofNat 1562750556, Int.negSucc 53390998949, Int.negSucc 31082529466,
    Int.negSucc 49849637043, Int.negSucc 54724273740, Int.negSucc 19358794132, Int.negSucc 48090455102, Int.ofNat 27356771354, Int.negSucc 3929780211, Int.ofNat 57782610137, Int.ofNat 46510221917,
    Int.ofNat 38403934651, Int.ofNat 45371420861, Int.negSucc 23265549448, Int.negSucc 16991540175, Int.negSucc 61065963946, Int.negSucc 51041258907, Int.negSucc 14769037289, Int.ofNat 10302995052,
    Int.ofNat 58063619478, Int.ofNat 51803369731, Int.ofNat 22925636242, Int.negSucc 26217028307, Int.negSucc 60729992358, Int.negSucc 42281820657, Int.ofNat 5239456348, Int.ofNat 49211678842,
    Int.ofNat 45142451276, Int.ofNat 3645517373, Int.negSucc 25182658283, Int.negSucc 23850478338, Int.negSucc 9244426830, Int.ofNat 1706281387, Int.ofNat 5187345068, Int.ofNat 3916258743,
    Int.ofNat 1955513718, Int.ofNat 768755837, Int.ofNat 224109239, Int.ofNat 58898530, Int.ofNat 11251622, Int.ofNat 2147480, Int.ofNat 290440, Int.ofNat 30205,
    Int.ofNat 252, Int.ofNat 1457, Int.ofNat 1919, Int.ofNat 1699, Int.ofNat 1083, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9261532776, Int.negSucc 29365981969, Int.ofNat 16765131190, Int.negSucc 32909539701, Int.ofNat 11287070465, Int.negSucc 39245658973, Int.ofNat 1677837493, Int.negSucc 46495344200,
    Int.negSucc 12023917887, Int.negSucc 51152597670, Int.negSucc 28173453969, Int.negSucc 48103930913, Int.negSucc 42180249401, Int.negSucc 32213366930, Int.negSucc 46208580851, Int.negSucc 2325900935,
    Int.negSucc 32202318243, Int.ofNat 33340530175, Int.ofNat 147394150, Int.ofNat 55352960113, Int.ofNat 34367926688, Int.ofNat 42510596628, Int.ofNat 40608957434, Int.negSucc 5760105087,
    Int.ofNat 4634621495, Int.negSucc 52031283679, Int.negSucc 37373809509, Int.negSucc 43136320654, Int.negSucc 23611071109, Int.ofNat 21377798154, Int.ofNat 33089450456, Int.ofNat 54716281222,
    Int.ofNat 29293671058, Int.negSucc 5932139404, Int.negSucc 38990173498, Int.negSucc 52631784575, Int.negSucc 22949360912, Int.ofNat 17431678315, Int.ofNat 45952675000, Int.ofNat 37152266012,
    Int.ofNat 310253953, Int.negSucc 24675004280, Int.negSucc 22907091086, Int.negSucc 9026302388, Int.ofNat 1593986214, Int.ofNat 5193810972, Int.ofNat 4029801753, Int.ofNat 2064862318,
    Int.ofNat 832921968, Int.ofNat 248539084, Int.ofNat 66923012, Int.ofNat 13052684, Int.ofNat 2551770, Int.ofNat 352625, Int.ofNat 38801, Int.ofNat 929,
    Int.ofNat 632, Int.ofNat 1441, Int.ofNat 2190, Int.ofNat 1478, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20563219471, Int.negSucc 31598124281, Int.negSucc 40104765801, Int.negSucc 33169640744, Int.negSucc 36588535959, Int.negSucc 35563579279, Int.negSucc 29349139003, Int.negSucc 37152219802,
    Int.negSucc 16863370469, Int.negSucc 35386066522, Int.ofNat 1598142897, Int.negSucc 27301298496, Int.ofNat 24176231965, Int.negSucc 11173062674, Int.ofNat 44547910544, Int.ofNat 10572367818,
    Int.ofNat 51947397110, Int.ofNat 28840777796, Int.ofNat 36031258087, Int.ofNat 30097289973, Int.negSucc 2531549881, Int.ofNat 7650070285, Int.negSucc 42436664694, Int.negSucc 23075550730,
    Int.negSucc 48799210643, Int.negSucc 27520501504, Int.negSucc 6869942040, Int.ofNat 7646957551, Int.ofNat 43282482421, Int.ofNat 35627003591, Int.ofNat 34199515720, Int.ofNat 2641551895,
    Int.negSucc 27853197145, Int.negSucc 40786403249, Int.negSucc 37466833199, Int.negSucc 3916093812, Int.ofNat 27112579607, Int.ofNat 40693545397, Int.ofNat 27264672167, Int.negSucc 4098169105,
    Int.negSucc 23942985530, Int.negSucc 21120267693, Int.negSucc 8139261682, Int.ofNat 1693545903, Int.ofNat 5132979790, Int.ofNat 4037724783, Int.ofNat 2109847440, Int.ofNat 870804854,
    Int.ofNat 265463499, Int.ofNat 73172105, Int.ofNat 14562817, Int.ofNat 2913983, Int.ofNat 410552, Int.ofNat 47731, Int.ofNat 2250, Int.negSucc 387,
    Int.ofNat 656, Int.ofNat 2714, Int.ofNat 1938, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9291314279, Int.ofNat 18792939137, Int.negSucc 17664084443, Int.ofNat 22234013708, Int.negSucc 14736472834, Int.ofNat 28691240126, Int.negSucc 9403660164, Int.ofNat 36979004495,
    Int.negSucc 1439166454, Int.ofNat 44616693146, Int.ofNat 8507552538, Int.ofNat 47496507585, Int.ofNat 18057848839, Int.ofNat 40539547023, Int.ofNat 22787062295, Int.ofNat 20289296668,
    Int.ofNat 17746787465, Int.negSucc 10499297167, Int.ofNat 1846396908, Int.negSucc 38979445114, Int.negSucc 16747918007, Int.negSucc 45304255935, Int.negSucc 21354270609, Int.negSucc 17996525521,
    Int.negSucc 1697422559, Int.ofNat 25752825092, Int.ofNat 24855542649, Int.ofNat 41955716407, Int.ofNat 20386317932, Int.ofNat 6017243032, Int.negSucc 18659868378, Int.negSucc 37089752981,
    Int.negSucc 31965899797, Int.negSucc 18079640819, Int.ofNat 11935241707, Int.ofNat 31953799663, Int.ofNat 33081550733, Int.ofNat 16587067137, Int.negSucc 8638454580, Int.negSucc 22743692137,
    Int.negSucc 18615272403, Int.negSucc 6708930456, Int.ofNat 1973134273, Int.ofNat 5007411753, Int.ofNat 3940702212, Int.ofNat 2086560094, Int.ofNat 878625958, Int.ofNat 273108638,
    Int.ofNat 76993821, Int.ofNat 15627180, Int.ofNat 3198768, Int.ofNat 458974, Int.ofNat 55985, Int.ofNat 4057, Int.negSucc 1455, Int.negSucc 375,
    Int.ofNat 3235, Int.ofNat 2443, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 20969685430, Int.ofNat 10308363432, Int.ofNat 41551119125, Int.ofNat 11272039214, Int.ofNat 39989915834, Int.ofNat 12849095864, Int.ofNat 36119669691, Int.ofNat 14252757509,
    Int.ofNat 28312622200, Int.ofNat 14201377459, Int.ofNat 15121701815, Int.ofNat 11137193051, Int.negSucc 3408824190, Int.ofNat 4053083521, Int.negSucc 23981135808, Int.negSucc 5973249543,
    Int.negSucc 38987587045, Int.negSucc 14345571495, Int.negSucc 38473525416, Int.negSucc 13878382408, Int.negSucc 17101495455, Int.negSucc 574843411, Int.ofNat 16259204902, Int.ofNat 17735397473,
    Int.ofNat 36697251938, Int.ofNat 21149766410, Int.ofNat 21680491979, Int.negSucc 1802993793, Int.negSucc 17355786984, Int.negSucc 27734870405, Int.negSucc 32500536611, Int.negSucc 16231819936,
    Int.ofNat 850980031, Int.ofNat 22107800282, Int.ofNat 31042135941, Int.ofNat 23529647936, Int.ofNat 6354740272, Int.negSucc 12400116124, Int.negSucc 20867977142, Int.negSucc 15567130234,
    Int.negSucc 4925606068, Int.ofNat 2362709546, Int.ofNat 4813990051, Int.ofNat 3745741700, Int.ofNat 1997335836, Int.ofNat 855628641, Int.ofNat 270652219, Int.ofNat 77970877,
    Int.ofNat 16129487, Int.ofNat 3375983, Int.ofNat 493273, Int.ofNat 62487, Int.ofNat 6004, Int.negSucc 2395, Int.negSucc 1530, Int.ofNat 3707,
    Int.ofNat 2963, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1901179223, Int.ofNat 115145652, Int.ofNat 3434802434, Int.negSucc 2817275342, Int.ofNat 2262123140, Int.negSucc 8587970648, Int.ofNat 130294744, Int.negSucc 16737203739,
    Int.negSucc 3013152192, Int.negSucc 25949198073, Int.negSucc 6783363556, Int.negSucc 33549451640, Int.negSucc 9952224406, Int.negSucc 35494249193, Int.negSucc 10312593960, Int.negSucc 27643002822,
    Int.negSucc 5475671635, Int.negSucc 8855827043, Int.ofNat 4840372621, Int.ofNat 15095752631, Int.ofNat 15868633217, Int.ofNat 30672186229, Int.ofNat 17829741721, Int.ofNat 24048148671,
    Int.ofNat 3630040114, Int.negSucc 3492836357, Int.negSucc 18285362505, Int.negSucc 27052184330, Int.negSucc 23397974421, Int.negSucc 18145617523, Int.ofNat 731105832, Int.ofNat 14756098535,
    Int.ofNat 25364502718, Int.ofNat 25050978341, Int.ofNat 13167707779, Int.negSucc 2262004160, Int.negSucc 14700280352, Int.negSucc 18239092902, Int.negSucc 12200505744, Int.negSucc 3012101195,
    Int.ofNat 2771377798, Int.ofNat 4547285400, Int.ofNat 3465604377, Int.ofNat 1850380343, Int.ofNat 804193525, Int.ofNat 258367238, Int.ofNat 75995147, Int.ofNat 16012993,
    Int.ofNat 3425817, Int.ofNat 510100, Int.ofNat 66336, Int.ofNat 7642, Int.negSucc 3031, Int.negSucc 2636, Int.ofNat 4086, Int.ofNat 3457,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14991976607, Int.negSucc 7639475391, Int.negSucc 30211911747, Int.negSucc 7680178187, Int.negSucc 30611955830, Int.negSucc 7570291066, Int.negSucc 30329211419, Int.negSucc 6902974102,
    Int.negSucc 27990214444, Int.negSucc 5064267574, Int.negSucc 21990316641, Int.negSucc 1396644524, Int.negSucc 11248169740, Int.ofNat 4324024069, Int.ofNat 3498853626, Int.ofNat 11061910486,
    Int.ofNat 18351100631, Int.ofNat 15773494229, Int.ofNat 26284547252, Int.ofNat 13935811315, Int.ofNat 20486353955, Int.ofNat 2782444994, Int.ofNat 1137894553, Int.negSucc 13413488439,
    Int.negSucc 19320790376, Int.negSucc 21666886102, Int.negSucc 21976569335, Int.negSucc 10214934059, Int.negSucc 1195418218, Int.ofNat 13484913603, Int.ofNat 20966128344, Int.ofNat 22218816500,
    Int.ofNat 15917644408, Int.ofNat 3496713875, Int.negSucc 8390985581, Int.negSucc 15217605471, Int.negSucc 14962132751, Int.negSucc 8776090899, Int.negSucc 1187506972, Int.ofNat 3108602352,
    Int.ofNat 4204538715, Int.ofNat 3118014337, Int.ofNat 1658597527, Int.ofNat 729440767, Int.ofNat 237572500, Int.ofNat 71287078, Int.ofNat 15291135, Int.ofNat 3342373,
    Int.ofNat 507811, Int.ofNat 67021, Int.ofNat 8560, Int.negSucc 3240, Int.negSucc 3506, Int.ofNat 4332, Int.ofNat 3880, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1686120935, Int.negSucc 11205589340, Int.ofNat 3781808117, Int.negSucc 9428676044, Int.ofNat 5016711926, Int.negSucc 5750143327, Int.ofNat 7057505317, Int.negSucc 95273162,
    Int.ofNat 9739472568, Int.ofNat 7208073902, Int.ofNat 12552315334, Int.ofNat 14961128764, Int.ofNat 14420772455, Int.ofNat 20757922038, Int.ofNat 13671133249, Int.ofNat 21297628403,
    Int.ofNat 8565341208, Int.ofNat 13953101468, Int.negSucc 1253589170, Int.negSucc 421143699, Int.negSucc 12776859677, Int.negSucc 15191684143, Int.negSucc 19046511930, Int.negSucc 19802035351,
    Int.negSucc 12972357659, Int.negSucc 8171545951, Int.ofNat 4340962329, Int.ofNat 11523953528, Int.ofNat 18877636724, Int.ofNat 19546140772, Int.ofNat 14754821493, Int.ofNat 6141925641,
    Int.negSucc 4098193008, Int.negSucc 11646610600, Int.negSucc 14030154424, Int.negSucc 11308806068, Int.negSucc 5560713340, Int.ofNat 366479058, Int.ofNat 3303628236, Int.ofNat 3790236479,
    Int.ofNat 2724497210, Int.ofNat 1437831225, Int.ofNat 638408929, Int.ofNat 210402269, Int.ofNat 64355334, Int.ofNat 14044985, Int.ofNat 3134846, Int.ofNat 486659,
    Int.ofNat 64539, Int.ofNat 8515, Int.negSucc 2978, Int.negSucc 3984, Int.ofNat 4418, Int.ofNat 4191, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7104142364, Int.ofNat 13808736398, Int.ofNat 14643609755, Int.ofNat 13802168501, Int.ofNat 15800497935, Int.ofNat 13587028118, Int.ofNat 17202207974, Int.ofNat 12751259432,
    Int.ofNat 17990994207, Int.ofNat 10696551137, Int.ofNat 16961242694, Int.ofNat 6776863113, Int.ofNat 12857667677, Int.ofNat 658230240, Int.ofNat 5102352513, Int.negSucc 7061459599,
    Int.negSucc 5130399535, Int.negSucc 14202816356, Int.negSucc 14149669373, Int.negSucc 17037899612, Int.negSucc 16597305791, Int.negSucc 12024943102, Int.negSucc 8955806390, Int.ofNat 583672130,
    Int.ofNat 5630314204, Int.ofNat 13818202307, Int.ofNat 16370629793, Int.ofNat 16919427092, Int.ofNat 12902051784, Int.ofNat 5845892879, Int.negSucc 2026185479, Int.negSucc 8771283733,
    Int.negSucc 12194250902, Int.negSucc 11550693035, Int.negSucc 7647117855, Int.negSucc 2787239991, Int.ofNat 1530218031, Int.ofNat 3318402686, Int.ofNat 3318499972, Int.ofNat 2308711481,
    Int.ofNat 1204822154, Int.ofNat 538987811, Int.ofNat 179449866, Int.ofNat 55906904, Int.ofNat 12408201, Int.ofNat 2825948, Int.ofNat 448750, Int.ofNat 59370,
    Int.ofNat 7512, Int.negSucc 2294, Int.negSucc 3980, Int.ofNat 4333, Int.ofNat 4355, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1822403241, Int.ofNat 10896737639, Int.ofNat 3175069730, Int.ofNat 10109065249, Int.ofNat 1735307051, Int.ofNat 8358597814, Int.negSucc 732619422, Int.ofNat 5379640854,
    Int.negSucc 4208259376, Int.ofNat 1010067208, Int.negSucc 8408316219, Int.negSucc 4491162490, Int.negSucc 12555721509, Int.negSucc 10077335210, Int.negSucc 15229383014, Int.negSucc 13754032225,
    Int.negSucc 14560549554, Int.negSucc 13068695023, Int.negSucc 9095576484, Int.negSucc 6599446216, Int.ofNat 664783708, Int.ofNat 3973649454, Int.ofNat 10944418418, Int.ofNat 13016982563,
    Int.ofNat 15532978153, Int.ofNat 13739474664, Int.ofNat 10191451183, Int.ofNat 4500669607, Int.negSucc 1855117245, Int.negSucc 7205781142, Int.negSucc 10416901917, Int.negSucc 10660173883,
    Int.negSucc 8384282231, Int.negSucc 4344658820, Int.negSucc 616573974, Int.ofNat 2257138630, Int.ofNat 3151472493, Int.ofNat 2812418493, Int.ofNat 1894311744, Int.ofNat 975217718,
    Int.ofNat 438823339, Int.ofNat 147366401, Int.ofNat 46729548, Int.ofNat 10543388, Int.ofNat 2447930, Int.ofNat 397775, Int.ofNat 52339, Int.ofNat 5810,
    Int.negSucc 1316, Int.negSucc 3495, Int.ofNat 4089, Int.ofNat 4355, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2898138496, Int.negSucc 11457798974, Int.negSucc 6184287792, Int.negSucc 11984201957, Int.negSucc 7292447426, Int.negSucc 12877876549, Int.negSucc 8922313757, Int.negSucc 13788863107,
    Int.negSucc 10654661336, Int.negSucc 14141041791, Int.negSucc 11775175048, Int.negSucc 13156501219, Int.negSucc 11307805307, Int.negSucc 10037189022, Int.negSucc 8300404124, Int.negSucc 4393355485,
    Int.negSucc 2454570381, Int.ofNat 3120496843, Int.ofNat 5067328471, Int.ofNat 10310402548, Int.ofNat 11291448233, Int.ofNat 13800996809, Int.ofNat 12479598021, Int.ofNat 10880931433,
    Int.ofNat 6873962246, Int.ofNat 2279727239, Int.negSucc 2584974792, Int.negSucc 6702184308, Int.negSucc 9111572294, Int.negSucc 9597925645, Int.negSucc 7921569244, Int.negSucc 5156599484,
    Int.negSucc 1680413585, Int.ofNat 885537950, Int.ofNat 2569688977, Int.ofNat 2833062154, Int.ofNat 2300612451, Int.ofNat 1502617265, Int.ofNat 761945588, Int.ofNat 344398381,
    Int.ofNat 116499068, Int.ofNat 37573329, Int.ofNat 8615701, Int.ofNat 2037128, Int.ofNat 338517, Int.ofNat 44404, Int.ofNat 3830, Int.negSucc 220,
    Int.negSucc 2620, Int.ofNat 3711, Int.ofNat 4191, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6401503350, Int.negSucc 9100792751, Int.negSucc 12650207423, Int.negSucc 9204068165, Int.negSucc 12118752647, Int.negSucc 9241008991, Int.negSucc 11000953873, Int.negSucc 8879711278,
    Int.negSucc 8999415275, Int.negSucc 7671929592, Int.negSucc 5832665909, Int.negSucc 5190203863, Int.negSucc 1428481945, Int.negSucc 1296280698, Int.ofNat 3808090394, Int.ofNat 3501803614,
    Int.ofNat 8766262596, Int.ofNat 7815007236, Int.ofNat 11695780285, Int.ofNat 9640622196, Int.ofNat 10871672569, Int.ofNat 7428213108, Int.ofNat 5868875985, Int.ofNat 1616303474,
    Int.negSucc 1300846134, Int.negSucc 4681647075, Int.negSucc 6638128925, Int.negSucc 7368730611, Int.negSucc 6943980449, Int.negSucc 4953369525, Int.negSucc 2969108049, Int.negSucc 374503417,
    Int.ofNat 1056593011, Int.ofNat 2104252105, Int.ofNat 2067530544, Int.ofNat 1654464029, Int.ofNat 1062102189, Int.ofNat 545514902, Int.ofNat 249023043, Int.ofNat 86020695,
    Int.ofNat 28331562, Int.ofNat 6639133, Int.ofNat 1608438, Int.ofNat 273371, Int.ofNat 39268, Int.negSucc 1056, Int.ofNat 3504, Int.negSucc 4476,
    Int.ofNat 3239, Int.ofNat 3880, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r2_e0_M : List (List Int) := c2_LL_6_r2_e0_p0 ++ c2_LL_6_r2_e0_p1 ++ c2_LL_6_r2_e0_p2 ++ c2_LL_6_r2_e0_p3 ++ c2_LL_6_r2_e0_p4 ++ c2_LL_6_r2_e0_p5 ++ c2_LL_6_r2_e0_p6
private def c2_LL_6_r2_e0 : List (List Int) × Nat := (c2_LL_6_r2_e0_M, 108939694843817747)
private def c2_LL_6_r2 : List (List (List Int) × Nat) := [c2_LL_6_r2_e0]

private def c2_LL_6_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 171641059843223615, Int.ofNat 120809092332292736, Int.ofNat 365035163415837390, Int.negSucc 736354347846476672, Int.ofNat 747726932777815605, Int.negSucc 456172392374273145, Int.ofNat 107268563538506240, Int.ofNat 98555939829582342,
    Int.negSucc 128758460336525958, Int.ofNat 68903338786987832, Int.negSucc 9199679043990564, Int.negSucc 15755150365895739, Int.ofNat 15291521940937120, Int.negSucc 7852195211950501, Int.ofNat 2689634661973681, Int.negSucc 643775261508133,
    Int.ofNat 108063397027178, Int.negSucc 11347251477902, Int.ofNat 176554494433, Int.negSucc 87198512604, Int.ofNat 35555486389, Int.ofNat 40752296332, Int.ofNat 14056791168, Int.negSucc 5038955129,
    Int.negSucc 16339209892, Int.ofNat 2906177697, Int.ofNat 131582194, Int.ofNat 5194074328, Int.ofNat 12322798155, Int.negSucc 6866454622, Int.ofNat 5590493119, Int.negSucc 436147706,
    Int.negSucc 18086109787, Int.ofNat 7046400665, Int.negSucc 2846214533, Int.negSucc 10635092862, Int.ofNat 26569339140, Int.ofNat 4492633280, Int.negSucc 24864032034, Int.ofNat 15103943629,
    Int.ofNat 8667651248, Int.negSucc 36890966376, Int.ofNat 1922615184, Int.ofNat 47031967633, Int.negSucc 2543579738, Int.negSucc 43466328681, Int.negSucc 1089031241, Int.ofNat 33177856556,
    Int.ofNat 4442673797, Int.negSucc 22699170232, Int.negSucc 6698291582, Int.ofNat 14170376288, Int.ofNat 8250140858, Int.negSucc 6927996298, Int.negSucc 8496006397, Int.ofNat 379000797,
    Int.ofNat 5844674548, Int.ofNat 3767858964, Int.negSucc 606173923, Int.negSucc 2572385288, Int.negSucc 1914117497, Int.negSucc 509240372, Int.ofNat 345596572, Int.ofNat 509900971,
    Int.ofNat 348884992, Int.ofNat 160269552, Int.ofNat 48817253, Int.ofNat 5144500, Int.negSucc 5053938, Int.negSucc 4365929, Int.negSucc 2257253, Int.negSucc 904626,
    Int.negSucc 308692, Int.negSucc 91302, Int.negSucc 24188, Int.negSucc 5717, Int.negSucc 1230, Int.negSucc 238, Int.negSucc 42, Int.negSucc 6
],
  [
    Int.negSucc 330640101433773256, Int.ofNat 924651431261522147, Int.negSucc 1451345021566109772, Int.ofNat 1711592359326370591, Int.negSucc 1411682081732343330, Int.ofNat 725228181368609991, Int.negSucc 74180838261674439, Int.negSucc 250187053663305940,
    Int.ofNat 253244717837399539, Int.negSucc 118101303041206615, Int.ofNat 5525226700110647, Int.ofNat 35012117989536839, Int.negSucc 29655070941577840, Int.ofNat 14252521789505974, Int.negSucc 4596831025435183, Int.ofNat 1023087839616319,
    Int.negSucc 154612741822689, Int.ofNat 12638513819726, Int.ofNat 686714314662, Int.ofNat 131068364354, Int.negSucc 54586283621, Int.negSucc 102126234828, Int.negSucc 45661528444, Int.ofNat 14497469106,
    Int.ofNat 2466476061, Int.ofNat 23051186873, Int.negSucc 3962168880, Int.negSucc 3033680256, Int.ofNat 25291250089, Int.negSucc 14560402448, Int.ofNat 12806601895, Int.ofNat 3515179394,
    Int.negSucc 40902786117, Int.ofNat 15437830649, Int.negSucc 2459593404, Int.negSucc 26724855285, Int.ofNat 53335985203, Int.ofNat 13826343648, Int.negSucc 51134503474, Int.ofNat 27511853414,
    Int.ofNat 17807098281, Int.negSucc 72430187938, Int.ofNat 4389828491, Int.ofNat 93391288226, Int.negSucc 5971006433, Int.negSucc 86753029998, Int.negSucc 1244783461, Int.ofNat 66342566106,
    Int.ofNat 8099207041, Int.negSucc 45314979428, Int.negSucc 12985291059, Int.ofNat 28322304488, Int.ofNat 16395272068, Int.negSucc 14006229417, Int.negSucc 16976500623, Int.ofNat 931006375,
    Int.ofNat 11704078477, Int.ofNat 7473651060, Int.negSucc 1254869519, Int.negSucc 5164738045, Int.negSucc 3807825404, Int.negSucc 999095005, Int.ofNat 697339958, Int.ofNat 1021287918,
    Int.ofNat 694438108, Int.ofNat 318266797, Int.ofNat 96623815, Int.ofNat 9732733, Int.negSucc 10079616, Int.negSucc 8759338, Int.negSucc 4469909, Int.negSucc 1802743,
    Int.negSucc 609461, Int.negSucc 181323, Int.negSucc 47630, Int.negSucc 11323, Int.negSucc 2416, Int.negSucc 470, Int.negSucc 82, Int.negSucc 13
],
  [
    Int.ofNat 1434835545127300567, Int.negSucc 2755146018937110289, Int.ofNat 2374174695075292635, Int.negSucc 1701394582045094526, Int.ofNat 862180798840649148, Int.negSucc 121160939664554988, Int.negSucc 295510728668244658, Int.ofNat 358098331080337879,
    Int.negSucc 217082332756878458, Int.ofNat 56189283700681380, Int.ofNat 29155023948744277, Int.negSucc 42359664118448965, Int.ofNat 25805951989544891, Int.negSucc 9910524701576987, Int.ofNat 2459575909614216, Int.negSucc 351045249875066,
    Int.ofNat 10767127076004, Int.ofNat 8268591005382, Int.negSucc 2287724168984, Int.negSucc 237586666287, Int.ofNat 34996431968, Int.ofNat 84402064130, Int.ofNat 42878578281, Int.negSucc 3249735862,
    Int.negSucc 32627704372, Int.ofNat 3980400432, Int.negSucc 1919355899, Int.ofNat 11652015545, Int.ofNat 24683725365, Int.negSucc 14129622564, Int.ofNat 11957337902, Int.negSucc 2809894451,
    Int.negSucc 35894713145, Int.ofNat 15499061782, Int.negSucc 7132499208, Int.negSucc 19762755728, Int.ofNat 54551093437, Int.ofNat 6118395345, Int.negSucc 49566264098, Int.ofNat 32023780514,
    Int.ofNat 14937945930, Int.negSucc 74107407568, Int.ofNat 7745160947, Int.ofNat 93789765964, Int.negSucc 9161978653, Int.negSucc 86787249609, Int.ofNat 1145911902, Int.ofNat 66517938026,
    Int.ofNat 6561159314, Int.negSucc 45804198942, Int.negSucc 11925873669, Int.ofNat 28906718487, Int.ofNat 15683737051, Int.negSucc 14483374689, Int.negSucc 16709411360, Int.ofNat 1279452437,
    Int.ofNat 11801984329, Int.ofNat 7307363560, Int.negSucc 1429525254, Int.negSucc 5186974383, Int.negSucc 3758151724, Int.negSucc 944859391, Int.ofNat 723491261, Int.ofNat 1019605426,
    Int.ofNat 686726555, Int.ofNat 311377671, Int.ofNat 92985749, Int.ofNat 8711919, Int.negSucc 10372042, Int.negSucc 8650322, Int.negSucc 4414640, Int.negSucc 1755396,
    Int.negSucc 594937, Int.negSucc 175006, Int.negSucc 46095, Int.negSucc 10841, Int.negSucc 2320, Int.negSucc 446, Int.negSucc 78, Int.negSucc 12
],
  [
    Int.negSucc 1397436524412296378, Int.ofNat 2434926449325292408, Int.negSucc 1514822234471703981, Int.ofNat 428284349443868285, Int.ofNat 406766216768043386, Int.negSucc 760570580220717595, Int.ofNat 675496652856029134, Int.negSucc 377561335408179333,
    Int.ofNat 99594237153854894, Int.ofNat 45595209733961915, Int.negSucc 71593839682353862, Int.ofNat 44948098114594492, Int.negSucc 16765694195030495, Int.ofNat 3071030817967189, Int.ofNat 371322271405516, Int.negSucc 403179190032522,
    Int.ofNat 118118270320747, Int.negSucc 20628377419989, Int.ofNat 1909851193903, Int.ofNat 561003363478, Int.ofNat 29826566753, Int.negSucc 103897685393, Int.negSucc 72379042571, Int.negSucc 2179350853,
    Int.ofNat 3319527687, Int.ofNat 28568143652, Int.negSucc 894462231, Int.negSucc 1341649227, Int.ofNat 22490802666, Int.negSucc 15480211967, Int.ofNat 13162223045, Int.ofNat 821934784,
    Int.negSucc 39463827901, Int.ofNat 16646316918, Int.negSucc 4130860101, Int.negSucc 22945120197, Int.ofNat 54080332638, Int.ofNat 8251266956, Int.negSucc 49251141456, Int.ofNat 30657822469,
    Int.ofNat 12244615743, Int.negSucc 72631014462, Int.ofNat 12482553165, Int.ofNat 92485889649, Int.negSucc 14208256499, Int.negSucc 86211245048, Int.ofNat 5429406564, Int.ofNat 66525995283,
    Int.ofNat 3403261762, Int.negSucc 46040980111, Int.negSucc 9973345509, Int.ofNat 29380433327, Int.ofNat 14708542127, Int.negSucc 15212421764, Int.negSucc 16383389438, Int.ofNat 1964722571,
    Int.ofNat 11914367054, Int.ofNat 7005610188, Int.negSucc 1683950969, Int.negSucc 5240938973, Int.negSucc 3665802926, Int.negSucc 852307687, Int.ofNat 760096591, Int.ofNat 1019733734,
    Int.ofNat 672283360, Int.ofNat 300024807, Int.ofNat 87515040, Int.ofNat 6681855, Int.negSucc 10581431, Int.negSucc 8581857, Int.negSucc 4274278, Int.negSucc 1695202,
    Int.negSucc 566058, Int.negSucc 166366, Int.negSucc 43257, Int.negSucc 10165, Int.negSucc 2147, Int.negSucc 413, Int.negSucc 71, Int.negSucc 11
],
  [
    Int.negSucc 28179349948242328, Int.ofNat 359285825231366048, Int.negSucc 1048756573335953520, Int.ofNat 1640033397412189774, Int.negSucc 1750064018729188564, Int.ofNat 1348083865293382435, Int.negSucc 709972178120107246, Int.ofNat 167589574697021164,
    Int.ofNat 110407789575279749, Int.negSucc 156231112478844071, Int.ofNat 96160350901548782, Int.negSucc 32662597880770792, Int.ofNat 1661647762194442, Int.ofNat 4748019330408981, Int.negSucc 2818388857247692, Int.ofNat 844446793981955,
    Int.negSucc 143869066859270, Int.ofNat 13424392377311, Int.ofNat 725324810785, Int.negSucc 941067871075, Int.negSucc 166297191659, Int.ofNat 67081119886, Int.ofNat 84106162324, Int.ofNat 23309170984,
    Int.negSucc 28054917900, Int.negSucc 982460795, Int.negSucc 9293507024, Int.ofNat 14409767511, Int.ofNat 24543605321, Int.negSucc 14935354629, Int.ofNat 14152660590, Int.negSucc 8450722576,
    Int.negSucc 34783468712, Int.ofNat 19444941729, Int.negSucc 11156160922, Int.negSucc 15127394713, Int.ofNat 57991932105, Int.negSucc 2291480771, Int.negSucc 48409320662, Int.ofNat 36839022711,
    Int.ofNat 7518265074, Int.negSucc 74058801417, Int.ofNat 19375407463, Int.ofNat 91819109233, Int.negSucc 21273945732, Int.negSucc 85354400273, Int.ofNat 11085942507, Int.ofNat 66277289024,
    Int.negSucc 463521209, Int.negSucc 46547452586, Int.negSucc 7409887795, Int.ofNat 30325788889, Int.ofNat 13105822500, Int.negSucc 16234934695, Int.negSucc 15738237278, Int.ofNat 2822143907,
    Int.ofNat 12059400423, Int.ofNat 6589004754, Int.negSucc 2060453021, Int.negSucc 5284604545, Int.negSucc 3536896867, Int.negSucc 727954232, Int.ofNat 813196410, Int.ofNat 1015000600,
    Int.ofNat 652833436, Int.ofNat 284499444, Int.ofNat 79730321, Int.ofNat 4363639, Int.negSucc 11023420, Int.negSucc 8375831, Int.negSucc 4118250, Int.negSucc 1600223,
    Int.negSucc 531455, Int.negSucc 153798, Int.negSucc 39808, Int.negSucc 9222, Int.negSucc 1938, Int.negSucc 367, Int.negSucc 63, Int.negSucc 10
],
  [
    Int.ofNat 1512021922451263130, Int.negSucc 3081393133334750705, Int.ofNat 3103335864510177363, Int.negSucc 2800930404842309508, Int.ofNat 2059646654357078985, Int.negSucc 1082231370134379402, Int.ofNat 233882608415103418, Int.ofNat 234389564842649739,
    Int.negSucc 324494678377683774, Int.ofNat 212058567353368218, Int.negSucc 76944331659995213, Int.ofNat 2265829629450414, Int.ofNat 15986855987540307, Int.negSucc 10674140149737137, Int.ofNat 3758838274114958, Int.negSucc 740925170571373,
    Int.ofNat 60878815331138, Int.ofNat 3072004743175, Int.negSucc 2739227767811, Int.ofNat 831949870028, Int.ofNat 416667333235, Int.negSucc 36690762516, Int.negSucc 114307675497, Int.negSucc 46538616857,
    Int.negSucc 3751724195, Int.ofNat 36946167860, Int.ofNat 7138979500, Int.ofNat 3898972567, Int.ofNat 16380824988, Int.negSucc 17109372417, Int.ofNat 13134482149, Int.negSucc 4825390264,
    Int.negSucc 35227350902, Int.ofNat 18421724079, Int.negSucc 7520273577, Int.negSucc 14375828338, Int.ofNat 54155392414, Int.negSucc 3302889684, Int.negSucc 44080042037, Int.ofNat 36166412146,
    Int.ofNat 637626737, Int.negSucc 71222020936, Int.ofNat 28462386683, Int.ofNat 88488444397, Int.negSucc 30352239805, Int.negSucc 83175766221, Int.ofNat 18611830898, Int.ofNat 65451759004,
    Int.negSucc 6014925606, Int.negSucc 46552523354, Int.negSucc 3785150698, Int.ofNat 30940624235, Int.ofNat 11094354214, Int.negSucc 17355279909, Int.negSucc 14953828675, Int.ofNat 3978098400,
    Int.ofNat 12173309522, Int.ofNat 6008251393, Int.negSucc 2498905010, Int.negSucc 5335612595, Int.negSucc 3361049213, Int.negSucc 567536364, Int.ofNat 871340750, Int.ofNat 1008823619,
    Int.ofNat 626615172, Int.ofNat 264825308, Int.ofNat 70658879, Int.ofNat 1329215, Int.negSucc 11315712, Int.negSucc 8173157, Int.negSucc 3889935, Int.negSucc 1493327,
    Int.negSucc 486627, Int.negSucc 139576, Int.negSucc 35554, Int.negSucc 8163, Int.negSucc 1689, Int.negSucc 317, Int.negSucc 53, Int.negSucc 8
],
  [
    Int.negSucc 1758621615343293753, Int.ofNat 3374163905218909184, Int.negSucc 2904405128569275689, Int.ofNat 2080562285998935769, Int.negSucc 1043858053345434507, Int.ofNat 102882904442122352, Int.ofNat 458015655999666976, Int.negSucc 571379013792459645,
    Int.ofNat 396315699298907814, Int.negSucc 162410051844368322, Int.ofNat 12705754624261434, Int.ofNat 34937035737750567, Int.negSucc 28208233007175192, Int.ofNat 11815635210507269, Int.negSucc 2785292555263312, Int.ofNat 237912949084963,
    Int.ofNat 36552628572423, Int.negSucc 7212759408413, Int.ofNat 2233475440054, Int.negSucc 356198346102, Int.negSucc 662507799260, Int.negSucc 116061040629, Int.ofNat 117380114670, Int.ofNat 81879413819,
    Int.negSucc 3148923810, Int.negSucc 4495346811, Int.negSucc 23177198251, Int.ofNat 14982568308, Int.ofNat 23007674558, Int.negSucc 15052776637, Int.ofNat 17285661121, Int.negSucc 16899506761,
    Int.negSucc 32045893243, Int.ofNat 24855122062, Int.negSucc 16605051088, Int.negSucc 7196735857, Int.ofNat 60832021599, Int.negSucc 15294523184, Int.negSucc 44259174780, Int.ofNat 42512196364,
    Int.negSucc 5300347691, Int.negSucc 70528283069, Int.ofNat 38059776895, Int.ofNat 84773861031, Int.negSucc 40618730431, Int.negSucc 79704010458, Int.ofNat 27178740330, Int.ofNat 63470484234,
    Int.negSucc 12097415485, Int.negSucc 46188163431, Int.ofNat 313489592, Int.ofNat 31722934460, Int.ofNat 8461210497, Int.negSucc 18673610072, Int.negSucc 13738696084, Int.ofNat 5284327029,
    Int.ofNat 12219770464, Int.ofNat 5298769732, Int.negSucc 3033154357, Int.negSucc 5352680022, Int.negSucc 3137010440, Int.negSucc 382485889, Int.ofNat 938839742, Int.ofNat 994967185,
    Int.ofNat 594509541, Int.ofNat 241928988, Int.ofNat 59898845, Int.negSucc 1688329, Int.negSucc 11689618, Int.negSucc 7838586, Int.negSucc 3639652, Int.negSucc 1362940,
    Int.negSucc 437805, Int.negSucc 123309, Int.negSucc 30994, Int.negSucc 7000, Int.negSucc 1427, Int.negSucc 263, Int.negSucc 43, Int.negSucc 6
],
  [
    Int.ofNat 832429201465825842, Int.negSucc 1489236420070506718, Int.ofNat 992304209458474971, Int.negSucc 291768398110890582, Int.negSucc 388799194043168444, Int.ofNat 804981547046442304, Int.negSucc 842996840326997041, Int.ofNat 592585461321207277,
    Int.negSucc 263720245141372691, Int.ofNat 29896592735362424, Int.ofNat 60736130835208236, Int.negSucc 57576818791790428, Int.ofNat 28055929856288835, Int.negSucc 7814947390629135, Int.ofNat 774942264038215, Int.ofNat 196347237773277,
    Int.negSucc 40786083737770, Int.negSucc 5391210784180, Int.negSucc 2078727955769, Int.negSucc 155461879734, Int.ofNat 823197871242, Int.ofNat 305275939075, Int.negSucc 86391093126, Int.negSucc 122564488569,
    Int.negSucc 39936226017, Int.ofNat 36593649625, Int.ofNat 21182540906, Int.ofNat 16669189978, Int.ofNat 7406727375, Int.negSucc 18820897493, Int.ofNat 11208442209, Int.negSucc 13756225846,
    Int.negSucc 25925212023, Int.ofNat 19645307515, Int.negSucc 12528830914, Int.ofNat 229574884, Int.ofNat 50971059680, Int.negSucc 20802012473, Int.negSucc 33426918337, Int.ofNat 42072276050,
    Int.negSucc 17064687705, Int.negSucc 64634980456, Int.ofNat 50872228442, Int.ofNat 77254435453, Int.negSucc 52780226535, Int.negSucc 73927520967, Int.ofNat 37230588807, Int.ofNat 60313029395,
    Int.negSucc 19706607644, Int.negSucc 44956803629, Int.ofNat 5598477425, Int.ofNat 31828813291, Int.ofNat 5239746443, Int.negSucc 19814568262, Int.negSucc 12267461110, Int.ofNat 6792602889,
    Int.ofNat 12159755747, Int.ofNat 4395691119, Int.negSucc 3594058919, Int.negSucc 5338309480, Int.negSucc 2863207909, Int.negSucc 167750425, Int.ofNat 1002916957, Int.ofNat 975059990,
    Int.ofNat 556075620, Int.ofNat 215609610, Int.ofNat 48682694, Int.negSucc 4992213, Int.negSucc 11841591, Int.negSucc 7463258, Int.negSucc 3339263, Int.negSucc 1223199,
    Int.negSucc 384548, Int.negSucc 106339, Int.negSucc 26262, Int.negSucc 5819, Int.negSucc 1166, Int.negSucc 210, Int.negSucc 34, Int.negSucc 5
]
]

private def c2_LL_6_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 222089101593853850, Int.negSucc 534235845244189443, Int.ofNat 762494566270957709, Int.negSucc 1010630338030463631, Int.ofNat 1125988458423461924, Int.negSucc 1009172537447723624, Int.ofNat 689815391912635735, Int.negSucc 311615913416560185,
    Int.ofNat 28457998694308954, Int.ofNat 95040954378016975, Int.negSucc 96279893301604851, Int.ofNat 52414998160033379, Int.negSucc 16736642828167566, Int.ofNat 1946196414595762, Int.ofNat 641585291963985, Int.negSucc 193799516794967,
    Int.negSucc 39253480541576, Int.ofNat 9371813800952, Int.ofNat 5804575436185, Int.ofNat 1090976057319, Int.negSucc 824708883376, Int.negSucc 618850225330, Int.negSucc 21128338105, Int.ofNat 147861535291,
    Int.ofNat 68093548944, Int.ofNat 11409521951, Int.negSucc 39605609717, Int.ofNat 6683382593, Int.ofNat 16478292726, Int.negSucc 13279056681, Int.ofNat 20254491813, Int.negSucc 25508252007,
    Int.negSucc 26473488027, Int.ofNat 29218667707, Int.negSucc 20878409946, Int.ofNat 3774560581, Int.ofNat 58217975570, Int.negSucc 30245124884, Int.negSucc 34069458851, Int.ofNat 44957408883,
    Int.negSucc 23069544478, Int.negSucc 58571519837, Int.ofNat 61164841036, Int.ofNat 67575028661, Int.negSucc 64369039356, Int.negSucc 65417280678, Int.ofNat 47468610167, Int.ofNat 54739461701,
    Int.negSucc 27373481417, Int.negSucc 42386021811, Int.ofNat 11006669964, Int.ofNat 31577270043, Int.ofNat 1524861055, Int.negSucc 20951249896, Int.negSucc 10264933005, Int.ofNat 8382732860,
    Int.ofNat 11892197799, Int.ofNat 3362292437, Int.negSucc 4198849647, Int.negSucc 5259686057, Int.negSucc 2531261026, Int.ofNat 58847021, Int.ofNat 1065807869, Int.ofNat 944661263,
    Int.ofNat 511286687, Int.ofNat 187572426, Int.ofNat 36679558, Int.negSucc 7936103, Int.negSucc 11906675, Int.negSucc 6979377, Int.negSucc 3014628, Int.negSucc 1074661,
    Int.negSucc 329704, Int.negSucc 89417, Int.negSucc 21559, Int.negSucc 4696, Int.negSucc 916, Int.negSucc 162, Int.negSucc 25, Int.negSucc 3
],
  [
    Int.negSucc 624418449554661265, Int.ofNat 1248685437302781674, Int.negSucc 1225966637041143862, Int.ofNat 1127699095372734629, Int.negSucc 910240736764900533, Int.ofNat 586888293676206825, Int.negSucc 240857725918455667, Int.negSucc 20971491604862886,
    Int.ofNat 139609780292741834, Int.negSucc 135988054831882727, Int.ofNat 78874371248597574, Int.negSucc 27799504087944225, Int.ofNat 3613674068783643, Int.ofNat 1494347368950082, Int.negSucc 594235269767804, Int.negSucc 106734898960523,
    Int.ofNat 73651980627388, Int.ofNat 15539900623621, Int.negSucc 8044997188901, Int.negSucc 3826425962840, Int.ofNat 354198473808, Int.ofNat 892574224786, Int.ofNat 249088417819, Int.negSucc 141515036732,
    Int.negSucc 122558669226, Int.negSucc 3414412193, Int.ofNat 31377028830, Int.ofNat 40601717945, Int.negSucc 85407874, Int.negSucc 18636131903, Int.ofNat 5583787249, Int.negSucc 25900827180,
    Int.negSucc 9842883563, Int.ofNat 19243397912, Int.negSucc 18416982642, Int.ofNat 20483044538, Int.ofNat 41574919783, Int.negSucc 41985864230, Int.negSucc 15877988607, Int.ofNat 44682771561,
    Int.negSucc 38595588357, Int.negSucc 48159281090, Int.ofNat 75068484110, Int.ofNat 53715601465, Int.negSucc 76848611306, Int.negSucc 53845278797, Int.ofNat 57959283831, Int.ofNat 47444009312,
    Int.negSucc 35800299000, Int.negSucc 38610947843, Int.ofNat 17432963617, Int.ofNat 30259013667, Int.negSucc 2874230438, Int.negSucc 21520916964, Int.negSucc 7895874712, Int.ofNat 9984696666,
    Int.ofNat 11423659940, Int.ofNat 2133180430, Int.negSucc 4773222424, Int.negSucc 5102601689, Int.negSucc 2154121456, Int.ofNat 301906323, Int.ofNat 1115129325, Int.ofNat 903592283,
    Int.ofNat 461634384, Int.ofNat 157415068, Int.ofNat 25187016, Int.negSucc 10691033, Int.negSucc 11715942, Int.negSucc 6423303, Int.negSucc 2670247, Int.negSucc 921442,
    Int.negSucc 276423, Int.negSucc 72792, Int.negSucc 17242, Int.negSucc 3638, Int.negSucc 698, Int.negSucc 119, Int.negSucc 18, Int.negSucc 2
],
  [
    Int.ofNat 424994685343026037, Int.negSucc 815240540352941109, Int.ofNat 708452978368381662, Int.negSucc 529525748904101245, Int.ofNat 297954147923669512, Int.negSucc 62955555499755079, Int.negSucc 111607303261331146, Int.ofNat 184108655164322486,
    Int.negSucc 162817971453325356, Int.ofNat 96423453677168879, Int.negSucc 36067752323644204, Int.ofNat 4837299957634601, Int.ofNat 2677021488577605, Int.negSucc 1242444233029117, Int.negSucc 202865331290078, Int.ofNat 236816026366366,
    Int.ofNat 11617661969071, Int.negSucc 41063026213825, Int.negSucc 2208551445684, Int.ofNat 6740201529381, Int.ofNat 1405351408944, Int.negSucc 988340736899, Int.negSucc 582694680453, Int.ofNat 32380880796,
    Int.ofNat 168459415154, Int.ofNat 82836098568, Int.negSucc 34143238953, Int.negSucc 14361628704, Int.negSucc 2176556789, Int.negSucc 10597431069, Int.ofNat 20604102772, Int.negSucc 28891475416,
    Int.negSucc 16476732458, Int.ofNat 28209200212, Int.negSucc 19864148913, Int.ofNat 16480911582, Int.ofNat 43646701969, Int.negSucc 42048871095, Int.negSucc 14957754520, Int.ofNat 38496231401,
    Int.negSucc 42866719516, Int.negSucc 32942794246, Int.ofNat 82248934536, Int.ofNat 35348557606, Int.negSucc 85904176585, Int.negSucc 38145245113, Int.ofNat 67044047268, Int.ofNat 36512939882,
    Int.negSucc 43372039148, Int.negSucc 32385067681, Int.ofNat 23301036934, Int.ofNat 27863842160, Int.negSucc 7389987945, Int.negSucc 21749523857, Int.negSucc 4999593188, Int.ofNat 11523280214,
    Int.ofNat 10598682082, Int.ofNat 807151269, Int.negSucc 5307818395, Int.negSucc 4853628933, Int.negSucc 1719100618, Int.ofNat 537911421, Int.ofNat 1150652908, Int.ofNat 850786150,
    Int.ofNat 406331142, Int.ofNat 127509682, Int.ofNat 13968861, Int.negSucc 12821362, Int.negSucc 11306230, Int.negSucc 5806271, Int.negSucc 2307193, Int.negSucc 774549,
    Int.negSucc 224173, Int.negSucc 57912, Int.negSucc 13220, Int.negSucc 2744, Int.negSucc 504, Int.negSucc 84, Int.negSucc 12, Int.negSucc 1
],
  [
    Int.negSucc 90585185648716535, Int.ofNat 155751913462588148, Int.negSucc 84439063890136740, Int.negSucc 16632137980923429, Int.ofNat 119240002203788227, Int.negSucc 189351063524451385, Int.ofNat 203036308431560467, Int.negSucc 162349960246082172,
    Int.ofNat 95302035168520094, Int.negSucc 36440649900663676, Int.ofNat 4468301774300024, Int.ofNat 3787915432266230, Int.negSucc 1843854784807066, Int.negSucc 343321962421661, Int.ofNat 497587118490935, Int.negSucc 23856380187711,
    Int.negSucc 107123610740067, Int.ofNat 18582730632949, Int.ofNat 20573957053167, Int.negSucc 3846888450554, Int.negSucc 4238959989915, Int.ofNat 180665334866, Int.ofNat 944983110280, Int.ofNat 203944676688,
    Int.negSucc 153765685777, Int.negSucc 114726733239, Int.negSucc 1664032659, Int.ofNat 65347988879, Int.ofNat 3123133611, Int.negSucc 11112901786, Int.negSucc 3410892043, Int.negSucc 39656395836,
    Int.ofNat 11074774387, Int.ofNat 17045157115, Int.negSucc 22934008437, Int.ofNat 41449681512, Int.ofNat 24380113395, Int.negSucc 60027315005, Int.ofNat 6572023215, Int.ofNat 38612169223,
    Int.negSucc 57012555902, Int.negSucc 18042036575, Int.ofNat 91274960391, Int.ofNat 14662514714, Int.negSucc 93243448440, Int.negSucc 19764122727, Int.ofNat 73852419335, Int.ofNat 23869390424,
    Int.negSucc 49933360862, Int.negSucc 24953331812, Int.ofNat 29412550654, Int.ofNat 24167366528, Int.negSucc 12420659730, Int.negSucc 20984507377, Int.negSucc 1715922791, Int.ofNat 12773918498,
    Int.ofNat 9490576581, Int.negSucc 654600579, Int.negSucc 5735888834, Int.negSucc 4484443502, Int.negSucc 1257231731, Int.ofNat 769092661, Int.ofNat 1163431216, Int.ofNat 784522968,
    Int.ofNat 349004634, Int.ofNat 97361443, Int.ofNat 4132708, Int.negSucc 14361740, Int.negSucc 10679507, Int.negSucc 5113004, Int.negSucc 1958200, Int.negSucc 629106,
    Int.negSucc 178173, Int.negSucc 44107, Int.negSucc 9904, Int.negSucc 1960, Int.negSucc 354, Int.negSucc 55, Int.negSucc 8, Int.negSucc 1
],
  [
    Int.negSucc 78832721605873334, Int.ofNat 164641141515774669, Int.negSucc 181662341923915536, Int.ofNat 198025257491120233, Int.negSucc 199900432515824240, Int.ofNat 177184324514555321, Int.negSucc 130902815058492508, Int.ofNat 74957510536337147,
    Int.negSucc 28292112484023679, Int.ofNat 2514623350004219, Int.ofNat 4185057202588383, Int.negSucc 1935839053420291, Int.negSucc 556495195517365, Int.ofNat 762788287632384, Int.negSucc 69907053736908, Int.negSucc 201141279835759,
    Int.ofNat 67915619375666, Int.ofNat 38713843352494, Int.negSucc 21878971205153, Int.negSucc 7198803289500, Int.ofNat 4937198124094, Int.ofNat 1833801600534, Int.negSucc 848323615589, Int.negSucc 592409210547,
    Int.ofNat 59251433405, Int.ofNat 194220257631, Int.ofNat 48363865612, Int.negSucc 26324709463, Int.negSucc 36944130749, Int.negSucc 13754536076, Int.ofNat 12693171141, Int.negSucc 20293955788,
    Int.negSucc 71743032, Int.ofNat 17116770040, Int.negSucc 9838308556, Int.ofNat 28067620891, Int.ofNat 12383397181, Int.negSucc 44038155200, Int.ofNat 12818016110, Int.ofNat 18561817472,
    Int.negSucc 57519794481, Int.ofNat 7805597385, Int.ofNat 90020476878, Int.negSucc 12286702296, Int.negSucc 93931245673, Int.ofNat 2922141662, Int.ofNat 77140603564, Int.ofNat 7339172810,
    Int.negSucc 54363034263, Int.negSucc 14364956712, Int.ofNat 33955221271, Int.ofNat 18696317758, Int.negSucc 16850150596, Int.negSucc 19456303329, Int.ofNat 1867794652, Int.ofNat 13731557834,
    Int.ofNat 7931990630, Int.negSucc 2122192092, Int.negSucc 6015930208, Int.negSucc 4013442285, Int.negSucc 756552057, Int.ofNat 970327330, Int.ofNat 1150754828, Int.ofNat 708394912,
    Int.ofNat 288407352, Int.ofNat 69567559, Int.negSucc 4426187, Int.negSucc 15198750, Int.negSucc 9782068, Int.negSucc 4426033, Int.negSucc 1603637, Int.negSucc 501990,
    Int.negSucc 135343, Int.negSucc 32929, Int.negSucc 7013, Int.negSucc 1368, Int.negSucc 232, Int.negSucc 35, Int.negSucc 5, Int.negSucc 0
],
  [
    Int.ofNat 85526571885184706, Int.negSucc 168776377591359614, Int.ofNat 160752753024348739, Int.negSucc 144284649961332732, Int.ofNat 117564236610626124, Int.negSucc 82504525694154803, Int.ofNat 45842228739864474, Int.negSucc 16542186926998112,
    Int.ofNat 443122453200530, Int.ofNat 3453277313584996, Int.negSucc 1341543543454520, Int.negSucc 780922535446663, Int.ofNat 870477023188393, Int.negSucc 60857184919628, Int.negSucc 302258912972689, Int.ofNat 130406756557975,
    Int.ofNat 57985163706707, Int.negSucc 54744374205035, Int.negSucc 5375656364085, Int.ofNat 15380591676190, Int.ofNat 114163366166, Int.negSucc 3754446127041, Int.negSucc 212476460302, Int.ofNat 863995101787,
    Int.ofNat 248753503764, Int.negSucc 170931766308, Int.negSucc 125184112266, Int.ofNat 38009873711, Int.ofNat 16419398549, Int.ofNat 12042295222, Int.negSucc 7848206970, Int.negSucc 48934148366,
    Int.ofNat 27587127626, Int.ofNat 13984460618, Int.negSucc 21594957469, Int.ofNat 51635069143, Int.ofNat 1417166672, Int.negSucc 62698324298, Int.ofNat 26169791716, Int.ofNat 18796908052,
    Int.negSucc 60018803915, Int.ofNat 24158320344, Int.ofNat 85071170836, Int.negSucc 36226794719, Int.negSucc 88547093056, Int.ofNat 25721662004, Int.ofNat 74489700788, Int.negSucc 9667589179,
    Int.negSucc 54991967958, Int.negSucc 3349025697, Int.ofNat 37178437349, Int.ofNat 12181911751, Int.negSucc 21181705025, Int.negSucc 16666772101, Int.ofNat 5657919994, Int.ofNat 14036541630,
    Int.ofNat 6078983393, Int.negSucc 3577671692, Int.negSucc 6111995671, Int.negSucc 3406689693, Int.negSucc 264374181, Int.ofNat 1139981981, Int.ofNat 1110896742, Int.ofNat 619695429,
    Int.ofNat 229797630, Int.ofNat 43679638, Int.negSucc 11096391, Int.negSucc 15234330, Int.negSucc 8784071, Int.negSucc 3688420, Int.negSucc 1292448, Int.negSucc 382114,
    Int.negSucc 101061, Int.negSucc 23186, Int.negSucc 4871, Int.negSucc 887, Int.negSucc 148, Int.negSucc 20, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 42057388720543353, Int.ofNat 80998076291575434, Int.negSucc 71799427563812236, Int.ofNat 57258360703825417, Int.negSucc 39306797673092898, Int.ofNat 21310923052255929, Int.negSucc 7212437203497555, Int.negSucc 403085596195211,
    Int.ofNat 1949892771108550, Int.negSucc 461132464293122, Int.negSucc 828485912068356, Int.ofNat 706745419186927, Int.ofNat 42990968067000, Int.negSucc 370894454998120, Int.ofNat 163829687622208, Int.ofNat 81893348601878,
    Int.negSucc 94299997296819, Int.ofNat 1759067168120, Int.ofNat 30554553838499, Int.negSucc 6856002424389, Int.negSucc 7842519004731, Int.ofNat 2520641790675, Int.ofNat 2035038604161, Int.negSucc 537653329737,
    Int.negSucc 586436589610, Int.ofNat 36229695894, Int.ofNat 191083496075, Int.ofNat 39682338719, Int.negSucc 58285902530, Int.negSucc 29797186757, Int.negSucc 13722974833, Int.ofNat 457365400,
    Int.ofNat 23802732162, Int.negSucc 3943182315, Int.ofNat 7868754555, Int.ofNat 34071047578, Int.negSucc 31148962907, Int.negSucc 31872076749, Int.ofNat 41365851616, Int.negSucc 12401286879,
    Int.negSucc 55595012690, Int.ofNat 54732133917, Int.ofNat 70833625781, Int.negSucc 64981686875, Int.negSucc 75114517474, Int.ofNat 49976478161, Int.ofNat 66788927026, Int.negSucc 28470302448,
    Int.negSucc 52435375834, Int.ofNat 10191685848, Int.ofNat 37811477446, Int.ofNat 3703319912, Int.negSucc 23926805413, Int.negSucc 12799469775, Int.ofNat 9214560478, Int.ofNat 13788953672,
    Int.ofNat 3825901037, Int.negSucc 4885100561, Int.negSucc 5957237234, Int.negSucc 2723062864, Int.ofNat 225171546, Int.ofNat 1259014546, Int.ofNat 1039333361, Int.ofNat 526854041,
    Int.ofNat 171812451, Int.ofNat 21808052, Int.negSucc 15821708, Int.negSucc 14722312, Int.negSucc 7557759, Int.negSucc 3026770, Int.negSucc 991491, Int.negSucc 286579,
    Int.negSucc 71002, Int.negSucc 16065, Int.negSucc 3137, Int.negSucc 564, Int.negSucc 85, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 12758950348138013, Int.negSucc 24007753160291432, Int.ofNat 19792337536281604, Int.negSucc 13808669375331687, Int.ofNat 7508083376042989, Int.negSucc 2480861712897344, Int.negSucc 208493201944951, Int.ofNat 624934088266284,
    Int.ofNat 85475681259381, Int.negSucc 581152672952573, Int.ofNat 342776577584301, Int.ofNat 177983901195695, Int.negSucc 355993632600248, Int.ofNat 129729369972038, Int.ofNat 113074656506139, Int.negSucc 122562295455171,
    Int.ofNat 6211543462785, Int.ofNat 47650897637001, Int.negSucc 18238428814012, Int.negSucc 11808433182890, Int.ofNat 8445340974351, Int.ofNat 2427460645473, Int.negSucc 2661890137338, Int.negSucc 659776793708,
    Int.ofNat 735654983753, Int.ofNat 274080791145, Int.negSucc 169477230319, Int.negSucc 103600835556, Int.negSucc 10588966242, Int.ofNat 41092968289, Int.ofNat 9304637647, Int.negSucc 37810965679,
    Int.ofNat 25244374058, Int.ofNat 9917301299, Int.negSucc 9242586737, Int.ofNat 36799634679, Int.negSucc 20637906189, Int.negSucc 37438626576, Int.ofNat 31043130849, Int.negSucc 14052195600,
    Int.negSucc 35160129220, Int.ofNat 65951522205, Int.ofNat 44250195918, Int.negSucc 82895561664, Int.negSucc 51278504068, Int.ofNat 69444952030, Int.ofNat 50028926819, Int.negSucc 44967572810,
    Int.negSucc 43258114173, Int.ofNat 22293263636, Int.ofNat 35103096381, Int.negSucc 4715207096, Int.negSucc 25522858891, Int.negSucc 7867077567, Int.ofNat 12519785955, Int.ofNat 12601379778,
    Int.ofNat 1408619889, Int.negSucc 5955795203, Int.negSucc 5576165379, Int.negSucc 1935923527, Int.ofNat 658755902, Int.ofNat 1322043590, Int.ofNat 944481980, Int.ofNat 426855299,
    Int.ofNat 120019416, Int.ofNat 3666211, Int.negSucc 18714857, Int.negSucc 13446484, Int.negSucc 6390967, Int.negSucc 2357343, Int.negSucc 750614, Int.negSucc 201695,
    Int.negSucc 49225, Int.negSucc 10293, Int.negSucc 1990, Int.negSucc 325, Int.negSucc 48, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0
]
]

private def c2_LL_6_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 2579492712048134, Int.ofNat 4719989705164590, Int.negSucc 3554493116442245, Int.ofNat 2067754123002226, Int.negSucc 768586156373224, Int.ofNat 39551242384949, Int.ofNat 73388136437405, Int.ofNat 117477931561636,
    Int.negSucc 198960140047122, Int.ofNat 17507684455440, Int.ofNat 220053734054116, Int.negSucc 238626828472989, Int.ofNat 37679051856965, Int.ofNat 136672527027126, Int.negSucc 119391396144862, Int.negSucc 2837313561040,
    Int.ofNat 62577712374346, Int.negSucc 28170933595660, Int.negSucc 15657406923845, Int.ofNat 16531883995314, Int.ofNat 1309837189566, Int.negSucc 6009238737622, Int.ofNat 432014299730, Int.ofNat 1867924844819,
    Int.negSucc 139913040812, Int.negSucc 583757034009, Int.ofNat 4683472955, Int.ofNat 155382308853, Int.ofNat 19146284772, Int.negSucc 27895593538, Int.negSucc 59847611634, Int.ofNat 13297730247,
    Int.ofNat 48221896710, Int.negSucc 22873995167, Int.ofNat 22701746255, Int.ofNat 29204898092, Int.negSucc 65901467721, Int.negSucc 9305039838, Int.ofNat 53000490482, Int.negSucc 39032783151,
    Int.negSucc 26633838504, Int.ofNat 84015456503, Int.ofNat 17896671836, Int.negSucc 97982339978, Int.negSucc 23021643629, Int.ofNat 83267936418, Int.ofNat 29284297834, Int.negSucc 57904544202,
    Int.negSucc 31277995639, Int.ofNat 34079773280, Int.ofNat 29557132636, Int.negSucc 14156678132, Int.negSucc 24681155269, Int.negSucc 1985578003, Int.ofNat 14818339376, Int.ofNat 10718093165,
    Int.negSucc 1140833758, Int.negSucc 6698860591, Int.negSucc 4899542753, Int.negSucc 1140777257, Int.ofNat 1033616132, Int.ofNat 1325407377, Int.ofNat 821214265, Int.ofNat 331294602,
    Int.ofNat 73205926, Int.negSucc 9855327, Int.negSucc 19547151, Int.negSucc 11963687, Int.negSucc 5105740, Int.negSucc 1812816, Int.negSucc 531713, Int.negSucc 140399,
    Int.negSucc 31462, Int.negSucc 6519, Int.negSucc 1140, Int.negSucc 184, Int.negSucc 23, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 348363516124967, Int.negSucc 611181583684127, Int.ofNat 396987135249746, Int.negSucc 157776101897580, Int.negSucc 2663564779913, Int.ofNat 46808274163545, Int.negSucc 26669386497500, Int.ofNat 30891084027105,
    Int.negSucc 88760014818613, Int.ofNat 131923668106634, Int.negSucc 78400536708925, Int.negSucc 47839536593047, Int.ofNat 124695417474019, Int.negSucc 78086963479489, Int.negSucc 25400731582489, Int.ofNat 68661117522389,
    Int.negSucc 28646593539511, Int.negSucc 20789492184185, Int.ofNat 23946713479892, Int.negSucc 353376078115, Int.negSucc 9901843863086, Int.ofNat 2841901902776, Int.ofNat 3063427655864, Int.negSucc 1420012928872,
    Int.negSucc 902726304717, Int.ofNat 485519110530, Int.ofNat 296839179524, Int.negSucc 127808083542, Int.negSucc 126950120932, Int.ofNat 2488416985, Int.ofNat 41950322074, Int.ofNat 15811184040,
    Int.ofNat 2490097187, Int.ofNat 1070538124, Int.ofNat 13033064290, Int.negSucc 5928190405, Int.negSucc 32941084775, Int.ofNat 14179952944, Int.ofNat 14725291913, Int.negSucc 45898371989,
    Int.ofNat 16175499678, Int.ofNat 82247790539, Int.negSucc 26094319527, Int.negSucc 97174284439, Int.ofNat 15129119598, Int.ofNat 87431383491, Int.ofNat 539914308, Int.negSucc 65226470694,
    Int.negSucc 12219971296, Int.ofNat 41900158418, Int.ofNat 19394675904, Int.negSucc 21577057447, Int.negSucc 21638076044, Int.ofNat 4037680412, Int.ofNat 16221948035, Int.ofNat 7911108136,
    Int.negSucc 3551228593, Int.negSucc 6978614939, Int.negSucc 4034452616, Int.negSucc 329182033, Int.ofNat 1309255957, Int.ofNat 1262033273, Int.ofNat 687882475, Int.ofNat 237357315,
    Int.ofNat 35435378, Int.negSucc 18810132, Int.negSucc 19162443, Int.negSucc 9965729, Int.negSucc 4022209, Int.negSucc 1299943, Int.negSucc 373104, Int.negSucc 89795,
    Int.negSucc 19937, Int.negSucc 3719, Int.negSucc 646, Int.negSucc 90, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3282969182937, Int.negSucc 4515402635765, Int.ofNat 29739754450813, Int.negSucc 51508550264734, Int.ofNat 57029674409951, Int.negSucc 48616824427361, Int.ofNat 38629473522352, Int.negSucc 31744129491750,
    Int.ofNat 15154656885693, Int.ofNat 23506756451006, Int.negSucc 66544689504729, Int.ofNat 70842694982638, Int.negSucc 19256944171818, Int.negSucc 44571708986313, Int.ofNat 58285266887430, Int.negSucc 15986652367818,
    Int.negSucc 26946355325707, Int.ofNat 26925499571196, Int.negSucc 154085119201, Int.negSucc 13595034713274, Int.ofNat 5626930160105, Int.ofNat 4062393528578, Int.negSucc 3409531367701, Int.negSucc 848781689521,
    Int.ofNat 1395316102941, Int.ofNat 155249703520, Int.negSucc 459817527288, Int.negSucc 94901748011, Int.ofNat 121084884949, Int.ofNat 74684803559, Int.negSucc 63902973934, Int.negSucc 10945110530,
    Int.ofNat 45729063965, Int.negSucc 19876591052, Int.ofNat 19696868327, Int.ofNat 10316069095, Int.negSucc 59590024932, Int.ofNat 10468925328, Int.ofNat 29125539984, Int.negSucc 37145868174,
    Int.ofNat 25839395604, Int.ofNat 65453356691, Int.negSucc 53653200738, Int.negSucc 80721124826, Int.ofNat 47881100173, Int.ofNat 76881136662, Int.negSucc 26996876277, Int.negSucc 61860802552,
    Int.ofNat 6601446614, Int.ofNat 44709420821, Int.ofNat 7942819976, Int.negSucc 27729413147, Int.negSucc 16188403820, Int.ofNat 10146887659, Int.ofNat 15936117419, Int.ofNat 4584641600,
    Int.negSucc 5632223162, Int.negSucc 6817771862, Int.negSucc 2940203062, Int.ofNat 391195445, Int.ofNat 1477026829, Int.ofNat 1149831617, Int.ofNat 539816045, Int.ofNat 156281906,
    Int.ofNat 5785854, Int.negSucc 23902935, Int.negSucc 17166627, Int.negSucc 8143765, Int.negSucc 2941451, Int.negSucc 923921, Int.negSucc 239667, Int.negSucc 57076,
    Int.negSucc 11339, Int.negSucc 2106, Int.negSucc 317, Int.negSucc 43, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3627811337329, Int.ofNat 7293335630273, Int.negSucc 6436783826136, Int.ofNat 2852330952407, Int.ofNat 3793806408933, Int.negSucc 11763051893300, Int.ofNat 19073636683149, Int.negSucc 25525650524409,
    Int.ofNat 30411210521674, Int.negSucc 28134951851489, Int.ofNat 10515042540530, Int.ofNat 19782069792451, Int.negSucc 41437961963292, Int.ofNat 31754474474073, Int.ofNat 3428703369607, Int.negSucc 29611851228298,
    Int.ofNat 22385044881548, Int.ofNat 3557959721550, Int.negSucc 16162846864075, Int.ofNat 7050509620955, Int.ofNat 5111842380847, Int.negSucc 5527274397953, Int.negSucc 436070606261, Int.ofNat 2506851804291,
    Int.negSucc 372742569378, Int.negSucc 895667276059, Int.ofNat 201105076527, Int.ofNat 280124752032, Int.negSucc 39356989384, Int.negSucc 128104470825, Int.negSucc 1121118785, Int.ofNat 86881286816,
    Int.negSucc 7690459584, Int.negSucc 11803358218, Int.ofNat 29616791817, Int.negSucc 51097571607, Int.negSucc 30234900842, Int.ofNat 60575116438, Int.negSucc 10503291154, Int.negSucc 48791272067,
    Int.ofNat 63695362391, Int.ofNat 47476318697, Int.negSucc 89022264774, Int.negSucc 54232552072, Int.ofNat 79411231594, Int.ofNat 57015764643, Int.negSucc 53583748799, Int.negSucc 52031702445,
    Int.ofNat 27793509572, Int.ofNat 42113785349, Int.negSucc 6830477419, Int.negSucc 29867406420, Int.negSucc 8409952087, Int.ofNat 14850993782, Int.ofNat 14294765704, Int.ofNat 841481571,
    Int.negSucc 7182721777, Int.negSucc 6098005467, Int.negSucc 1797907732, Int.ofNat 1010484334, Int.ofNat 1530404130, Int.ofNat 982707712, Int.ofNat 400373277, Int.ofNat 85612438,
    Int.negSucc 14678787, Int.negSucc 24911175, Int.negSucc 14862138, Int.negSucc 6136068, Int.negSucc 2130181, Int.negSucc 598698, Int.negSucc 153258, Int.negSucc 32428,
    Int.negSucc 6426, Int.negSucc 1034, Int.negSucc 154, Int.negSucc 16, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5279284073728, Int.ofNat 10583232903964, Int.negSucc 10688128098188, Int.ofNat 10709831554192, Int.negSucc 10214776198604, Int.ofNat 8513139708507, Int.negSucc 5182909444428, Int.ofNat 55404195095,
    Int.ofNat 6868310856063, Int.negSucc 14969317841986, Int.ofNat 20844870037472, Int.negSucc 18157858622586, Int.ofNat 3326704112181, Int.ofNat 16013844957449, Int.negSucc 23499921745596, Int.ofNat 10965599890567,
    Int.ofNat 9078431375747, Int.negSucc 15980143005238, Int.ofNat 5566692733215, Int.ofNat 6567976674322, Int.negSucc 6955726097162, Int.negSucc 167387585686, Int.ofNat 3598718955206, Int.negSucc 1169169564484,
    Int.negSucc 1258911295951, Int.ofNat 734023338277, Int.ofNat 376811417471, Int.negSucc 315201261742, Int.negSucc 155137285187, Int.ofNat 123206098644, Int.ofNat 73968687369, Int.negSucc 26132702715,
    Int.negSucc 10513131435, Int.ofNat 2197235658, Int.negSucc 4904772296, Int.negSucc 17226293661, Int.negSucc 183644507, Int.ofNat 15500702303, Int.negSucc 24508489044, Int.ofNat 2365201557,
    Int.ofNat 70057998842, Int.negSucc 7231919787, Int.negSucc 98323912663, Int.negSucc 5180228288, Int.ofNat 95058187715, Int.ofNat 19900639787, Int.negSucc 71559350309, Int.negSucc 28274365342,
    Int.ofNat 43558873104, Int.ofNat 30828928732, Int.negSucc 19253706955, Int.negSucc 28102207270, Int.ofNat 165493718, Int.ofNat 18205484042, Int.ofNat 10923514060, Int.negSucc 2822305280,
    Int.negSucc 7940565150, Int.negSucc 5006089709, Int.negSucc 612571390, Int.ofNat 1452531543, Int.ofNat 1461566697, Int.ofNat 797465370, Int.ofNat 265514750, Int.ofNat 32160839,
    Int.negSucc 26500207, Int.negSucc 23861266, Int.negSucc 11718325, Int.negSucc 4563469, Int.negSucc 1399881, Int.negSucc 386488, Int.negSucc 87202, Int.negSucc 18412,
    Int.negSucc 3151, Int.negSucc 505, Int.negSucc 59, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2040961764177, Int.ofNat 4213040398578, Int.negSucc 4648657550524, Int.ofNat 5330953840982, Int.negSucc 6263597978044, Int.ofNat 7248213325544, Int.negSucc 8003850540339, Int.ofNat 7982237989286,
    Int.negSucc 6613266781966, Int.ofNat 3160757902502, Int.ofNat 2680186318162, Int.negSucc 9675155284135, Int.ofNat 13737478040204, Int.negSucc 10043323086700, Int.negSucc 1258037215023, Int.ofNat 11793200697526,
    Int.negSucc 11689992052070, Int.ofNat 1310157420667, Int.ofNat 7915064809065, Int.negSucc 6798101189237, Int.negSucc 697639451911, Int.ofNat 4501597779730, Int.negSucc 1827191379821, Int.negSucc 1558426869023,
    Int.ofNat 1394889309169, Int.ofNat 312736473509, Int.negSucc 668964641108, Int.negSucc 73621658022, Int.ofNat 303237629203, Int.ofNat 13011168381, Int.negSucc 114538486456, Int.ofNat 41024803863,
    Int.ofNat 11633145042, Int.negSucc 9958819257, Int.ofNat 21418727830, Int.negSucc 51503402687, Int.negSucc 14714189597, Int.ofNat 51336508088, Int.negSucc 15933486040, Int.negSucc 3136392838,
    Int.ofNat 57758686292, Int.negSucc 33129561666, Int.negSucc 86915223144, Int.ofNat 35176017496, Int.ofNat 89715233382, Int.negSucc 16956581717, Int.negSucc 73684959881, Int.negSucc 3016579178,
    Int.ofNat 51998332163, Int.ofNat 16355584639, Int.negSucc 30298256646, Int.negSucc 22055932489, Int.ofNat 9416779627, Int.ofNat 18766045464, Int.ofNat 6460058034, Int.negSucc 5983215877,
    Int.negSucc 7923848356, Int.negSucc 3509432852, Int.ofNat 419009951, Int.ofNat 1702817954, Int.ofNat 1308258114, Int.ofNat 589866644, Int.ofNat 155011507, Int.negSucc 6191118,
    Int.negSucc 31859744, Int.negSucc 20227934, Int.negSucc 9049748, Int.negSucc 3061699, Int.negSucc 916027, Int.negSucc 220902, Int.negSucc 49689, Int.negSucc 9008,
    Int.negSucc 1544, Int.negSucc 200, Int.negSucc 22, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 665043169752, Int.negSucc 1266259415966, Int.ofNat 1023480669816, Int.negSucc 613792438834, Int.negSucc 46730913537, Int.ofNat 965856881429, Int.negSucc 2196827579689, Int.ofNat 3628376880481,
    Int.negSucc 5049996917020, Int.ofNat 5958371587309, Int.negSucc 5617510233904, Int.ofNat 3155299663490, Int.ofNat 1581487139039, Int.negSucc 6773528782760, Int.ofNat 8650166480623, Int.negSucc 4473738509225,
    Int.negSucc 3258785885083, Int.ofNat 7714024986051, Int.negSucc 4620519801385, Int.negSucc 2078436279626, Int.ofNat 4884828554452, Int.negSucc 1830340069038, Int.negSucc 1935360265312, Int.ofNat 1965274342996,
    Int.ofNat 195384270844, Int.negSucc 1047422625334, Int.ofNat 153221662256, Int.ofNat 456375688918, Int.negSucc 132172545624, Int.negSucc 184739232491, Int.ofNat 113348146865, Int.ofNat 57485758808,
    Int.negSucc 48067076048, Int.ofNat 10105473819, Int.negSucc 34442822795, Int.negSucc 36969684165, Int.ofNat 64414837592, Int.ofNat 11523187196, Int.negSucc 57182987173, Int.ofNat 44351118769,
    Int.ofNat 54939799447, Int.negSucc 82286583964, Int.negSucc 63723695242, Int.ofNat 81228177741, Int.ofNat 69518261170, Int.negSucc 56361179946, Int.negSucc 64689553174, Int.ofNat 28078142664,
    Int.ofNat 51628012835, Int.negSucc 4718257801, Int.negSucc 35080826947, Int.negSucc 11547100596, Int.ofNat 16529716809, Int.ofNat 16919762764, Int.ofNat 1276522718, Int.negSucc 8267852297,
    Int.negSucc 6968522100, Int.negSucc 1931947162, Int.ofNat 1263326813, Int.ofNat 1759724757, Int.ofNat 1068192944, Int.ofNat 401840661, Int.ofNat 64843345, Int.negSucc 29360235,
    Int.negSucc 30775968, Int.negSucc 16503342, Int.negSucc 6253211, Int.negSucc 2040938, Int.negSucc 527855, Int.negSucc 126598, Int.negSucc 24270, Int.negSucc 4422,
    Int.negSucc 617, Int.negSucc 77, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1155858899374, Int.negSucc 2324078127731, Int.ofNat 2322238342545, Int.negSucc 2316647155175, Int.ofNat 2237637751213, Int.negSucc 2055958760858, Int.ofNat 1663143137096, Int.negSucc 992337494833,
    Int.negSucc 49924443712, Int.ofNat 1434874663680, Int.negSucc 2976325208520, Int.ofNat 4168302249654, Int.negSucc 4161172512909, Int.ofNat 2180152172885, Int.ofNat 1565135414175, Int.negSucc 4937127646161,
    Int.ofNat 5063331137146, Int.negSucc 1161583679574, Int.negSucc 3419488284594, Int.ofNat 4288781604960, Int.negSucc 953184492382, Int.negSucc 2380944089909, Int.ofNat 2165916863502, Int.ofNat 239683054427,
    Int.negSucc 1387271400164, Int.ofNat 404309676999, Int.ofNat 587709675536, Int.negSucc 368162363314, Int.negSucc 184476634086, Int.ofNat 227558348278, Int.ofNat 50463637698, Int.negSucc 80952286598,
    Int.negSucc 16732254631, Int.negSucc 2440709522, Int.negSucc 5326171735, Int.ofNat 12556211827, Int.ofNat 8802168769, Int.negSucc 20932892979, Int.ofNat 7940601763, Int.ofNat 58792242229,
    Int.negSucc 14936377797, Int.negSucc 95214862529, Int.ofNat 554823781, Int.ofNat 102190265607, Int.ofNat 19636814219, Int.negSucc 81912175211, Int.negSucc 32274225041, Int.ofNat 51034526837,
    Int.ofNat 36285985466, Int.negSucc 22387740892, Int.negSucc 32977011192, Int.ofNat 238828127, Int.ofNat 21344429929, Int.ofNat 12316712101, Int.negSucc 3787401980, Int.negSucc 9216108107,
    Int.negSucc 5410150717, Int.negSucc 334633447, Int.ofNat 1804378477, Int.ofNat 1620995660, Int.ofNat 810125860, Int.ofNat 229065567, Int.ofNat 3444591, Int.negSucc 38902888,
    Int.negSucc 27350043, Int.negSucc 11890114, Int.negSucc 4273044, Int.negSucc 1190833, Int.negSucc 305027, Int.negSucc 61817, Int.negSucc 11935, Int.negSucc 1774,
    Int.negSucc 243, Int.negSucc 18, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def c2_LL_6_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 440277852391, Int.negSucc 915366901998, Int.ofNat 992659707319, Int.negSucc 1134477256815, Int.ofNat 1309322654484, Int.negSucc 1517951177765, Int.ofNat 1709483803658, Int.negSucc 1829930210163,
    Int.ofNat 1784533325690, Int.negSucc 1443678286083, Int.ofNat 712776459098, Int.ofNat 470261177559, Int.negSucc 1871612242325, Int.ofNat 2993277220986, Int.negSucc 2924371856638, Int.ofNat 1181169679226,
    Int.ofNat 1647646463129, Int.negSucc 3472120876301, Int.ofNat 2556648861696, Int.ofNat 455923372790, Int.negSucc 2602796217802, Int.ofNat 1796700244704, Int.ofNat 553483951217, Int.negSucc 1595047887790,
    Int.ofNat 506061755460, Int.ofNat 721569412635, Int.negSucc 601897437780, Int.negSucc 157444709361, Int.ofNat 385323279400, Int.negSucc 27062237729, Int.negSucc 128904991280, Int.ofNat 18094426781,
    Int.ofNat 8088694407, Int.ofNat 19552676440, Int.negSucc 26187693973, Int.negSucc 32026697528, Int.ofNat 46859917647, Int.ofNat 14218752365, Int.negSucc 12562606344, Int.ofNat 28718150612,
    Int.negSucc 31254193253, Int.negSucc 71912125799, Int.ofNat 43366569047, Int.ofNat 89935996031, Int.negSucc 26490480827, Int.negSucc 81721787421, Int.ofNat 1811595115, Int.ofNat 61008184274,
    Int.ofNat 16280800463, Int.negSucc 37060596662, Int.negSucc 24409433245, Int.ofNat 12972570272, Int.ofNat 21672707777, Int.ofNat 5944925528, Int.negSucc 7841343217, Int.negSucc 8891176628,
    Int.negSucc 3299909031, Int.ofNat 963736377, Int.ofNat 2023823958, Int.ofNat 1367650880, Int.ofNat 534293727, Int.ofNat 99843507, Int.negSucc 33371380, Int.negSucc 40252858,
    Int.negSucc 20937211, Int.negSucc 8397688, Int.negSucc 2537593, Int.negSucc 695910, Int.negSucc 149186, Int.negSucc 30473, Int.negSucc 4783, Int.negSucc 707,
    Int.negSucc 65, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 184738328788, Int.ofNat 359081385275, Int.negSucc 304079432044, Int.ofNat 222491219406, Int.negSucc 81341654008, Int.negSucc 99121257906, Int.ofNat 356863760847, Int.negSucc 649923079473,
    Int.ofNat 997416012240, Int.negSucc 1293601961877, Int.ofNat 1491777446731, Int.negSucc 1389964558248, Int.ofNat 903268484847, Int.ofNat 79483402834, Int.negSucc 1280529431636, Int.ofNat 2158681758690,
    Int.negSucc 1922494750021, Int.ofNat 383564105476, Int.ofNat 1520517634937, Int.negSucc 2178601392657, Int.ofNat 873713105408, Int.ofNat 1017121979917, Int.negSucc 1556559450162, Int.ofNat 349757602839,
    Int.ofNat 866101873853, Int.negSucc 734658207595, Int.negSucc 156007298919, Int.ofNat 530562446738, Int.negSucc 117493264618, Int.negSucc 195188328821, Int.ofNat 104106197361, Int.ofNat 21230416749,
    Int.negSucc 17772058301, Int.negSucc 30250817775, Int.negSucc 41803420544, Int.ofNat 68670761809, Int.ofNat 38006420424, Int.negSucc 64291095282, Int.ofNat 19015955954, Int.ofNat 49538461077,
    Int.negSucc 76340215472, Int.negSucc 51776503810, Int.ofNat 93205413413, Int.ofNat 62630762265, Int.negSucc 73938495698, Int.negSucc 66206922518, Int.ofNat 42378468785, Int.ofNat 57892884480,
    Int.negSucc 13096164941, Int.negSucc 41903397320, Int.negSucc 8676131057, Int.ofNat 21741220597, Int.ofNat 17932637592, Int.negSucc 1062253999, Int.negSucc 10310732313, Int.negSucc 7177595005,
    Int.negSucc 1190098292, Int.ofNat 1889208748, Int.ofNat 1959772762, Int.ofNat 1011174395, Int.ofNat 305397638, Int.ofNat 7478858, Int.negSucc 49916733, Int.negSucc 33829753,
    Int.negSucc 15459732, Int.negSucc 5108316, Int.negSucc 1504895, Int.negSucc 341733, Int.negSucc 73780, Int.negSucc 12173, Int.negSucc 1920, Int.negSucc 203,
    Int.negSucc 14, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 335915045401, Int.ofNat 680193507217, Int.negSucc 676463754776, Int.ofNat 684527706514, Int.negSucc 667154088290, Int.ofNat 644620762733, Int.negSucc 566964337747, Int.ofNat 453440737755,
    Int.negSucc 244289216345, Int.negSucc 25980619953, Int.ofNat 396191819665, Int.negSucc 766215027421, Int.ofNat 1083531425496, Int.negSucc 1136224544177, Int.ofNat 805627545729, Int.negSucc 16951520516,
    Int.negSucc 940199009746, Int.ofNat 1478341760764, Int.negSucc 1065095125745, Int.negSucc 207438608341, Int.ofNat 1266639971455, Int.negSucc 1153396423093, Int.negSucc 58661591998, Int.ofNat 986115995188,
    Int.negSucc 702003733620, Int.negSucc 221778700235, Int.ofNat 629450775395, Int.negSucc 178116134709, Int.negSucc 248471637103, Int.ofNat 186523604396, Int.ofNat 39635471343, Int.negSucc 84668272578,
    Int.negSucc 31651888030, Int.ofNat 4539380115, Int.ofNat 51043539185, Int.ofNat 19148779132, Int.negSucc 48826637808, Int.ofNat 7293978234, Int.ofNat 63021371701, Int.negSucc 36622092747,
    Int.negSucc 93567491692, Int.ofNat 34026683382, Int.ofNat 110170639417, Int.negSucc 8933658395, Int.negSucc 98776735086, Int.negSucc 15756177374, Int.ofNat 68667256309, Int.ofNat 30542406334,
    Int.negSucc 35384659303, Int.negSucc 34299113587, Int.ofNat 7400144727, Int.ofNat 25817574438, Int.ofNat 10574381485, Int.negSucc 7339330831, Int.negSucc 10581516879, Int.negSucc 4718972078,
    Int.ofNat 737179557, Int.ofNat 2324850430, Int.ofNat 1635001059, Int.ofNat 667761154, Int.ofNat 118094391, Int.negSucc 44052916, Int.negSucc 49304254, Int.negSucc 26566185,
    Int.negSucc 9711485, Int.negSucc 3086917, Int.negSucc 744044, Int.negSucc 169751, Int.negSucc 29351, Int.negSucc 4905, Int.negSucc 572, Int.negSucc 50,
    Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92551466278, Int.ofNat 207945461563, Int.negSucc 215526269873, Int.ofNat 269175478740, Int.negSucc 303911645628, Int.ofNat 382717445837, Int.negSucc 430205496421, Int.ofNat 507489159930,
    Int.negSucc 522845175201, Int.ofNat 528440638667, Int.negSucc 421541045286, Int.ofNat 249598398753, Int.ofNat 54499326489, Int.negSucc 399826735796, Int.ofNat 712409178810, Int.negSucc 812829350840,
    Int.ofNat 525981655195, Int.ofNat 95460415884, Int.negSucc 802629595458, Int.ofNat 981262636670, Int.negSucc 437898086674, Int.negSucc 514194854522, Int.ofNat 953317467769, Int.negSucc 458639586547,
    Int.negSucc 369129979853, Int.ofNat 665435969151, Int.negSucc 174117628510, Int.negSucc 292453843256, Int.ofNat 245846449830, Int.ofNat 42856139933, Int.negSucc 135371958084, Int.negSucc 32453233534,
    Int.ofNat 58626555204, Int.ofNat 34945019186, Int.negSucc 37606074777, Int.negSucc 4820674724, Int.ofNat 36160637146, Int.ofNat 11934357483, Int.negSucc 15879194825, Int.negSucc 52209691098,
    Int.negSucc 27127972078, Int.ofNat 75699921964, Int.ofNat 64159561087, Int.negSucc 62988721221, Int.negSucc 76113887968, Int.ofNat 30329576663, Int.ofNat 67445788638, Int.ofNat 256685165,
    Int.negSucc 47802201031, Int.negSucc 18924665660, Int.ofNat 22526719104, Int.ofNat 23098468197, Int.ofNat 1290197872, Int.negSucc 11344981293, Int.negSucc 8978308611, Int.negSucc 1813435549,
    Int.ofNat 2054714866, Int.ofNat 2279640063, Int.ofNat 1213867472, Int.ofNat 343920341, Int.negSucc 197572, Int.negSucc 62515018, Int.negSucc 42359101, Int.negSucc 17421620,
    Int.negSucc 6009603, Int.negSucc 1541594, Int.negSucc 371755, Int.negSucc 67243, Int.negSucc 11847, Int.negSucc 1485, Int.negSucc 155, Int.ofNat 3,
    Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79669414656, Int.negSucc 136365613294, Int.ofNat 146380814750, Int.negSucc 109506172494, Int.ofNat 100791274375, Int.negSucc 43514752730, Int.ofNat 5789481213, Int.ofNat 77880931093,
    Int.negSucc 148889596164, Int.ofNat 246259172599, Int.negSucc 321833978742, Int.ofNat 368096611532, Int.negSucc 353877890005, Int.ofNat 225691661438, Int.negSucc 14614466838, Int.negSucc 303149380860,
    Int.ofNat 537227428808, Int.negSucc 605526191894, Int.ofNat 294605046558, Int.ofNat 238268924224, Int.negSucc 697836592570, Int.ofNat 655134527444, Int.negSucc 66567693552, Int.negSucc 514707775162,
    Int.ofNat 586425960667, Int.negSucc 72004534463, Int.negSucc 342029303061, Int.ofNat 267527336065, Int.ofNat 49069827268, Int.negSucc 171225612994, Int.negSucc 17168352595, Int.ofNat 86750035374,
    Int.ofNat 20616448261, Int.negSucc 79660334394, Int.ofNat 24840180062, Int.ofNat 80317744496, Int.negSucc 42181663436, Int.negSucc 32739989598, Int.ofNat 21760334723, Int.negSucc 43327462314,
    Int.negSucc 9087520861, Int.ofNat 93123530933, Int.ofNat 21185764275, Int.negSucc 96136057144, Int.negSucc 41093402673, Int.ofNat 70057784107, Int.ofNat 50456971908, Int.negSucc 35826534798,
    Int.negSucc 45639369486, Int.ofNat 4739090764, Int.ofNat 29788593538, Int.ofNat 14357058691, Int.negSucc 7270471437, Int.negSucc 12460672230, Int.negSucc 5758528551, Int.ofNat 678542434,
    Int.ofNat 2683467824, Int.ofNat 1915152634, Int.ofNat 732158347, Int.ofNat 116091682, Int.negSucc 62569429, Int.negSucc 62017875, Int.negSucc 29446025, Int.negSucc 11107569,
    Int.negSucc 3042514, Int.negSucc 776012, Int.negSucc 146715, Int.negSucc 27155, Int.negSucc 3602, Int.negSucc 422, Int.negSucc 8, Int.ofNat 7,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73232496245, Int.negSucc 142284610458, Int.ofNat 147081275513, Int.negSucc 143496122430, Int.ofNat 144603571122, Int.negSucc 136885463161, Int.ofNat 124463917503, Int.negSucc 101854589439,
    Int.ofNat 60218635972, Int.negSucc 8408011328, Int.negSucc 75176497747, Int.ofNat 155993690668, Int.negSucc 259324445593, Int.ofNat 310895168756, Int.negSucc 329810109894, Int.ofNat 217121800153,
    Int.negSucc 23531882429, Int.negSucc 266550549233, Int.ofNat 476610016008, Int.negSucc 480117964650, Int.ofNat 186938863470, Int.ofNat 271483837181, Int.negSucc 515185058324, Int.ofNat 370583415724,
    Int.ofNat 95121927043, Int.negSucc 358533457150, Int.ofNat 218181262359, Int.ofNat 86381975465, Int.negSucc 194758441676, Int.negSucc 7414843428, Int.ofNat 105540202271, Int.negSucc 5816039218,
    Int.negSucc 89690098355, Int.ofNat 47036850141, Int.ofNat 94640115113, Int.negSucc 66723895844, Int.negSucc 49457766429, Int.ofNat 65516496000, Int.negSucc 26586104475, Int.negSucc 75941655391,
    Int.ofNat 70460275686, Int.ofNat 95905541029, Int.negSucc 63389677511, Int.negSucc 102605055425, Int.ofNat 30882260103, Int.ofNat 86460336396, Int.ofNat 1905194186, Int.negSucc 56422067997,
    Int.negSucc 23428990434, Int.ofNat 23995555524, Int.ofNat 27568721297, Int.ofNat 2659720487, Int.negSucc 13042716194, Int.negSucc 10433730929, Int.negSucc 2155789261, Int.ofNat 2455895489,
    Int.ofNat 2649170559, Int.ofNat 1313021944, Int.ofNat 349443282, Int.negSucc 30050808, Int.negSucc 81742026, Int.negSucc 46773355, Int.negSucc 19494310, Int.negSucc 5724859,
    Int.negSucc 1545825, Int.negSucc 305389, Int.negSucc 59236, Int.negSucc 8229, Int.negSucc 1052, Int.negSucc 53, Int.ofNat 11, Int.ofNat 8,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 60695913832, Int.negSucc 117513443753, Int.ofNat 128203040578, Int.negSucc 131917478613, Int.ofNat 147298085554, Int.negSucc 157759448521, Int.ofNat 172555013105, Int.negSucc 184731538843,
    Int.ofNat 186747825659, Int.negSucc 187042437537, Int.ofNat 153967664829, Int.negSucc 119173593062, Int.ofNat 26788439585, Int.ofNat 56934564307, Int.negSucc 193245835286, Int.ofNat 272771335239,
    Int.negSucc 330405557288, Int.ofNat 253746692778, Int.negSucc 74887583092, Int.negSucc 168037781434, Int.ofNat 367497724379, Int.negSucc 321946896657, Int.ofNat 101355068265, Int.ofNat 218679580174,
    Int.negSucc 291180891536, Int.ofNat 96904409390, Int.ofNat 131626555406, Int.negSucc 179031245700, Int.negSucc 33905073775, Int.ofNat 128029110440, Int.negSucc 24303625209, Int.negSucc 95910365253,
    Int.ofNat 78073936104, Int.ofNat 79276536550, Int.negSucc 80741723049, Int.negSucc 32994069263, Int.ofNat 68843766105, Int.negSucc 21117160306, Int.negSucc 86732921549, Int.ofNat 33699355929,
    Int.ofNat 114314049132, Int.negSucc 5085012453, Int.negSucc 114725158357, Int.negSucc 29854127106, Int.ofNat 82801255355, Int.ofNat 49539205179, Int.negSucc 39336101950, Int.negSucc 50522819004,
    Int.ofNat 3066598995, Int.ofNat 34604305368, Int.ofNat 17138793004, Int.negSucc 8712779463, Int.negSucc 14416062705, Int.negSucc 6439276067, Int.ofNat 1149462996, Int.ofNat 3174351336,
    Int.ofNat 2072981223, Int.ofNat 747083485, Int.ofNat 64395843, Int.negSucc 92872916, Int.negSucc 69535548, Int.negSucc 32484729, Int.negSucc 10278022, Int.negSucc 2941643,
    Int.negSucc 607289, Int.negSucc 123228, Int.negSucc 17811, Int.negSucc 2444, Int.negSucc 175, Int.ofNat 14, Int.ofNat 16, Int.ofNat 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40317328490, Int.ofNat 67266744900, Int.negSucc 74964658254, Int.ofNat 53105407462, Int.negSucc 55903891958, Int.ofNat 21170123178, Int.negSucc 18180003681, Int.negSucc 33369361460,
    Int.ofNat 42689505093, Int.negSucc 109245148956, Int.ofNat 119740042143, Int.negSucc 183890515849, Int.ofNat 176392080226, Int.negSucc 196860128071, Int.ofNat 139198799841, Int.negSucc 70542983481,
    Int.negSucc 39185752530, Int.ofNat 163884234115, Int.negSucc 212519928355, Int.ofNat 221091491564, Int.negSucc 64712059510, Int.negSucc 80477222040, Int.ofNat 204810769903, Int.negSucc 148891729331,
    Int.negSucc 35200501368, Int.ofNat 134665288759, Int.negSucc 105335103591, Int.negSucc 85348043422, Int.ofNat 134379320486, Int.negSucc 6462431135, Int.negSucc 117236432736, Int.ofNat 102884876996,
    Int.ofNat 68811003115, Int.negSucc 104689095246, Int.ofNat 4172322114, Int.ofNat 63799617362, Int.negSucc 47402219602, Int.negSucc 59146084172, Int.ofNat 22393566649, Int.ofNat 76512417023,
    Int.ofNat 37293857690, Int.negSucc 70471625868, Int.negSucc 78101118091, Int.ofNat 34902155894, Int.ofNat 83238153708, Int.ofNat 4809672609, Int.negSucc 62706733535, Int.negSucc 28850750601,
    Int.ofNat 29753255960, Int.ofNat 32174707099, Int.ofNat 1413861614, Int.negSucc 15747319333, Int.negSucc 11592087125, Int.negSucc 1599178963, Int.ofNat 3138663435, Int.ofNat 2926776405,
    Int.ofNat 1344554256, Int.ofNat 259011961, Int.negSucc 80116378, Int.negSucc 96087256, Int.negSucc 51379198, Int.negSucc 17619299, Int.negSucc 5352740, Int.negSucc 1155066,
    Int.negSucc 244863, Int.negSucc 36660, Int.negSucc 5340, Int.negSucc 464, Int.ofNat 8, Int.ofNat 27, Int.ofNat 6, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 40731150590, Int.ofNat 51900334563, Int.negSucc 85190930138, Int.ofNat 59381266754, Int.negSucc 95031007468, Int.ofNat 72108029910, Int.negSucc 106043420341, Int.ofNat 83842639587,
    Int.negSucc 107603201212, Int.ofNat 82127202481, Int.negSucc 82994400145, Int.ofNat 50225857689, Int.negSucc 17919005180, Int.negSucc 17708519142, Int.ofNat 73560610970, Int.negSucc 85293055389,
    Int.ofNat 119620583545, Int.negSucc 67080583199, Int.ofNat 36402499394, Int.ofNat 54912010757, Int.negSucc 86529511480, Int.ofNat 73185282275, Int.negSucc 5508778380, Int.negSucc 90710644984,
    Int.ofNat 70072562966, Int.ofNat 4390011089, Int.negSucc 123417102775, Int.ofNat 99011525936, Int.ofNat 45138946963, Int.negSucc 140966822359, Int.ofNat 98635311967, Int.ofNat 83210241930,
    Int.negSucc 129238007848, Int.ofNat 28757272620, Int.ofNat 72543459211, Int.negSucc 86729186738, Int.negSucc 32929338759, Int.ofNat 41970858190, Int.ofNat 20359802301, Int.ofNat 42967628722,
    Int.ofNat 1774565735, Int.negSucc 90775558780, Int.negSucc 36831415599, Int.ofNat 85920584719, Int.ofNat 60887342914, Int.negSucc 51303903337, Int.negSucc 61222701273, Int.ofNat 11020714478,
    Int.ofNat 41998962042, Int.ofNat 16246235572, Int.negSucc 12500353432, Int.negSucc 16409292099, Int.negSucc 5892228497, Int.ofNat 2137195802, Int.ofNat 3699931900, Int.ofNat 2146571055,
    Int.ofNat 596182707, Int.negSucc 20633483, Int.negSucc 121939506, Int.negSucc 77080886, Int.negSucc 28861175, Int.negSucc 9322146, Int.negSucc 2103385, Int.negSucc 465351,
    Int.negSucc 71954, Int.negSucc 11041, Int.negSucc 1086, Int.negSucc 20, Int.ofNat 44, Int.ofNat 12, Int.ofNat 5, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24126152132, Int.negSucc 55091827256, Int.ofNat 49444632024, Int.negSucc 55826525581, Int.ofNat 51906364974, Int.negSucc 55035950543, Int.ofNat 52261359792, Int.negSucc 48427469247,
    Int.ofNat 45430150794, Int.negSucc 31347394900, Int.ofNat 27491568626, Int.negSucc 3558223297, Int.ofNat 1855958150, Int.ofNat 24169795488, Int.negSucc 16234457734, Int.ofNat 32084242066,
    Int.negSucc 12097636478, Int.ofNat 17286683522, Int.negSucc 4811492839, Int.ofNat 18009052344, Int.negSucc 32886996053, Int.ofNat 36741507346, Int.negSucc 27461784283, Int.negSucc 44116889986,
    Int.ofNat 88755718844, Int.negSucc 112388194386, Int.ofNat 15943555531, Int.ofNat 108971494709, Int.negSucc 142976026150, Int.ofNat 63116517128, Int.ofNat 115766708936, Int.negSucc 138764648845,
    Int.ofNat 25367723490, Int.ofNat 88849198469, Int.negSucc 112536147811, Int.negSucc 26117796149, Int.ofNat 69891175169, Int.negSucc 18114771790, Int.ofNat 23265276044, Int.ofNat 62979937168,
    Int.negSucc 70742820773, Int.negSucc 100289534603, Int.ofNat 58104810302, Int.ofNat 106683192554, Int.negSucc 18283902133, Int.negSucc 81191176107, Int.negSucc 18061445264, Int.ofNat 41097515368,
    Int.ofNat 32554349728, Int.negSucc 3521493330, Int.negSucc 19252856070, Int.negSucc 11425519234, Int.negSucc 183646105, Int.ofNat 4134987091, Int.ofNat 3108343500, Int.ofNat 1113702163,
    Int.ofNat 115090575, Int.negSucc 138852684, Int.negSucc 109569663, Int.negSucc 45206400, Int.negSucc 15552286, Int.negSucc 3670392, Int.negSucc 846712, Int.negSucc 134952,
    Int.negSucc 21691, Int.negSucc 2318, Int.negSucc 103, Int.ofNat 63, Int.ofNat 21, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 54245837041, Int.ofNat 99210552819, Int.negSucc 106135642999, Int.ofNat 94532040816, Int.negSucc 97488962115, Int.ofNat 82451108585, Int.negSucc 78407906470, Int.ofNat 58812988383,
    Int.negSucc 44400849724, Int.ofNat 21225119462, Int.ofNat 4843087966, Int.negSucc 25949481428, Int.ofNat 59682696643, Int.negSucc 67908138039, Int.ofNat 98563194258, Int.negSucc 83352876105,
    Int.ofNat 96374320454, Int.negSucc 57661369367, Int.ofNat 40156894580, Int.ofNat 7180794904, Int.negSucc 58185830581, Int.ofNat 84352263662, Int.negSucc 129143463028, Int.ofNat 78184806456,
    Int.negSucc 27762991050, Int.negSucc 87508233389, Int.ofNat 157592560774, Int.negSucc 101901650539, Int.ofNat 1122935210, Int.ofNat 149993550345, Int.negSucc 131516851376, Int.negSucc 2160826404,
    Int.ofNat 103293670529, Int.negSucc 117311510349, Int.negSucc 31011543133, Int.ofNat 86984576609, Int.negSucc 31839282947, Int.ofNat 2741783718, Int.ofNat 92859671618, Int.negSucc 40228548482,
    Int.negSucc 132618777121, Int.ofNat 16701716665, Int.ofNat 124930588671, Int.ofNat 24187578084, Int.negSucc 79447139068, Int.negSucc 49255228761, Int.ofNat 26520677031, Int.ofNat 45770503669,
    Int.ofNat 10967552819, Int.negSucc 18484579852, Int.negSucc 17454800517, Int.negSucc 4001582162, Int.ofNat 3930067791, Int.ofNat 4125381048, Int.ofNat 1833343414, Int.ofNat 359884851,
    Int.negSucc 134535853, Int.negSucc 147334394, Int.negSucc 67760288, Int.negSucc 24876673, Int.negSucc 6142334, Int.negSucc 1476282, Int.negSucc 242225, Int.negSucc 40622,
    Int.negSucc 4607, Int.negSucc 290, Int.ofNat 80, Int.ofNat 37, Int.ofNat 19, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7880295919, Int.ofNat 18213530720, Int.negSucc 23239788375, Int.ofNat 36159128802, Int.negSucc 45019237088, Int.ofNat 70460327131, Int.negSucc 78017955013, Int.ofNat 115409081692,
    Int.negSucc 113898829834, Int.ofNat 157277264764, Int.negSucc 136531673476, Int.ofNat 172530458408, Int.negSucc 124183775357, Int.ofNat 134517422713, Int.negSucc 61758722579, Int.ofNat 33861909249,
    Int.ofNat 37753680511, Int.negSucc 94159195553, Int.ofNat 118800309300, Int.negSucc 162702441459, Int.ofNat 103791321377, Int.negSucc 84421205423, Int.negSucc 31251177674, Int.ofNat 102956207238,
    Int.negSucc 146072816114, Int.ofNat 145808253607, Int.negSucc 11999167601, Int.negSucc 81295458761, Int.ofNat 163503298044, Int.negSucc 102417131707, Int.negSucc 46934477633, Int.ofNat 118399991503,
    Int.negSucc 105496168137, Int.negSucc 41251908252, Int.ofNat 93119419702, Int.negSucc 33868604014, Int.negSucc 5987796522, Int.ofNat 98747671271, Int.negSucc 20522249597, Int.negSucc 133311188295,
    Int.negSucc 17151073328, Int.ofNat 112656409392, Int.ofNat 60274530288, Int.negSucc 54785179155, Int.negSucc 73005739168, Int.negSucc 662246610, Int.ofNat 51567758219, Int.ofNat 29227430270,
    Int.negSucc 13012911915, Int.negSucc 22925636116, Int.negSucc 9218887180, Int.ofNat 2807655332, Int.ofNat 5039825199, Int.ofNat 2749788906, Int.ofNat 743941530, Int.negSucc 93427414,
    Int.negSucc 186948520, Int.negSucc 97274279, Int.negSucc 38185066, Int.negSucc 9865113, Int.negSucc 2468362, Int.negSucc 416548, Int.negSucc 72676, Int.negSucc 8613,
    Int.negSucc 664, Int.ofNat 83, Int.ofNat 59, Int.ofNat 33, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 106296536722, Int.negSucc 165596854744, Int.ofNat 212374094814, Int.negSucc 163693508392, Int.ofNat 208479734006, Int.negSucc 154700970892, Int.ofNat 191554274586, Int.negSucc 129234794123,
    Int.ofNat 148284995432, Int.negSucc 77369809902, Int.ofNat 68101644247, Int.ofNat 2891965833, Int.negSucc 43702982616, Int.ofNat 93310259452, Int.negSucc 151146458099, Int.ofNat 148883701759,
    Int.negSucc 188535749697, Int.ofNat 116284720445, Int.negSucc 101664098204, Int.negSucc 11351579476, Int.ofNat 73375000303, Int.negSucc 137491301502, Int.ofNat 172012328907, Int.negSucc 103150178097,
    Int.ofNat 43515683672, Int.ofNat 92030700883, Int.negSucc 147184578063, Int.ofNat 131127936993, Int.negSucc 35636338870, Int.negSucc 96640831226, Int.ofNat 128795068621, Int.negSucc 77373003374,
    Int.negSucc 64199967885, Int.ofNat 95155933080, Int.negSucc 30562115875, Int.negSucc 7983906896, Int.ofNat 99433403880, Int.negSucc 17044302857, Int.negSucc 120514379240, Int.negSucc 31615024627,
    Int.ofNat 82127782100, Int.ofNat 79035060506, Int.negSucc 14878744669, Int.negSucc 82775555224, Int.negSucc 35525007814, Int.ofNat 47584371459, Int.ofNat 48454028719, Int.negSucc 2745735144,
    Int.negSucc 26755355248, Int.negSucc 15434575223, Int.ofNat 597978911, Int.ofNat 5667484444, Int.ofNat 3824030998, Int.ofNat 1287112885, Int.ofNat 1131271, Int.negSucc 223022983,
    Int.negSucc 133866797, Int.negSucc 56297395, Int.negSucc 15216700, Int.negSucc 3960437, Int.negSucc 686904, Int.negSucc 124416, Int.negSucc 15254, Int.negSucc 1345,
    Int.ofNat 53, Int.ofNat 88, Int.ofNat 54, Int.ofNat 7, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4967736489, Int.ofNat 20626046647, Int.negSucc 1462451289, Int.negSucc 479524040, Int.ofNat 23753224464, Int.negSucc 42027274988, Int.ofNat 63770896520, Int.negSucc 99530717603,
    Int.ofNat 111230655083, Int.negSucc 159272325611, Int.ofNat 149039198854, Int.negSucc 194214866841, Int.ofNat 150288041425, Int.negSucc 169236113120, Int.ofNat 90374494607, Int.negSucc 65040140884,
    Int.negSucc 24766241333, Int.ofNat 83061566635, Int.negSucc 131212778909, Int.ofNat 169837356892, Int.negSucc 128049893994, Int.ofNat 92571702151, Int.ofNat 14931830230, Int.negSucc 92157137801,
    Int.ofNat 144259429946, Int.negSucc 133626906058, Int.ofNat 51434567985, Int.ofNat 59540460449, Int.negSucc 126365331596, Int.ofNat 107288894834, Int.negSucc 33223336975, Int.negSucc 100965696942,
    Int.ofNat 91853909563, Int.negSucc 11369942259, Int.negSucc 12187117409, Int.ofNat 102248133186, Int.negSucc 21323852540, Int.negSucc 114770009180, Int.negSucc 28967091653, Int.ofNat 53264517664,
    Int.ofNat 79526154234, Int.ofNat 26987188295, Int.negSucc 78011536197, Int.negSucc 70971834168, Int.ofNat 34515243072, Int.ofNat 65669781233, Int.ofNat 11243864565, Int.negSucc 28181649881,
    Int.negSucc 22012740099, Int.negSucc 2688493707, Int.ofNat 5842495729, Int.ofNat 4984866140, Int.ofNat 1991223412, Int.ofNat 163390379, Int.negSucc 248742291, Int.negSucc 176795767,
    Int.negSucc 79795194, Int.negSucc 22556698, Int.negSucc 6101428, Int.negSucc 1086937, Int.negSucc 204059, Int.negSucc 25719, Int.negSucc 2495, Int.negSucc 36,
    Int.ofNat 123, Int.ofNat 83, Int.ofNat 14, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88216344297, Int.ofNat 146301201436, Int.negSucc 177100524163, Int.ofNat 146909494552, Int.negSucc 176311658427, Int.ofNat 143442722917, Int.negSucc 165870349021, Int.ofNat 126997298743,
    Int.negSucc 133707821563, Int.ofNat 86991710679, Int.negSucc 69334669679, Int.ofNat 18209479943, Int.ofNat 24644610439, Int.negSucc 67339006330, Int.ofNat 118471569410, Int.negSucc 131145792884,
    Int.ofNat 154415455879, Int.negSucc 120021960899, Int.ofNat 83360630700, Int.negSucc 15125163379, Int.negSucc 62333041879, Int.ofNat 108640172908, Int.negSucc 138614160769, Int.ofNat 110096480247,
    Int.negSucc 27838246948, Int.negSucc 36608296062, Int.ofNat 124334116777, Int.negSucc 115345308603, Int.ofNat 34322777162, Int.ofNat 14152971811, Int.negSucc 126226089127, Int.ofNat 77415558966,
    Int.ofNat 33548437346, Int.negSucc 18854342142, Int.ofNat 95555964406, Int.negSucc 24025008197, Int.negSucc 123113964228, Int.negSucc 19435149311, Int.ofNat 42544588029, Int.ofNat 69378987122,
    Int.ofNat 57305916130, Int.negSucc 64116710428, Int.negSucc 100064449712, Int.ofNat 16048271932, Int.ofNat 78658074018, Int.ofNat 26917985735, Int.negSucc 27046167052, Int.negSucc 28231961719,
    Int.negSucc 6825724317, Int.ofNat 5468397818, Int.ofNat 6139791252, Int.ofNat 2834655498, Int.ofNat 400919642, Int.negSucc 257058155, Int.negSucc 224366924, Int.negSucc 108835408,
    Int.negSucc 32154405, Int.negSucc 9030475, Int.negSucc 1651295, Int.negSucc 320938, Int.negSucc 41424, Int.negSucc 4308, Int.negSucc 219, Int.ofNat 161,
    Int.ofNat 120, Int.ofNat 24, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13150161200, Int.negSucc 12288815927, Int.ofNat 19973611091, Int.ofNat 1760836605, Int.ofNat 813834923, Int.ofNat 29398483381, Int.negSucc 30720392692, Int.ofNat 67507172261,
    Int.negSucc 70641005773, Int.ofNat 106550653720, Int.negSucc 107568335510, Int.ofNat 127754006065, Int.negSucc 121155870861, Int.ofNat 106979592231, Int.negSucc 89058509693, Int.ofNat 32105692324,
    Int.negSucc 7374264528, Int.negSucc 69056077592, Int.ofNat 84590467326, Int.negSucc 119451657819, Int.ofNat 109922375415, Int.negSucc 50113180099, Int.ofNat 25856399357, Int.ofNat 84859431194,
    Int.negSucc 84986553321, Int.ofNat 98733177075, Int.negSucc 70727138193, Int.negSucc 61069206175, Int.ofNat 45439001442, Int.negSucc 103790907478, Int.ofNat 54133673941, Int.ofNat 90503399036,
    Int.negSucc 22428213627, Int.ofNat 62422653699, Int.negSucc 23934764164, Int.negSucc 134769327839, Int.negSucc 10822279671, Int.ofNat 54797240787, Int.ofNat 58315896005, Int.ofNat 67179445603,
    Int.negSucc 49459881339, Int.negSucc 117880580364, Int.negSucc 2351795359, Int.ofNat 86509977725, Int.ofNat 41764365621, Int.negSucc 23891278108, Int.negSucc 33462449899, Int.negSucc 11389902058,
    Int.ofNat 4559038225, Int.ofNat 7193096456, Int.ofNat 3771183468, Int.ofNat 710601041, Int.negSucc 242395229, Int.negSucc 274041248, Int.negSucc 142985097, Int.negSucc 44103638,
    Int.negSucc 12846893, Int.negSucc 2409637, Int.negSucc 484361, Int.negSucc 63890, Int.negSucc 6999, Int.negSucc 527, Int.ofNat 193, Int.ofNat 163,
    Int.ofNat 40, Int.ofNat 22, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 47055292120, Int.negSucc 98562304491, Int.ofNat 93709886780, Int.negSucc 101065204263, Int.ofNat 90936561240, Int.negSucc 102991166773, Int.ofNat 81265416993, Int.negSucc 98156449300,
    Int.ofNat 58355401788, Int.negSucc 78307554190, Int.ofNat 17592020347, Int.negSucc 37056488384, Int.negSucc 36934022736, Int.ofNat 22252359751, Int.negSucc 84653076201, Int.ofNat 78194614307,
    Int.negSucc 90157084250, Int.ofNat 93834550537, Int.negSucc 28811598916, Int.ofNat 43774927022, Int.ofNat 67337516284, Int.negSucc 43200680137, Int.ofNat 98315262070, Int.negSucc 81485710304,
    Int.negSucc 1639217355, Int.negSucc 20938216677, Int.negSucc 111402822967, Int.ofNat 54013469862, Int.negSucc 27389830048, Int.ofNat 32387217130, Int.ofNat 123499832797, Int.negSucc 22144440985,
    Int.ofNat 1417555709, Int.negSucc 24949469019, Int.negSucc 130313856652, Int.negSucc 3187203736, Int.ofNat 81731338565, Int.ofNat 51400126684, Int.ofNat 54772422493, Int.negSucc 41070862716,
    Int.negSucc 122251594498, Int.negSucc 15306992914, Int.ofNat 89555015901, Int.ofNat 53389246486, Int.negSucc 19815385409, Int.negSucc 37301611376, Int.negSucc 15828831148, Int.ofNat 3253224631,
    Int.ofNat 8065689931, Int.ofNat 4733948182, Int.ofNat 1076137864, Int.negSucc 202479354, Int.negSucc 322752038, Int.negSucc 181120824, Int.negSucc 58239934, Int.negSucc 17574967,
    Int.negSucc 3378732, Int.negSucc 701811, Int.negSucc 94520, Int.negSucc 10770, Int.negSucc 988, Int.ofNat 209, Int.ofNat 205, Int.ofNat 63,
    Int.ofNat 36, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19461365294, Int.negSucc 24268935730, Int.negSucc 35202847052, Int.negSucc 30857078423, Int.negSucc 23617856117, Int.negSucc 43131139638, Int.negSucc 3463893055, Int.negSucc 58238211183,
    Int.ofNat 24477895245, Int.negSucc 69765322425, Int.ofNat 55207083178, Int.negSucc 67152217404, Int.ofNat 77275682967, Int.negSucc 39287271363, Int.ofNat 74667867369, Int.ofNat 14654417550,
    Int.ofNat 37016408638, Int.ofNat 70606511511, Int.negSucc 23652670431, Int.ofNat 79791737601, Int.negSucc 66305069758, Int.ofNat 10088648519, Int.negSucc 49287887467, Int.negSucc 84869937309,
    Int.ofNat 14216483010, Int.negSucc 75274904517, Int.ofNat 49645516344, Int.ofNat 60640386318, Int.ofNat 17505143955, Int.ofNat 102694631051, Int.negSucc 24012725825, Int.negSucc 65250313534,
    Int.negSucc 27237159245, Int.negSucc 96883335399, Int.ofNat 7786750367, Int.ofNat 107025079546, Int.ofNat 46599366285, Int.ofNat 25095346326, Int.negSucc 41301064311, Int.negSucc 113485172141,
    Int.negSucc 19301428832, Int.ofNat 88777465380, Int.ofNat 60014144333, Int.negSucc 16128027908, Int.negSucc 39616104361, Int.negSucc 19564353553, Int.ofNat 1794139548, Int.ofNat 8709845910,
    Int.ofNat 5643949168, Int.ofNat 1468155981, Int.negSucc 139730238, Int.negSucc 367371489, Int.negSucc 221429457, Int.negSucc 74080818, Int.negSucc 23130434, Int.negSucc 4553880,
    Int.negSucc 976647, Int.negSucc 134286, Int.negSucc 15772, Int.negSucc 1606, Int.ofNat 196, Int.ofNat 237, Int.ofNat 95, Int.ofNat 59,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20019745606, Int.ofNat 54025722837, Int.negSucc 38271197191, Int.ofNat 57689351836, Int.negSucc 32287524963, Int.ofNat 63396820834, Int.negSucc 20314919876, Int.ofNat 67598150671,
    Int.negSucc 517469584, Int.ofNat 64769979395, Int.ofNat 26670799389, Int.ofNat 48792054258, Int.ofNat 54915491015, Int.ofNat 16936812556, Int.ofNat 69284751169, Int.negSucc 24088616290,
    Int.ofNat 50448833789, Int.negSucc 54982591090, Int.negSucc 7598784564, Int.negSucc 52394009392, Int.negSucc 72413959574, Int.negSucc 11838044860, Int.negSucc 75693941164, Int.ofNat 34720130481,
    Int.ofNat 14338730842, Int.ofNat 41359416161, Int.ofNat 100207522116, Int.ofNat 3659843426, Int.ofNat 33503113946, Int.negSucc 31307068979, Int.negSucc 104367845407, Int.negSucc 24346696482,
    Int.negSucc 38710467786, Int.ofNat 23249826796, Int.ofNat 114814092750, Int.ofNat 37872459794, Int.negSucc 12138721526, Int.negSucc 47093000798, Int.negSucc 93682995144, Int.negSucc 13738346831,
    Int.ofNat 85085495450, Int.ofNat 60759641305, Int.negSucc 13927051923, Int.negSucc 40482424537, Int.negSucc 22100123011, Int.ofNat 476038745, Int.ofNat 9113600745, Int.ofNat 6421100621,
    Int.ofNat 1847388186, Int.negSucc 61663703, Int.negSucc 405204982, Int.negSucc 261527871, Int.negSucc 90810293, Int.negSucc 29297649, Int.negSucc 5901637, Int.negSucc 1305709,
    Int.negSucc 183335, Int.negSucc 22057, Int.negSucc 2366, Int.ofNat 141, Int.ofNat 243, Int.ofNat 138, Int.ofNat 91, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22733974730, Int.ofNat 47975021252, Int.ofNat 43783406544, Int.ofNat 50620879881, Int.ofNat 38220909658, Int.ofNat 54676981001, Int.ofNat 27512164013, Int.ofNat 57287459499,
    Int.ofNat 10513789802, Int.ofNat 53630819900, Int.negSucc 12124353867, Int.ofNat 37659760999, Int.negSucc 35838626749, Int.ofNat 5533319112, Int.negSucc 51157523134, Int.negSucc 37462538286,
    Int.negSucc 46736831771, Int.negSucc 70153449920, Int.negSucc 18270037194, Int.negSucc 60520825907, Int.ofNat 21235551683, Int.ofNat 4423541014, Int.ofNat 43069411518, Int.ofNat 77688557359,
    Int.ofNat 26125642977, Int.ofNat 66808236968, Int.negSucc 15213674669, Int.negSucc 42854300090, Int.negSucc 37009494473, Int.negSucc 95306463648, Int.negSucc 10095106488, Int.ofNat 23864519409,
    Int.ofNat 37307415073, Int.ofNat 97417747197, Int.ofNat 21044383810, Int.negSucc 45647909046, Int.negSucc 52050132908, Int.negSucc 66206688069, Int.negSucc 976452414, Int.ofNat 78849761069,
    Int.ofNat 55709455988, Int.negSucc 13750549581, Int.negSucc 40066372671, Int.negSucc 23108729084, Int.negSucc 427710047, Int.ofNat 9293549168, Int.ofNat 6995308507, Int.ofNat 2170592146,
    Int.ofNat 20032931, Int.negSucc 434368511, Int.negSucc 298692553, Int.negSucc 107322917, Int.negSucc 35726463, Int.negSucc 7356197, Int.negSucc 1677418, Int.negSucc 240621,
    Int.negSucc 29530, Int.negSucc 3222, Int.ofNat 33, Int.ofNat 210, Int.ofNat 192, Int.ofNat 134, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9158273561, Int.negSucc 19838067646, Int.ofNat 16055833532, Int.negSucc 23595040369, Int.ofNat 8992378808, Int.negSucc 30472899751, Int.negSucc 3438380739, Int.negSucc 38817949059,
    Int.negSucc 21159259727, Int.negSucc 45443862214, Int.negSucc 41779915788, Int.negSucc 45601346886, Int.negSucc 58605895332, Int.negSucc 34413914429, Int.negSucc 60165594636, Int.negSucc 10489139959,
    Int.negSucc 34863743216, Int.ofNat 19458935572, Int.ofNat 16461210322, Int.ofNat 39540855967, Int.ofNat 66062753503, Int.ofNat 33170423955, Int.ofNat 65246301129, Int.ofNat 240493921,
    Int.negSucc 6175570136, Int.negSucc 32656106692, Int.negSucc 79965368129, Int.negSucc 29656462992, Int.negSucc 45608626380, Int.ofNat 12608637368, Int.ofNat 66011152820, Int.ofNat 40656645773,
    Int.ofNat 58863691551, Int.negSucc 1992661666, Int.negSucc 65954156038, Int.negSucc 50060955069, Int.negSucc 35382837924, Int.ofNat 14585431525, Int.ofNat 69940408084, Int.ofNat 45816158011,
    Int.negSucc 15425293245, Int.negSucc 38508707228, Int.negSucc 22481882482, Int.negSucc 734159620, Int.ofNat 9279601713, Int.ofNat 7315369143, Int.ofNat 2398028046, Int.ofNat 91698208,
    Int.negSucc 453937374, Int.negSucc 330164541, Int.negSucc 122331162, Int.negSucc 41955068, Int.negSucc 8821465, Int.negSucc 2071082, Int.negSucc 303636, Int.negSucc 37924,
    Int.negSucc 4107, Int.negSucc 129, Int.ofNat 123, Int.ofNat 256, Int.ofNat 190, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19960583007, Int.negSucc 50644102327, Int.negSucc 39512479221, Int.negSucc 51921505199, Int.negSucc 37845850412, Int.negSucc 53283597747, Int.negSucc 33678895442, Int.negSucc 52206622385,
    Int.negSucc 25312539449, Int.negSucc 44903289260, Int.negSucc 11460767098, Int.negSucc 27325796084, Int.ofNat 7193084709, Int.ofNat 1993267882, Int.ofNat 26206311267, Int.ofNat 37221475458,
    Int.ofNat 36991064627, Int.ofNat 61594922328, Int.ofNat 30350891606, Int.ofNat 52349791680, Int.ofNat 4808537115, Int.ofNat 1333251069, Int.negSucc 25357929188, Int.negSucc 58511044589,
    Int.negSucc 34081742877, Int.negSucc 61447930209, Int.negSucc 6996268653, Int.ofNat 13818633991, Int.ofNat 31350054668, Int.ofNat 72960394121, Int.ofNat 28437284171, Int.ofNat 12708601300,
    Int.negSucc 23703721380, Int.negSucc 68244323572, Int.negSucc 38535331087, Int.negSucc 6121933812, Int.ofNat 28016724540, Int.ofNat 58186248555, Int.ofNat 32709448454, Int.negSucc 18157267027,
    Int.negSucc 35875554894, Int.negSucc 20339062495, Int.negSucc 396992035, Int.ofNat 9098601790, Int.ofNat 7354485251, Int.ofNat 2500795754, Int.ofNat 140677139, Int.negSucc 463835613,
    Int.negSucc 353478412, Int.negSucc 134524628, Int.negSucc 47459546, Int.negSucc 10179795, Int.negSucc 2457954, Int.negSucc 368384, Int.negSucc 46783, Int.negSucc 4949,
    Int.negSucc 337, Int.negSucc 25, Int.ofNat 328, Int.ofNat 260, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6418249345, Int.ofNat 369964083, Int.negSucc 10803460291, Int.ofNat 3259468721, Int.negSucc 4541913789, Int.ofNat 8919132622, Int.ofNat 6203303124, Int.ofNat 16798215566,
    Int.ofNat 21046951786, Int.ofNat 25367282219, Int.ofNat 37735781953, Int.ofNat 31616943179, Int.ofNat 50840438055, Int.ofNat 31244702310, Int.ofNat 51703631725, Int.ofNat 20432064003,
    Int.ofNat 31967473127, Int.negSucc 435022373, Int.negSucc 7812686967, Int.negSucc 22913022136, Int.negSucc 48544704159, Int.negSucc 31489995719, Int.negSucc 55818385061, Int.negSucc 14535377788,
    Int.negSucc 10536957819, Int.ofNat 18518880511, Int.ofNat 49942096330, Int.ofNat 33717668407, Int.ofNat 48100405959, Int.ofNat 5226712798, Int.negSucc 24705174784, Int.negSucc 35472180954,
    Int.negSucc 53805008369, Int.negSucc 19646393711, Int.ofNat 16881244524, Int.ofNat 35440533632, Int.ofNat 43938388307, Int.ofNat 18429383505, Int.negSucc 20821294836, Int.negSucc 32193103922,
    Int.negSucc 16998577284, Int.ofNat 484209449, Int.ofNat 8763929840, Int.ofNat 7112271728, Int.ofNat 2466285033, Int.ofNat 158281651, Int.negSucc 464533915, Int.negSucc 366760595,
    Int.negSucc 142755050, Int.negSucc 51724038, Int.negSucc 11306775, Int.negSucc 2804262, Int.negSucc 429660, Int.negSucc 55490, Int.negSucc 5684, Int.negSucc 573,
    Int.negSucc 234, Int.ofNat 403, Int.ofNat 341, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13513232968, Int.ofNat 42682889731, Int.ofNat 27147310392, Int.ofNat 43765436755, Int.ofNat 27206474989, Int.ofNat 44998612611, Int.ofNat 26296723087, Int.ofNat 44430234527,
    Int.ofNat 22992847810, Int.ofNat 39158122003, Int.ofNat 15737911636, Int.ofNat 26063942608, Int.ofNat 3792042469, Int.ofNat 3807887374, Int.negSucc 11245262747, Int.negSucc 23904415587,
    Int.negSucc 24110239052, Int.negSucc 45677892516, Int.negSucc 26666974290, Int.negSucc 45105193669, Int.negSucc 12976282487, Int.negSucc 13491449246, Int.ofNat 12239394903, Int.ofNat 32107404429,
    Int.ofNat 29626610338, Int.ofNat 48748139021, Int.ofNat 17945184424, Int.ofNat 9728901804, Int.negSucc 17246030096, Int.negSucc 42072308786, Int.negSucc 32977284573, Int.negSucc 29288263029,
    Int.ofNat 898831854, Int.ofNat 30308289047, Int.ofNat 35172525250, Int.ofNat 28375897639, Int.ofNat 5085386315, Int.negSucc 22339467087, Int.negSucc 27538627436, Int.negSucc 12919092848,
    Int.ofNat 1693597341, Int.ofNat 8275206209, Int.ofNat 6613770776, Int.ofNat 2300442411, Int.ofNat 141870132, Int.negSucc 456695586, Int.negSucc 368951458, Int.negSucc 146211652,
    Int.negSucc 54319038, Int.negSucc 12089641, Int.negSucc 3075891, Int.negSucc 481689, Int.negSucc 63328, Int.negSucc 6269, Int.negSucc 805, Int.negSucc 487,
    Int.ofNat 477, Int.ofNat 430, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 7516900045, Int.ofNat 4330233829, Int.ofNat 13531733012, Int.ofNat 2442357858, Int.ofNat 8875089965, Int.negSucc 1389743770, Int.ofNat 773782011, Int.negSucc 7070330420,
    Int.negSucc 10690110693, Int.negSucc 13942971136, Int.negSucc 24191483565, Int.negSucc 20290267827, Int.negSucc 36178643892, Int.negSucc 23104296818, Int.negSucc 40613313264, Int.negSucc 18818444922,
    Int.negSucc 30940334412, Int.negSucc 5681648452, Int.negSucc 5462623550, Int.ofNat 12658407052, Int.ofNat 25814911495, Int.ofNat 25384079555, Int.ofNat 40752599179, Int.ofNat 19726632619,
    Int.ofNat 21012892461, Int.negSucc 5243229004, Int.negSucc 20729277174, Int.negSucc 27824242505, Int.negSucc 37894620373, Int.negSucc 18752699755, Int.negSucc 3884473458, Int.ofNat 16736331027,
    Int.ofNat 33242279821, Int.ofNat 28043983465, Int.ofNat 13354474742, Int.negSucc 5531903495, Int.negSucc 22014697427, Int.negSucc 22129722512, Int.negSucc 8621481334, Int.ofNat 2957672645,
    Int.ofNat 7627406892, Int.ofNat 5906066245, Int.ofNat 2026360843, Int.ofNat 95425356, Int.negSucc 440922059, Int.negSucc 359922319, Int.negSucc 144550366, Int.negSucc 54971681,
    Int.negSucc 12445641, Int.negSucc 3243854, Int.negSucc 518997, Int.negSucc 69560, Int.negSucc 6692, Int.negSucc 1001, Int.negSucc 756, Int.ofNat 543,
    Int.ofNat 521, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9167068128, Int.negSucc 29319821992, Int.negSucc 18542262632, Int.negSucc 30568764981, Int.negSucc 18972251375, Int.negSucc 32455046444, Int.negSucc 19022778750, Int.negSucc 33659648811,
    Int.negSucc 17679661104, Int.negSucc 32119884056, Int.negSucc 13669801853, Int.negSucc 25381649812, Int.negSucc 5994372353, Int.negSucc 11767331897, Int.ofNat 5017454144, Int.ofNat 7491896916,
    Int.ofNat 16430261501, Int.ofNat 26086263638, Int.ofNat 22372232667, Int.ofNat 33132379260, Int.ofNat 16553611663, Int.ofNat 19723421026, Int.negSucc 1589208920, Int.negSucc 9434332900,
    Int.negSucc 21008632789, Int.negSucc 30798227629, Int.negSucc 22974002591, Int.negSucc 19836508939, Int.negSucc 477792777, Int.ofNat 14419500074, Int.ofNat 23769634539, Int.ofNat 27455233582,
    Int.ofNat 16836430069, Int.ofNat 862986033, Int.negSucc 12303895139, Int.negSucc 19711603158, Int.negSucc 16355969873, Int.negSucc 4602983878, Int.ofNat 4014705845, Int.ofNat 6824434759,
    Int.ofNat 5052839241, Int.ofNat 1679610917, Int.ofNat 28469815, Int.negSucc 417694750, Int.negSucc 340476958, Int.negSucc 137948953, Int.negSucc 53612349, Int.negSucc 12336250,
    Int.negSucc 3289362, Int.negSucc 537371, Int.negSucc 73544, Int.negSucc 6962, Int.negSucc 1128, Int.negSucc 1007, Int.ofNat 594, Int.ofNat 608,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8627425568, Int.negSucc 4670525971, Int.negSucc 16367353980, Int.negSucc 3343993861, Int.negSucc 13551896100, Int.negSucc 593653224, Int.negSucc 8442997966, Int.ofNat 3641399371,
    Int.negSucc 770836262, Int.ofNat 9104861314, Int.ofNat 9075106690, Int.ofNat 14825773651, Int.ofNat 19312482031, Int.ofNat 18791065873, Int.ofNat 26295146974, Int.ofNat 18136600832,
    Int.ofNat 25215900663, Int.ofNat 10468958261, Int.ofNat 12958635594, Int.negSucc 3520581822, Int.negSucc 7332047858, Int.negSucc 17596014909, Int.negSucc 23772783465, Int.negSucc 21285430452,
    Int.negSucc 21759290778, Int.negSucc 8102880872, Int.ofNat 450613685, Int.ofNat 13520403805, Int.ofNat 21735819449, Int.ofNat 21681293827, Int.ofNat 16694311502, Int.ofNat 5099195082,
    Int.negSucc 7637590670, Int.negSucc 14987777132, Int.negSucc 15839579771, Int.negSucc 10728826375, Int.negSucc 1258522623, Int.ofNat 4674738666, Int.ofNat 5890409182, Int.ofNat 4127078791,
    Int.ofNat 1301497669, Int.negSucc 46329573, Int.negSucc 387514507, Int.negSucc 312242949, Int.negSucc 127076127, Int.negSucc 50386731, Int.negSucc 11773927, Int.negSucc 3207266,
    Int.negSucc 534654, Int.negSucc 74835, Int.negSucc 7098, Int.negSucc 1166, Int.negSucc 1198, Int.ofNat 624, Int.ofNat 683, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7469687575, Int.ofNat 14953226702, Int.ofNat 15208761427, Int.ofNat 16200550798, Int.ofNat 15886200247, Int.ofNat 18374561189, Int.ofNat 16555129359, Int.ofNat 20735749101,
    Int.ofNat 16469222890, Int.ofNat 22011876226, Int.ofNat 14583785169, Int.ofNat 20459286743, Int.ofNat 9824265325, Int.ofNat 14389888797, Int.ofNat 1756512905, Int.ofNat 3388397248,
    Int.negSucc 8383484105, Int.negSucc 10058807935, Int.negSucc 16896415057, Int.negSucc 19852772086, Int.negSucc 18373283116, Int.negSucc 18693289459, Int.negSucc 9233479962, Int.negSucc 4485061946,
    Int.ofNat 7048678847, Int.ofNat 13596119326, Int.ofNat 18498030230, Int.ofNat 19017495303, Int.ofNat 13480832534, Int.ofNat 5253079109, Int.negSucc 4141544675, Int.negSucc 11672818386,
    Int.negSucc 14185682728, Int.negSucc 11166982283, Int.negSucc 5767893349, Int.ofNat 1174871931, Int.ofNat 4854398169, Int.ofNat 4873310526, Int.ofNat 3202432198, Int.ofNat 931846967,
    Int.negSucc 116135812, Int.negSucc 351148226, Int.negSucc 277470409, Int.negSucc 112981973, Int.negSucc 45630495, Int.negSucc 10819800, Int.negSucc 3006995, Int.negSucc 511169,
    Int.negSucc 73264, Int.negSucc 7112, Int.negSucc 1108, Int.negSucc 1299, Int.ofNat 632, Int.ofNat 738, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7595394673, Int.ofNat 8551872361, Int.ofNat 14812085138, Int.ofNat 7614775262, Int.ofNat 13543460155, Int.ofNat 5600803621, Int.ofNat 11028985357, Int.ofNat 2312971045,
    Int.ofNat 6838810466, Int.negSucc 2314849720, Int.ofNat 780524800, Int.negSucc 7911857468, Int.negSucc 6615270173, Int.negSucc 13317888949, Int.negSucc 13597222328, Int.negSucc 16437427084,
    Int.negSucc 17155925949, Int.negSucc 14755287691, Int.negSucc 14149027790, Int.negSucc 6905989855, Int.negSucc 3875309310, Int.ofNat 5090872684, Int.ofNat 9237236172, Int.ofNat 14866750757,
    Int.ofNat 16273662400, Int.ofNat 14848835796, Int.ofNat 10572907790, Int.ofNat 3632355200, Int.negSucc 3503735543, Int.negSucc 9269440529, Int.negSucc 11816826228, Int.negSucc 11081087955,
    Int.negSucc 6551670408, Int.negSucc 1872124519, Int.ofNat 2638095094, Int.ofNat 4579868800, Int.ofNat 3839261943, Int.ofNat 2344266639, Int.ofNat 602908121, Int.negSucc 170646255,
    Int.negSucc 309846276, Int.negSucc 238765448, Int.negSucc 96934050, Int.negSucc 39812559, Int.negSucc 9572871, Int.negSucc 2710778, Int.negSucc 469659, Int.negSucc 68976,
    Int.negSucc 7002, Int.negSucc 965, Int.negSucc 1293, Int.ofNat 614, Int.ofNat 767, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4615338641, Int.negSucc 4871180853, Int.negSucc 9620648399, Int.negSucc 5879946034, Int.negSucc 10719150369, Int.negSucc 7784037395, Int.negSucc 12282809119, Int.negSucc 10275050097,
    Int.negSucc 13823941877, Int.negSucc 12719637890, Int.negSucc 14548721420, Int.negSucc 14071548118, Int.negSucc 13413779619, Int.negSucc 12995855246, Int.negSucc 9451839121, Int.negSucc 8411650997,
    Int.negSucc 2462086954, Int.negSucc 498146995, Int.ofNat 6117613759, Int.ofNat 8304408393, Int.ofNat 12860370634, Int.ofNat 13474826199, Int.ofNat 13598905559, Int.ofNat 10973127739,
    Int.ofNat 6645291114, Int.ofNat 1457505648, Int.negSucc 4062905131, Int.negSucc 8017492441, Int.negSucc 10280183309, Int.negSucc 9372485389, Int.negSucc 7040813226, Int.negSucc 2691040000,
    Int.ofNat 771111611, Int.ofNat 3230911786, Int.ofNat 3961736394, Int.ofNat 2859788727, Int.ofNat 1602030692, Int.ofNat 335537929, Int.negSucc 203844671, Int.negSucc 265412181,
    Int.negSucc 198793789, Int.negSucc 80233861, Int.negSucc 33460016, Int.negSucc 8153334, Int.negSucc 2349591, Int.negSucc 414749, Int.negSucc 62414, Int.negSucc 6748,
    Int.negSucc 762, Int.negSucc 1180, Int.ofNat 573, Int.ofNat 767, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5772466609, Int.negSucc 11996075077, Int.negSucc 11491140915, Int.negSucc 11644388065, Int.negSucc 11234561022, Int.negSucc 10775755232, Int.negSucc 10498767372, Int.negSucc 9093385233,
    Int.negSucc 8871349753, Int.negSucc 6262298306, Int.negSucc 5932023355, Int.negSucc 2099085004, Int.negSucc 1512241098, Int.ofNat 3134411011, Int.ofNat 3929028593, Int.ofNat 8426136653,
    Int.ofNat 8992572220, Int.ofNat 11957912817, Int.ofNat 11484286762, Int.ofNat 11677277755, Int.ofNat 9443164489, Int.ofNat 6666600147, Int.ofNat 2926580871, Int.negSucc 1314805988,
    Int.negSucc 4771168862, Int.negSucc 7771793821, Int.negSucc 8546557126, Int.negSucc 8356428594, Int.negSucc 5855619749, Int.negSucc 3231518805, Int.ofNat 29243397, Int.ofNat 2207033273,
    Int.ofNat 3161614368, Int.ofNat 3153368649, Int.ofNat 1997024589, Int.ofNat 1004534900, Int.ofNat 138150161, Int.negSucc 214482777, Int.negSucc 220074577, Int.negSucc 159995482,
    Int.negSucc 64049538, Int.negSucc 27081099, Int.negSucc 6683830, Int.negSucc 1957871, Int.negSucc 352082, Int.negSucc 54244, Int.negSucc 6329, Int.negSucc 530,
    Int.negSucc 978, Int.ofNat 515, Int.ofNat 738, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1234401406, Int.negSucc 5269201989, Int.negSucc 2107281079, Int.negSucc 4666742336, Int.negSucc 1013178543, Int.negSucc 3400850039, Int.ofNat 817246746, Int.negSucc 1403685478,
    Int.ofNat 3307868879, Int.ofNat 1288480434, Int.ofNat 6188688872, Int.ofNat 4381109059, Int.ofNat 8881007212, Int.ofNat 7187786836, Int.ofNat 10474422370, Int.ofNat 8655836246,
    Int.ofNat 9936450650, Int.ofNat 7725788159, Int.ofNat 6656137339, Int.ofNat 4067337782, Int.ofNat 1186915943, Int.negSucc 1162266170, Int.negSucc 4368757322, Int.negSucc 5359401061,
    Int.negSucc 7132058749, Int.negSucc 6000177913, Int.negSucc 5533507747, Int.negSucc 2952267628, Int.negSucc 1167136705, Int.ofNat 885097356, Int.ofNat 2152943710, Int.ofNat 2307180892,
    Int.ofNat 2224910749, Int.ofNat 1236071619, Int.ofNat 638693840, Int.ofNat 39653816, Int.negSucc 160914772, Int.negSucc 162738967, Int.negSucc 115941118, Int.negSucc 47416537,
    Int.negSucc 20418181, Int.negSucc 5136968, Int.negSucc 1546078, Int.negSucc 283930, Int.negSucc 44722, Int.negSucc 6111, Int.ofNat 261, Int.negSucc 1243,
    Int.ofNat 445, Int.ofNat 683, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_6_r3_e0_M : List (List Int) := c2_LL_6_r3_e0_p0 ++ c2_LL_6_r3_e0_p1 ++ c2_LL_6_r3_e0_p2 ++ c2_LL_6_r3_e0_p3 ++ c2_LL_6_r3_e0_p4 ++ c2_LL_6_r3_e0_p5 ++ c2_LL_6_r3_e0_p6
private def c2_LL_6_r3_e0 : List (List Int) × Nat := (c2_LL_6_r3_e0_M, 109040562708464973)
private def c2_LL_6_r3 : List (List (List Int) × Nat) := [c2_LL_6_r3_e0]

private def c2_LL_6_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x4c83e1091c03c3f8b8 0x108f81923b60f8589a17 true 0x31f41b9296e210ac520fdd6795e65d1129b6218d37cc207a50caff9f56015ecff60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006469c3c31c2da5ff247728965ae611c121ced668c2a62c1ebd6a3ae10be3ba6c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea34a638004c82e240cc089fe9541a502f5ad4b84e86f9fdc11c889e6c38b4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002063564e6c03a0d34c886108a407fbd357d97f3e9d0327aae5f66baa8555a705dd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a57eb0005457ee63cc0b00b4f6fec9d6b742ce552d390fb0557d48edeff6cd0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004039a887043d40bcdd7ddef2b5fd7b0a0c01c42c99c13a95fce4ffccfcdf4f3578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021a74693e38da6be4abaa65c66ecb5579528fd3ae634e05852bbff209265555800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000416117f6e0ab04946da65881ea508659ed953f3a3210105277a303871fe315ad14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031e4e7ebaecd012615c478d8744ffa3642554b67c4a150aa6de7bcc5392dcd9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027935cea0a20c75981c47cf3727ddb8fc73023f633afa9c37ab9155e605cab0e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292e140c1b2141ff4ef6caa2597186b707e9d2e01778839da9d1e608b44f1b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f903001eab7a49444e984d39f0eda25e2dfcfef6a7fd03dd38d6a3f0a406f4f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152ab3368e0daa8477b4d016e2c017fe0d1e7887ac7cfc23c688a783c77b4cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043731e5a362471eda3e5df3f0ccb973f9ccae2b496b99f864e388c12f46047880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007466159bea12c629dadd8c1730c271ec6ab440b7c7079f8e648b8be6d38f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1c201f22f418e16d62b4720fca3ba98a9e0514f02ab4aa984ccdcf7cbc38200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1372485983b5ccfa11da3fb4f2483a5bbcd7ac33ff1161d30810b7206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e2245444d851b4649b7788c696ebd24acbabf8bb494be43d9da191bbf8318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eb303190f0f56bd3e327975227624f839cea5c14403d4e2c3da25e6810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003452db7f9b0dc6bacd53cc8bf958072160c58be042b60bac678f15d3508c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a446041eae50fbbf8432155a6e61becba8f7da7a9b4f20074070d0f53800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045be80720e919a5a5014c9b6d9319f9c41660a6f7f7d390f652604aba60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010407ca7622d8413cf84ae10730db9ae780b6406c3d15bd8e35b717f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000483331be34b053233e057d0c3ffb871b11df6a8a8d8990049db01eafe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c3b1b0b7f14d5b7811de0afaff77fa14121447756a74b5b0152b180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a83e847b31b30d7ac01779a646586910232096e80d715e01b82fd04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a1a219a0c6af1c32227df9d0f7cc2558e3b620c8e01ed6db8cbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254fba8a4ab3c984cac9cf437322ffb6fb0fdffe98e076991bc9ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dafc638b329db62d0be5b0650e7bd1449f83a3a06ab1fe642bcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c201ba3c49bef67006cd1cfe4fa125205879ccbdbc6ece15b28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d9edcb4e95a94624d4dc4607e48a44a2dfb3ebc8848e7c5fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076e7510bc27fcb102273c3737a5ca5fa6d48ab54782393fefe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003836bd1843e282c0691d9c6c7c84a1bfad64f85475331087c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002501e52d3b53b4aab62d82bd411d202b3654bbd6544129ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138a1dfc42ac1fdc11c25594fb22144fa596cafdfa8ad2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ff00cb77cc46856af02e10824903967696542b550872c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053c1f0765ad961898d2a808b161e405414082731fc660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b16a7f8383e1551019fce81ba6ca5e3e211aad8a59200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001117a6014c419d5d4c3261bea550cfeff1d66f6ff9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e5f6d742bb990ed166d855a2e3f9831a757d85ce400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ccb18a3968533ef624930a68e8a832cc802843c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bf914a29e5d3386a4ade567be39677e0ada57b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ac72a4f3eb7bf270b0e98bad311523eaafc2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000893989981a25763f7162e0938f177457a2758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ea64dbb19d9eef14b7f0574794e6a029f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ba47e509c7cae7a62f946423c9f07c39d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050b62a36a9dc0b1fd0258f7d7314d1e140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aba57b74fb1dd9c635931b1d67233ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002af3813b556a47ebbf5c5d605979d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b89760947a0b7cb2ad5325615f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c831edbec82b41f55e3af7511f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005234f76b44e4759f5317555e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c265c39460e3052757877f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c065247cbc124ffd0e70600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181ff38bf92ffaef63fd 0x1927d98056a11db27ba24e1f4d0940d0070bf50b64a1c1db97e9fad1f698123033a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c03f52da70b5de45bf4270e9e2a53efb9bb6d3e132a623a766937105ce1e9ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108b0588a70a1bf41d6a0c873d41068881ade898a6df5e3f2c55d811c4197c6948a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c9604e10b6e596299d117c686f585a44a4d16175c02b580cdf08a357cb5e433000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032387810fa22a7f6b47f71741b6913144238e4209ed1a96fc5da9c977930c840ba400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f8a1bc8b495bd648a0352b963b520afe3bff30e2bc12503c5c1752ea022b0f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a7c4c79a7441e4de611d41553c7c6bb6e24edd3cdb31fc2f260864f30bb8318200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c82fe52077cdacf46464fd52238bb5e7d1578e501d324de5e98b4dce1b29d280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035eec44caf972e4a0116cd5032c102620f28ca256d1e4025134de6a899311f0b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000305e44e0345ba476a1e6f3c113df71cc49fbc74f750a3e643b1be9e5ca092d8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a156532518da18973dd2bba0faa60afe2a5095e34561fbad8061fbb138b5fb17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2a058e94db0ea8e488afb36a18a0842bcfe04fcc2e9b4a74ccbbe8eb566ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087640d51aa8b58bfc3ac0677756763d3668fe5f8ef5e994db3035fdad484b858000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0139b6a011a772d0f69966668864dc4af0d1a5208d7edd4a7932b83f7122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eee9f6f3dcf50f41be9158d9e896a80c75f2e996f6f8212be8bd09813eb01c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b9c26ec8059e7e3659fcb0098451354043e50d6f0db722128a199b2b8dfe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005270a6c58b9392cdaa4aecd36ea67582e741d218de33f70773dde90a0e8d8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c359cc9526c68dd6c883a91262ed2f80f5897379779c9a48bdc41830c0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a450910fcd885f138f36d902edb80e1c6318b1fc04be3a5f00b0fbbeaa920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d748565f46825f94485363350875083b6c7f363be51eb85c8bbc162e74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98d5202c9fa8c986018cc35edd6646d127766d82c9f4803e78f38732600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000357037af7e4fb6c24c780c2e139544d1fcc66437eafa87870d4a1111a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124c9c931aefafa02d60fdfafbc91473bfbde6dd849c2b250b342996900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0b031c563603c8699150021fe2470e3d787e56fff298039e218d280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bf8753fa63e0a77e090b62cd049fe4979c94cc8f9dfe03f2538f68200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3575afe5d6969c87a90442978c819b4d42a736d6551a025e948480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c08d8fce94615560a9ff327eca34957aea0e366a53e986839fdce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041e256a2843f6ddf425acd19def2918da9fd3c8d5cb94c95ec36d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d0260ff3cbfb8d97367938ec3002687d5202aae52ccedbc0555400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac4271540e070765edf9ba3f86f04966e8dd2cf313671c57e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a91d67af608b690b693deeb44e19133f1ad7bbda9b939f75c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015acc4af83342218c46de6514f15f7e927f1dd3b95190af7440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001118be24be2bd1f0c4dd9c6c6bcc162cb4fe277b421433350c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088e0169f27924535699acadb39191b26ee2091c51c4c4758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4f6f09303e3fd46cb8e1a5135819b11d7c29150267c58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d1cf9d339a1974bc9e8c1376a24fdea02f83bbdf9e6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010210b31382dde25abb3eb2dc3f188aeca40539c5dc2a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cba9bf23390601edc9ab94356862aa34cd04fa784200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8bd3e7397cb4e0e197c0e336412b86cae98b6e674000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bbf97aa7f18ef3e0f7258c3cd28a4e86f8b36d108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000552737442ee201e39d03ee187d57e419ac9a28fdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a3dacb76e565948d2eb6d914bcc55ea335d71f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ec037954a6f3d0403725ebbd3948255eeef68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058136713f5e5fee40b45043b253475cced86600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885d2339d3a3d2c669aecf72c8a2c14737880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c302e756c7e0790cb230cc96b87139b8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065841ab640ef562c70a24e34963f4503c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003edb016f2d0c051b727fc5692aa4004a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ab1bb6eaf7d2ef5f539ad67fe37f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001949e95be9ae6e6c646f03e6bd89d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3037754d23d3f03ea44a9c486800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050538aa11bea1e26cf44f66050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018543e7fcb3cd6847a95cace000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054a12fd9255783f57bba420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016068e01ce698704c346 0x385b6aeb2efba7678791a0d9a7d907fa96b96848ba422b729d31650778cdd2c2706b431daa43c9e0f06ed83d86e28429f07c4e97f3 0x1a33d1a0b9ccee001fb16fc200e1b72623e8a39a1cc86618bb7c3ddb107b9ddfc3f9cc997a79f8af3a5fe4c8c03d8bd3352a9e6768,
  BSMonomPM.mk 56 0x42ef70c73db25ac7b0 0xde3bd7bbd6d918001b7 true 0x1a6563a7709a0df6cc2dadf5bc5e9e7092aa4ae90e1172a2c7c309f08e9e49001ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011763e145ebb3822631062990a901368b4633670f72e224bdfceccba818a27537ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044859c773602b645f75cf4a5b16cfd77a6c135554df887d75ee5e151a2982ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035553815e20ce69bbe9ef555a21fb176ac0e9e528135b3b14eabcec6147b333910c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd1b4f029a983d0bb2cc8284dd2408c42214428e04dc678ea292724b587cbc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a6f3f24504c1315a5cecb83a92ed646c1edef41ed0ee363d1cd9a4171cb30b1a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d2949bca377bc40fcbbb372d9885e3578d05428cac1d2570ad8ffe18ddfe6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a00cbe3f4ff62186661dfd78fecb5641962992b553c8ec68c791ed39c71e11d6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6420fe320d39e658ae7010ea034568bd1f3504d2556b546bcf0b1f629fb7d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3cb7b81421e146ca90e860498b571b97719560f86a4ea990d45c276ac0f5a8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b0c5a2e76cceb22102df071c8f2c2ba78e5f28531414d20fa068c7e80194900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009390219e48cb3885637653e154a65a7e8f9affef360e6b5a32c8fd51caae92ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b847fdcf2dc5bd39061df17d61da6e4315cb3f0d8c2349d4222f0373611f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f2b00df459d8d948297c95da1f6f3fdd3bfb5eb34d6b21a6569760cdb3e8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001896dcc09137f49bcde123d69ac181168c326c7d63174efd6203d66d3b2840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b204ab031ada97a4c61b8b4fc340092fa3cf1933db17153c7b18f00ea92b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059dcd5b3300ba664bfe4e9c5861ccd90be15c298b058edf0f959664ac8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6f6c3ee27187d2ae28a261fe9f016b9014a9f642629d6805193fa5c74b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee59fc746c64619977d9e2b9d106f276a2f31df4d9d0e00a0efb00966c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117f8e19d13cd4a466083323f96181d47b69481c8033ea73cde1038298a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d645877145ef445b4ca296e64b4175a6e4193bc443345c1fea5b3098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b03027dc182b4d054d8098070c093eb966febe459a911c419176e7140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be9658f565f8dbe499d8310f0af1fc3db1c4eb842d62f0556cfbfc30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013153cc84784b738286ff889c48ac3f9c7caafd5d85c1df9af26fdd6e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324e15c80802ff42a74bcb92865076411c651c634b049698c355dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd1ffd1f9e5db9f8b47f6e6fa1880f51d3be9f82d8e5d78a9d9f870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8ee5eb9dcf12bb8afd6289742447b7fff623b9a7cadee6949af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e293e36caf2963116555581d7a08f8b0aee6dcf3fdcda8d68e4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea8157603c68dc5d497dd08b3e98baabe52a04c98902249def8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038bd8d62b28e2d6d0fdcbf8e21ae87c1e68e20fb3d1e89ebc7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001066ee56aeb1d1c285c576dd6d9badeec61ed58b220ab41ec40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001412d51f2ea4f715dc387fa1fc45f34d7dc10fb82f54dad114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf0c6bce32d30202e006f2ed201139fc69e7c48b38e1ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058f15633ffa5ac7e040d165b8a12d0f3569beeb6cb161de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e1d28b85ab7e0c5fafa18d17d2120b5aafa5220cb80600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001320a5bff1c94f4d4d0c545874d6448ce1697a1df739d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008879be655f7f118c045d8f76499aeec8d7679f9a00e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328732f442a5d422ff1051769bfe8c16bbf3daa1a7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191c46896b2d2f696ae861808237489519ac66193000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064dd2c8b207d3028a7469480fca15dde75a554d4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036755cf629356bd50c422902d320e742c455f1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094dc75a46ed48f30d9f48a6afa7df0d89924f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000547550d4dbf2ff8509e4b7f29f7504753bf96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d785411ae1c864ce72af953f54e684de70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059c1c8c2818e0253ba1a5d6cff4f9c69c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071f8de0e60d91dd58525b591e8a34920c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d547ea2e71d574f710f7766dd5c4adc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000345f31a0737331499a480eacad0a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018525e76d9107d4d8033117f5a78400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d65c13fb8af0750d99f6f3eb25c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a2b8c937c0b907b0658fbb6c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001783279af9dbba1ff207800e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042f276bcdf720aaa495d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140d97f72e8de1d6bcbd 0x3443b87621eec130f0181fe91a0fbd99e8e8afe7499b47fc92c1f6877b9d3db65200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069acc6d2c7053924b5ba2eee796e6026635dc08c90e152d132b364426eff6008a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086da7ce380e0c53ace192a203722419ec8701c61ec2d28895aa188cf4281d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224a4d95aaec8105e6b75f1346c407993563a079098f917c60665d7e742771e843a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113de14c6253e8621665cd697088eb0346c873b3ac4f48d6002b3e3536994bdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000446abbee2a5433a66faf0b356e7c6ae9666d8ac53f6967837c517c5c64971d0e2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a644d86f638f7c1e36183e43e463e04c8c3c8bf03645f286c88e3e419290c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004616660227ba2bad46c4243c75e79dc116361abbca5bea7752e820a2621a8da38180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5b6e05ea0ac0266f48d62c2253e8df804c4c024dea08a9a8ea9cf47ba8f80a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ab3a122e27fd08362ce35766b20d7a230d9d10bf2766a91ec83e2a18f9fede97c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb152b321724f1b1767e9db4b742973018c4a64291c0cb3b87d4185468306900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e7a340cd3d4eae3f6e3c3c5b0886c2c7cb62b57c61d5cacd6793fb5a7e3dc3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072389ba7cb3b74adad41d4ee2fbea1d287a385a925670af4c0772a66569e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049c483cbc7a9342ce5c18f327c5f85caf9e4ef1454fe04899697a7b3cb1920e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d298d659b882d35f1c626961b2ed2327c65743cc9957cbd756c87d8126b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e706d8f61bf0d35da9660ca8b2e5141b08087460bd50e5a216db4efab6f31700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4145e4ac570cda86a6351a2ad655cb7cd4a1e9b41cf50fdc624005a6e04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216e2dd7ffe5108834ef8954df784fce45538b14bc3428917e3ca2e9756c68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002604a01ccc265fd630adcbeb3dbe1641bf7d7b3fc1bb8de712bf8306606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7af77afabdfcc02293e3f99697d5ab659e6c01194481ea38e73b09b6c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056beb4b5e62fa77df4463440335b5bf738298d09eb11a89e986b709a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e8ba8ba2f62d0a69c77ccf2afad7c0344c066cfe75adcc1931a244cce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094a7268732c5caced9a3cd5616aca44034f8449e127fe5b322c5f7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051f19fb2bf57cce54b97b87cdf7802742508de0533e4c1ea3c5b31e238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c239a7d2fdfaf683b6f660b31f994c59b60afcce6c0c2f6e0cfbaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ef54b66d474bcc6e1bc55bbb2a4f7a94f920c3f04882feea847a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c37e71f14f95b1966769bcc61a6faed96661aa274d209a2589b5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b03fbbbbf6b851c5b57ee780f6fbb6ae674646f11d045e8283cea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000988eda016f8d8f6c9640cf46ea3478980cff2706728b1c453a1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cab4f910a95afc86564750c5155467cf5428db53218c1a33de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c90d0db4afb470bfe261cebf6bc59162ab2f34857968c29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b23d3256d4da13bf9702aced87f40ab765ba4fcea8ef5b18400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba547b12f117b6ef850baa061f02be46f9012be58b344a3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b95fe75abf9b33a1ebf43dd97e0d4c9b38a9490c5e51bf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fed85935c69d38671f01305c4fbd529a4afc3cd911cdb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa63cfce698a3ba843eaaa8607f387b239d9727763e5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476b2efd41e4cf9ead6a8f0e133c309147d26bd53a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020291ea0775e965c2dcafc0922a45ad25e9da67a3be400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2ea91a6dd7bd38f21b72a433326b1306db2a1f788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a05c03c05d699a30cd65d99718e0ea43443ede1d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267b453a65861e73c3ad6f9339ebdbec61acb63dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7623bf8d8c0876fa04309b86afe0cb5412eeb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046e28d61f8c98548c8a1caa07e8bdc2238e4a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0009f4e24bc2dabbf96bd2797a8b7ed09420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b95fe72e15267fef107c5260dcc506c27d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d02405f6a81dd8178c1ce28562f9891fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ed00e83cff4a13892939e4b47312d6b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524bde1f383429cc1422673e0b3638ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b47628c9e6f480f8163d15aa86b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd70523860ff1aba65de020036ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd97f95dd0bfbb97ccd6e8024ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050fc19a977e9c7c0e758ad5688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c7b879596dfa83b581827500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b47a4b8fa952a4f37503e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129f229033048d431e32 0x1b8021ce393e0d63edb2036e04bbceb62d2e247cdaac568120f9126f17a73bdd318d14a0cf31bcb4fadc1d1a02c27cd2d06e3a234d 0x3b01147a549baaf59c697cea9202c4e07b3409ece264bdd5e9b797470abcd4039a873162d08032a92bc9d0f5cecd30f29643dafa40,
  BSMonomPM.mk 56 0x2a9a657c802fbb5029 0xcb396af4679f6413e21 true 0x1bd8b9ed8251ea64c88e9814e2a45d6cf7f421d319a57d29f465615cac17f1045280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a49fc2e46d70f6dd657c013d7fbddf06e70641ae6447a3d249337a461b364710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173cec966d005f2b8b503b40e5dce3375a77d4aba72d8d019b28bdfb18e8c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012800614afa95f5ca6c066cbb7bbd243f999ff2fe041d62cef12149778d11241b730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032587b1a30f3327ac9d7f6dce5259b93cf22ec443c3344291e6ae26b482dd240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252c26052ccddb4537548a4ba81f076858e79c2545bebf7372e589c599ed0eba9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117404ae0f9792aa4ef0684802724668f68886f446c01a036da207dec58471000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000265e969e9c93ea01d8c4b663842f42e925f7b8555d25995cc9636ac9816c41ca93000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002516582cf23a243301315eac6d4e7de13075d1e94bd8678a29f076dc3ae00360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017915bc37dd68c6a6a4dcfeba93eca23876665168d4acfcda192120ae942768948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002853f5cfb78f629e1369f7f2d6c9535355532547b1e3444c18aee0b505ff2a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009695d26affe169109f15a1c0bd8fe2e80904edaf315d3255d3589c10c9f5e9c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019fc75c35be366479131a139566fbaf1ac2afca01d8c64b7494e94e5c1357000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002973d42ed173099720df4909c9289e4b279ea31b6728887c3c332cf6cd140eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad653ecc60c91749258d1cd93094737739de54a91e2b98e1caa0f6672b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000831c99d47bbefaa6d5a4633ef6bac39493822a2b1194e4bc77d885b3debd17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003199736bdbacc3080debe749b18898d0c51a966a759a50bfe4cd4774ffc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132c32aa65abf33c7a36be2553ada6069dc88daae326187097967cb0e9e108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a21f99e3588f3b668fc55bcdabfd933a5157e9691824dee2d06450d8e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea02194ee19c3ef1bab4f1cb2fec8d113515ba6c3538ab95bcdfeb96b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185979a16d974ca029018c0426e2eaae7c413083c7045f3ed20e03e4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e167bc24fefea2264dbcd62f7c5e55dbfc60ce2a1428d116511c999ed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bee757f86587cf2fc21b30821375a422b17635ff65fefd5aef333dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030ad6ed7f05f70ee07c0bb8927451da217924740631d82785ccb021c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c69dba42a7a3eb7db6b616df83b05fbaac222f1546afe1512d33980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002846789a55aff21aad6585e4ce4291519998c90b682a1e7a89f9c480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc1b2475b9da80b79e1dca88e6588c5a8aff22ad40e0f723b5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a3a65fe78281e35de67459b04c7c292471067968e55b40e10a856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034874aee13551759f721c48f51f3f3727e3deb15e46d803daf9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d77bdf3df28be4f74e1a0cf7cfc0e0f8341380fb526377409b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002185a3247d74391b3c871fd9f1eb2b875ff8988f5c897af8240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005727ca1d896603d5b1e1292b30647026006f1f91a9bb3a9b620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109ebe7de18561527c9f427329848804a452d5cd7af35410800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba889e8260ef8ed6e6a0a0841f604e7e5fe38afa31c1ff3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066028fe60fbf841801571990f4db101342f4ba9238f40e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d6b000c180984605a4e12a989d6183921bdb95f05e918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e09794f8406e6c8738826e0d14de9a4a86473922ce500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014dbe58051cebe565857c12b6a63343431be900d66ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b467879ae8bf9b4571d93497be00220f7ae638be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000305855e25a36798b502ab6efae933755c34b50e3ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d406000d96385ea964d53ab593c5c1d1a55acd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000537b0c7a3a4e09891f859713c8a14a634b77524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226a30a73c99b4358416b0d663fcc6e82426c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006890397ffd7eed277ce81960a5203339f58f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8c137479dac737e7bf82aad8a5179e9a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b826ac60c6dcfa0a1f317c9669e46cb2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029eaf0086963347286072df69d854ac9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ebac6dfaf0cff36504ca571efad02800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001743f9c320d5603183260469897dee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001278e6434b702400337da0467622e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070326ef2c164a627e1203d96e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034dadbae4fe9a911683cf6eb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6bff827012a935f9c5e2bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365e5090af0e5324d412b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001181a599016bcdedb3b3 0xe1af43850aceff87ea072e140375ab6cbbfb95452578d8650293b034ad45a2936e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000963c45fc13e1d1c396f645e022305ce7d808138863a1b44401c5ced99e377536aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c27302982820d896334aacea42d0e8b9ffd84084fc5dcf3f9232877fa1dc5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cdf928927faab058f37f21b679e1a0232a3391a22769862d7a295f030b2eae8e8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089a211acfe0e1630c642f2959ab63288f8d1ea59b1ced2199e2482851913b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002897b273ca456d9b3f10b8470b44f5727f059e49605546e260e6b80120b1b69490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0685f5e6a7561c5cce8dd782c558a8ce656e400268ae8891ee82797cc4ec5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe18272361edd1280d38bd4100cb796593a8fc2e0d9e8b06418333b8464a9c22c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002996bd96d1a66e2fd9dea00c03568caa1976f7cb8ebf28c22be0eb2a697fc78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa6c0d866f531f06cae1d1cf8605b8dae731e9b874deaf3f673cfbf77f8e23e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002256caf66cd66726c7039cb2dfe3e7e0c5c8d64f8634e633263fbb2ee2c6cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005287bd93237408d7df84bef4e77c5141d512800cf9cb71bb42694036b51357a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a5683def4015a78ed98f3755ee1f7716f073a6323092e9f4304aba3f33100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132b6a8ac56a630c26a41a348af605b1d3daed4dac36e0a4d2d4d1b644f5de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060efc1454894e5ce5ca640dddfa609e0af95a76b17c07dd87f0fff3fe84800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033fbe561c4540dddd40b180f18217154f2f374587583410d73bf8a659fe4dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175590a7e639a649e56ba2ec3af0d248b26bffcff3972164ef136241dda0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069822e75963b7fa6f89b72d749396b32a0b87d81271e2b53b707cd7d5af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004132836d7217aeba240b84d62c9665fd23966bec4e91b1c7aa9a48e618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a34e1cf7d7a06a8972c5b2fbb67ef2ddf2e45665a80aa1c401bec2b23e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008774211598d2b8c1fa54718aa638db6742e330ce8bb6424b034c6fc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c36978717607e84debd44febb55de695104417604d79a4f86579702a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d506687169e6d0fd763c644e7f3db1fddf33520f2df8d2592132ae9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b68820f57b43641d6c9d45774d8f7bab6b917d79d4062976767257f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100d21f5deba2b3604d792f11c545b488aa5ae45572742b282ffc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085ee78f640d7e8bc16482c08fa567fd5cd557e9ae7ddf7e4460ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef5674bc19beb4325d778b88e07a9b7c9c1e0c007c88fd680b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d71c6ef066ebefededce52e2608d24cb59fb9576dbecdfa72ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad36123f14843d0c8b276331af1f7665a5c75dc8ca91cf023500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000234de229f09388e431415833a82af767645c51b3e88ca86a9280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000617565cc4683b9ae5c208e619733c8b58e215dde52275c7cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca8280a7beed09469b16c2d329fd4c8c9ec9370c2a6606838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a88c84776b11db0de7c325111fab1763d05f6d98073fc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c998758d28a7272b39009bc3a62ee184c3a5adda8752a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e502fa88b07036871735f343d3ab9548cb88b17d7f31a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c591868ef65a5d810154e25042389b7e6b6212da808a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad271af67cbdef5e30d96708824850d61a21968ec2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e6992cb346e5f4b223342c60531a4503520836900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5c077373c37e9e7b78ab97fb1448da7d5d77184f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004201b77b952f181ea3c71b9f8527f81401be8ff8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d4e49654c8772dc575184145e47d01a8ba4d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006173dc9aa57821e1182768711b1b7e180d44a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f5556f531b96701298757fc3b4674cebb9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000669a282538da1e8dd58186fc69f087777a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea9d44a408a9e86814d5bc3299253385c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499f7d17b070b9fc3ec147821fa90138c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021632d440f9530d26caf6d3f4a133c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000219068fe49121f88b057bfe67e4eb30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df030639642c5ef818babee12eea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089f2ee07b2969f8ba39679021800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd74661f37efaa66356b95cd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd5593e4f6ede37558fe30c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032663bfb59fdd3dbb050e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121402ee4b883000f971 0x1f75a95cd58c897ab06f323f1bf822125b816ea00eb087ba0e1e79f43740cb292653ff77d951ea49bb7a05af1c74fd88b8a336655b 0xeb3010fa222b3065d5f2c1e3cff5e33a21191dfdecb2ab59e644d8e0176d9749e681c945cd6b1e173b683b035f7b5e21193406897,
  BSMonomPM.mk 56 0x1b0b3e7b68fc64011b 0xae7888af8d96ae1790c true 0x591cfb2905d2f0797a0e2a3e8806a04df3518c75632a57634c184fc9ed6e27d84c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d73dd4eb91520042eb46942550c67e5f475988b26542b1b7e907ee485950b2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c23102e296f1324a5e83ad4533b3c0bee4435590ddd0581022b874a81cbb02b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000161ce57e732f66009bf069de0148ec166fc067cfa7ac12fa3e5c2a9215fd68a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acc131d52a8679d3bc3e602765250ab744722f9fb6aefab5b57c1aae613762bf6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bedbf728a5bc0ce95f9c44b6b9c086f0808a1efea0cafb0fa0657fb6d9e5e48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebfdf07ab7518ec89b6e3001e1778e0879631dda8864ae7017ca1035d643186480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000762e000b9abe4b47861032a69795db2cc4b190fd14fde5ea68f681d664869024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3e6781de6d2c6ceaa7d908473445a113edde1741349d384af29949df38b044a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065fc1f9547f65fd6cdfe1e881d7ac1e1922cec4ebe6022d684e2917de865ea0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055a124c9e9ee0f6aba0a5f30cf902e62d0632eec2564d8d1836d299877aa2efc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036a44e25f33e008a88dcd338534212e78f7b44fcf7f6fa9bf25689e5215512e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b548338e758fb9c384fa438e9981ea2503592bbe13589d2e07863d981a3cc8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138821e1a2c86e76327600753e5f6ef55de0d0bba73b1c0a9354f47729948a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006240c1f50e8d25e8738d7450b93e4c0ef4481403e295381606d7ca63dfe7f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e46951b2fe3710d1011598234c928bec8cab78f8cba875f2317046d82ef200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010174cc9050bbe93a9b3ca70db4e7979bb8e2530d9532f537bcf63184265ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3a5c1164166d5140285a10a0720e828a8d802ac3ec6d0561db456f0d35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f865aa4e3af3312e388d4b95a8105e6f5471cdbea429a4d197214e30de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ece32c3fbc5df6ba704cb60440537dc6e5692452f7903bf0c09383fe560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0ed4bc9747ffabbe4e31a6caf7283043554affd2316d3687510d0630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003298bde6c2272378f24de0b8201c0b847a149d1b86401e846e8e8650e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036460d89c6e21676378f5cbcb43d43e0068844d48e4cc38bbfa2bfcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe84e9195c174d4200c82022f1150a97c215dff9d9e864366ac213700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030db1b0d897efaf1b7fed5de5b761dff4c79c25348974acc0d8641d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eab08bb47052e6d034178ed1599fb6e5bed7217c13f2667bab653800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002290f824c2e3fa537206809685e1ee23446e7569c0ea937ce4e11e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ffefa8b9b2ec1f4cd264f5af43a6bc5bd4fb069c8b16e6435b27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134e368bdecf857a18eae4755a11ea3a36c7489dbd41d271ee69c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cca381e56d4a1ed5ed5d5ed3c9f3b6d880e290d8b00f92553c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008874b78f3738fbc51ca9b474a5df9b85674530f1ecbb5205260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d85934dc20754dd3e2253789211610e6bc4cfc6e47db54d2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fac3711f0ab033194d8908f5f3d67e5af94d435273154584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f4a8c484dcd5b933f34a279256f22a6093916e93426ad50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d23e70d0905ad75eb609672b48dbb00ded56d458b36ac800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001685bf8e74ebdbc45e454a9b6aeb2d6f5af92945e37b76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7f5646e4e426707a67b3fd2cf4df62db64e5fc8c2f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e7c49c53c48e6808b570344e8b03f5cb2a6daf89d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aa99844fa6f8c89dd335dae05956c7f72199cd2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce7eb67ea9bc1f08ecf0ba504929820c3f5dffa050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe197dcbab1bdeb04b15683560b3f0b3afd95f6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191709990c7e336d1570bf775d656d9c0961c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bfb71d5599da25eefb50e61a311b3ab037c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022fbd47523684b1ab6c8f52f13f643e3a6354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c10db8dc0210c833b2a7c5a25a23fda1688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218e2d7ca9a12378c24d878ba9ff69a48a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016016683e43efd4e9155f01ee0c2d3bf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d887cbee0418a124ee0de617a71c2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b09fc2eb9815432f2e5a68c25a20d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a937ba539c6affaacbb0fe62f5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328cb71d0cf2aad0411707b9138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171c8eb25e1ee833a35192c9ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072736a8fbcc6497a3759afe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8024b450a9781dad8682000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd1e9323a81fe2daf3b 0xb239f6520ba5e0f2f41c547d100d409be6a318eac654aec698309f93dadc4fb0980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003683d099c5f7f2edae1b44ac915adf3cfe7ec5f43ef1bbd4e9412b9783afb3ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016126ffc87f6063a884e2cd569fce68515bf7528ed4d7346395db9b03c95f359b8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dc6eab0483d8c55d2cbc0567a79873fab213dc5ef9e45d9b2dca1210227470800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000703f6dbd27729f9bb257133894fa36b08b210a1a368399b9a1c5e40e2e8ec735920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1786d45de2d48d71ab6c8bf2dfaf3f5d2ba4de263cbce1ff3edf0b2b423091800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db43fd187a9610a0d16ee223833ab54af649fd9ab2d87a1e994b0f9101c97f7fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066f52c50ffea8b6c4bfa1db3f0ebdebbf125c09bc7935f1da8552483afc996b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbcbf8fcd932a855641fb93082e2f64fa476ad6826a664c2277d6680ce346c8e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007532e4a60dcd5fa5df210c642a916355ebe26010848527648da39c8b054a94f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082f7df5d5177fa9f697f3f18e54939631534a5ab2db93375bf19524d0e25883a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ed2ef2d3f4ea464f7e6d1978ce720c29e4238fc0b53fce513481b6124e165f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032adff1af81ce2eb65d62d8827cd3ad0993ca9933f3e871671cb22e88a05be6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223eb510c1dd8798b7948ae2451cefca852c8714fe6df5e4d9dd125a4be9d5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d80c8dce53ae842031c5c537abe18021bce481825ae272ad7006e75b4a826b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a31cb67fecc18f58989d75424ed8f78f1d08a132433587a269ed4dd2576c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294ab3a00eb6fd833f072d2ec02a78475c07474b6d1cab55e29462734b8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022acd419c91935e343b3e35fde8a4d0612586c4f58c4b75883f8e3905a31800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d4d84c12fc162f09cbd2682da81006b779d53133d63c130f917e937dfdf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056c66da802fa596d652d683ca6910e6bac8df4f49fc2b804c14e029c4de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f3c6835cb88bd607e963e11b71c8b19f9054bbf2962244828256e611800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a34fc2ea7c3c7a4fb3702b265e66ff044b1a622773403f16a44e95fd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d09fbef8f4f38355506c9e50cf899473ee8c4bddc97e187b5562a24de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eae2f708019ce5a8d06049c778a10b749a3aec76db7f56330c801868000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d45905c4cb914d647adf2d2bb059e9209f1761707710700b344c210500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010528ab44bc7b278e5b265b7d1ff34038b4f55f69b939cd25a83ecd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a958abb6a1d7613a9a66a2b0734fe4531f69429e33f82794474816400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2339b1cbc0ffa59331672acefa55f51baa9ee4c7f5ae62deb8960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a6957407c9f2cba4ca1023e8ee7f6879dad5c12d210e28e967950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000994b3314b9f8a367a969f6282b9a9adc0585dc14e4541c124b78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d9be7e3c5e646d0dc2c3fcf8164be16c3948ff24fa6ae5cd500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051623588b299bb4acbc5596de74c8ff1ea494591f2260732d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c4146b24fa02d6d45616347c120137c5cec14e9da4510635000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c956b50a0ee080855f1ac02cfab4cc3c04ed524b621a5e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006726624b59b312f86b0ec9ebf5c8ecc662cee03c38fcbec8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae9b8db9a6740f80539654756e46a3ae7d31fb8ab4e43a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193659422774a6b9c2dd70c40dfcee94f8bcf2b32b1816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7fe8dd7c12e7dd8206d6260d3a595489807bf38bba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d218fcb1a53e92ced41ce5ebf8e823c23de55232ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084039b318a77c8e086f3afc43a5e1b83565b3f5638000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6a85c11028a3810bd00292394d53ac94deaaa27900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b80c450f99e88120ee7db19a745e6065a57e950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014943d15ce56d477ef6cc6dc2018e8f7552705f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef423a413252a69bb6da447ddec17f04ff09a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7f5c995638363003c09fb84acafafd46028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002404b24d5c13baab68e5e15d714c8648fba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a21c493db0f133236d71d460d01f191a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0e907f6674d6b1a1b7532badb798398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109538bb1ba76184b6793f311cc6583c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d97f62c67b8cbffef181771fa74c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000663f4e36ef232d255def68c516c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8d0aa2dc7a45eba923afc406400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f2c1060e943ede703d2d6bac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007455f7d956893883b7d005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0a088805ce7b458f7fc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed77328c4d26aeb355d 0x5ce2d3895ff49c2bb88cf4a9cec40846488c24efeda942db108e9f10729aac6547c90d58b7fa4a9482762cf328e2470311a977c5d 0xc8fc109ad34c70a8bbf3afa12600eae115be5a9bab2fa3a57cec523526da064fbfb8c26c1d1f40334beb642d19ea08717514dd905
]

private theorem c2_LL_6_hne :
    (bsSlice 24 4 raw_sep_bpL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LL_6_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice 24 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_6_r0) = true := by decide +kernel

private theorem c2_LL_6_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (24 + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_6_r1) = true := by decide +kernel

private theorem c2_LL_6_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (24 + 2) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_6_r2) = true := by decide +kernel

private theorem c2_LL_6_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice ((24 + 2) + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_6_r3) = true := by decide +kernel

private theorem c2_LL_6_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 24 4 raw_sep_bpL_cL_2a_uvs) c2_LL_6_pms = true := by decide +kernel

private theorem c2_LL_6_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 437722024332326 = true := by decide +kernel

private theorem c2_LL_6_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 24003720130523 = true := by decide +kernel

private theorem c2_LL_6_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 12656243245 = true := by decide +kernel

private theorem c2_LL_6_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 388229794 = true := by decide +kernel

private theorem c2_LL_6_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 163301676 = true := by decide +kernel

private theorem c2_LL_6_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 184328974 = true := by decide +kernel

private theorem c2_LL_6_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 40128588 = true := by decide +kernel

private theorem c2_LL_6_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 6166764 = true := by decide +kernel

private theorem c2_LL_6_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 288043 = true := by decide +kernel

private theorem c2_LL_6_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6.1 385 = true := by decide +kernel

private theorem c2_LL_6_hj :
    bsCheckConv80JoinFast c2_LL_6_pms ((c2_LL_6_r0 ++ c2_LL_6_r1) ++ (c2_LL_6_r2 ++ c2_LL_6_r3)) st_LL_ccc6 (437722024332326 + 24003720130523) (12656243245 + 388229794) (163301676 + 184328974) (40128588 + 6166764) (288043 + 385) = true := by decide +kernel

theorem cert_LL_ccc6 :
    bTube2DEq (fStageC2Chunk true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc6 = true :=
  cert_fStageC2Chunk_v10 true 24 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a
    c2_LL_6_r0 c2_LL_6_r1 c2_LL_6_r2 c2_LL_6_r3 c2_LL_6_pms st_LL_ccc6 437722024332326 24003720130523 12656243245 388229794 163301676 184328974 40128588 6166764 288043 385
    eq_pURev_bpL_cL_2a c2_LL_6_hne c2_LL_6_hp0 c2_LL_6_hp1 c2_LL_6_hp2 c2_LL_6_hp3 c2_LL_6_hpm c2_LL_6_hs0 c2_LL_6_hs1 c2_LL_6_hs2 c2_LL_6_hs3 c2_LL_6_hs4 c2_LL_6_hs5 c2_LL_6_hs6 c2_LL_6_hs7 c2_LL_6_hs8 c2_LL_6_hs9 c2_LL_6_hj

end TruthMines.UnconditionalPrimeGaps
