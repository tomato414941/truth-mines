import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b0
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b1
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b2
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_cc1_p0 : List (List Int) := [
  [
    Int.ofNat 80996597296171, Int.negSucc 139488163951733, Int.ofNat 84341563866099, Int.negSucc 24736335131101, Int.negSucc 14482122312048, Int.ofNat 25664264007921, Int.negSucc 17757557828071, Int.ofNat 5222009641663,
    Int.ofNat 2544454606461, Int.negSucc 4122508010737, Int.ofNat 2542750201288, Int.negSucc 793434367621, Int.negSucc 31288137922, Int.ofNat 167104606217, Int.negSucc 90085600293, Int.ofNat 27972526864,
    Int.negSucc 6667454279, Int.ofNat 1827016644, Int.negSucc 443461850, Int.negSucc 44746378, Int.ofNat 97494044, Int.negSucc 14380293, Int.negSucc 21457886, Int.ofNat 13432817,
    Int.ofNat 11113305, Int.negSucc 7787464, Int.negSucc 1227316, Int.ofNat 5487484, Int.negSucc 4075883, Int.negSucc 3070907, Int.negSucc 906629, Int.negSucc 5639704,
    Int.negSucc 3217267, Int.ofNat 440569, Int.ofNat 276752, Int.ofNat 3899994, Int.ofNat 6017856, Int.ofNat 796290, Int.negSucc 2743312, Int.negSucc 296658,
    Int.ofNat 959971, Int.negSucc 1251365, Int.negSucc 2226647, Int.negSucc 569850, Int.ofNat 1023630, Int.ofNat 978565, Int.ofNat 201459, Int.negSucc 174771,
    Int.negSucc 129111, Int.negSucc 13178, Int.ofNat 11121, Int.negSucc 19706, Int.negSucc 21748, Int.negSucc 4271, Int.ofNat 7796, Int.ofNat 8633,
    Int.ofNat 2822, Int.negSucc 479, Int.negSucc 1380, Int.negSucc 974, Int.negSucc 351, Int.negSucc 105, Int.ofNat 10, Int.ofNat 11,
    Int.ofNat 8, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 27779767451826, Int.negSucc 55858872595367, Int.ofNat 54841812225082, Int.negSucc 48845914199058, Int.ofNat 36542183814116, Int.negSucc 20865094833251, Int.ofNat 7022695318102, Int.ofNat 1251344707299,
    Int.negSucc 3744641385526, Int.ofNat 2840555780166, Int.negSucc 1185361238375, Int.ofNat 153293696145, Int.ofNat 151165662985, Int.negSucc 117911517865, Int.ofNat 42555064011, Int.negSucc 8745262791,
    Int.ofNat 1466463740, Int.negSucc 531949264, Int.ofNat 110579632, Int.ofNat 89977655, Int.negSucc 53702537, Int.ofNat 3830461, Int.ofNat 32133975, Int.negSucc 11903990,
    Int.ofNat 3352887, Int.ofNat 5209940, Int.negSucc 580024, Int.ofNat 2095671, Int.negSucc 5998787, Int.negSucc 3040659, Int.negSucc 4253374, Int.negSucc 11991978,
    Int.negSucc 4723201, Int.ofNat 794163, Int.negSucc 293158, Int.ofNat 8232969, Int.ofNat 12375514, Int.ofNat 1158733, Int.negSucc 5564715, Int.negSucc 394822,
    Int.ofNat 1890553, Int.negSucc 2591430, Int.negSucc 4443405, Int.negSucc 1057169, Int.ofNat 2038850, Int.ofNat 1930065, Int.ofNat 423651, Int.negSucc 370717,
    Int.negSucc 258337, Int.negSucc 15444, Int.ofNat 14293, Int.negSucc 35735, Int.negSucc 44364, Int.negSucc 8957, Int.ofNat 17032, Int.ofNat 16078,
    Int.ofNat 6189, Int.negSucc 1164, Int.negSucc 2816, Int.negSucc 1831, Int.negSucc 775, Int.negSucc 162, Int.ofNat 4, Int.ofNat 31,
    Int.ofNat 17, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 149797083497122, Int.ofNat 256588425023443, Int.negSucc 151406367857843, Int.ofNat 38250001900538, Int.ofNat 35337528480139, Int.negSucc 55033439681415, Int.ofNat 38296613530261, Int.negSucc 12937920922056,
    Int.negSucc 3053074404917, Int.ofNat 6940170015459, Int.negSucc 4479285837279, Int.ofNat 1407153588158, Int.ofNat 82121604565, Int.negSucc 327621412893, Int.ofNat 178243400595, Int.negSucc 55973899092,
    Int.ofNat 12938858967, Int.negSucc 3304722770, Int.ofNat 855233441, Int.ofNat 57296603, Int.negSucc 160804664, Int.ofNat 35411410, Int.ofNat 57711593, Int.negSucc 30729188,
    Int.negSucc 1545727, Int.ofNat 13756326, Int.negSucc 618199, Int.negSucc 1719399, Int.negSucc 5116797, Int.negSucc 1649473, Int.negSucc 5424525, Int.negSucc 12370055,
    Int.negSucc 3755544, Int.ofNat 896053, Int.negSucc 537706, Int.ofNat 8622871, Int.ofNat 12420826, Int.ofNat 671668, Int.negSucc 5647349, Int.negSucc 184379,
    Int.ofNat 1854287, Int.negSucc 2733421, Int.negSucc 4414201, Int.negSucc 927941, Int.ofNat 2080107, Int.ofNat 1898509, Int.ofNat 394500, Int.negSucc 386457,
    Int.negSucc 252033, Int.negSucc 9419, Int.ofNat 11797, Int.negSucc 35260, Int.negSucc 44401, Int.negSucc 8233, Int.ofNat 17729, Int.ofNat 15619,
    Int.ofNat 6122, Int.negSucc 1326, Int.negSucc 2839, Int.negSucc 1779, Int.negSucc 772, Int.negSucc 143, Int.ofNat 0, Int.ofNat 33,
    Int.ofNat 16, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 76952958616984, Int.ofNat 155632620925418, Int.negSucc 154435133995945, Int.ofNat 138132386100800, Int.negSucc 102232979400969, Int.ofNat 56053186331392, Int.negSucc 15920129126949, Int.negSucc 6944451248787,
    Int.ofNat 12535044347613, Int.negSucc 8606699973935, Int.ofNat 3198692497288, Int.negSucc 130851446929, Int.negSucc 626804031333, Int.ofNat 415283382507, Int.negSucc 142146731930, Int.ofNat 28028570089,
    Int.negSucc 4347118149, Int.ofNat 1643900171, Int.negSucc 373413916, Int.negSucc 242132041, Int.ofNat 199889471, Int.ofNat 2009919, Int.negSucc 54606900, Int.ofNat 19164083,
    Int.ofNat 28864686, Int.negSucc 15519848, Int.negSucc 4821575, Int.ofNat 11081672, Int.negSucc 7785550, Int.negSucc 6594809, Int.negSucc 2689102, Int.negSucc 10877777,
    Int.negSucc 5556356, Int.ofNat 965494, Int.ofNat 1160350, Int.ofNat 8669389, Int.ofNat 11454444, Int.ofNat 495078, Int.negSucc 5484636, Int.negSucc 171496,
    Int.ofNat 1753730, Int.negSucc 2837779, Int.negSucc 4349943, Int.negSucc 800138, Int.ofNat 2187545, Int.ofNat 1871175, Int.ofNat 294985, Int.negSucc 382042,
    Int.negSucc 240966, Int.negSucc 13033, Int.ofNat 20251, Int.negSucc 41624, Int.negSucc 42356, Int.negSucc 5944, Int.ofNat 16681, Int.ofNat 16674,
    Int.ofNat 5046, Int.negSucc 1340, Int.negSucc 2774, Int.negSucc 1856, Int.negSucc 651, Int.negSucc 173, Int.ofNat 24, Int.ofNat 26,
    Int.ofNat 17, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 125982902637453, Int.negSucc 215410848185257, Int.ofNat 124918320693418, Int.negSucc 24963899616695, Int.negSucc 43320950220366, Int.ofNat 64450690084095, Int.negSucc 50181987543316, Int.ofNat 24067069824233,
    Int.negSucc 4158043703338, Int.negSucc 4130157628352, Int.ofNat 4406984002435, Int.negSucc 2158796130554, Int.ofNat 486233088799, Int.ofNat 97529576337, Int.negSucc 124935321759, Int.ofNat 49064212488,
    Int.negSucc 10646479704, Int.ofNat 1852049391, Int.negSucc 657504719, Int.ofNat 208971058, Int.ofNat 47966991, Int.negSucc 62236441, Int.ofNat 22912964, Int.ofNat 14327860,
    Int.negSucc 825224, Int.negSucc 5108235, Int.ofNat 4248798, Int.ofNat 3317840, Int.negSucc 9412026, Int.negSucc 2653651, Int.negSucc 4104837, Int.negSucc 12477812,
    Int.negSucc 3676096, Int.ofNat 1744895, Int.ofNat 678952, Int.ofNat 9197822, Int.ofNat 11511111, Int.negSucc 472699, Int.negSucc 5660068, Int.ofNat 272093,
    Int.ofNat 1662601, Int.negSucc 3146418, Int.negSucc 4267176, Int.negSucc 496918, Int.ofNat 2276190, Int.ofNat 1778048, Int.ofNat 229115, Int.negSucc 407881,
    Int.negSucc 228945, Int.ofNat 1230, Int.ofNat 14798, Int.negSucc 41567, Int.negSucc 41517, Int.negSucc 4568, Int.ofNat 18205, Int.ofNat 15668,
    Int.ofNat 4761, Int.negSucc 1612, Int.negSucc 2839, Int.negSucc 1730, Int.negSucc 641, Int.negSucc 137, Int.ofNat 22, Int.ofNat 28,
    Int.ofNat 16, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 100272593685335, Int.negSucc 203638520936457, Int.ofNat 204013579925867, Int.negSucc 184414778594891, Int.ofNat 137762134568779, Int.negSucc 75969398708841, Int.ofNat 21204037973489, Int.ofNat 10601406106890,
    Int.negSucc 18640311353717, Int.ofNat 13128277880322, Int.negSucc 5221386782657, Int.ofNat 519109765841, Int.ofNat 800378549694, Int.negSucc 590502873776, Int.ofNat 209380925947, Int.negSucc 38765783897,
    Int.ofNat 3427347985, Int.negSucc 1412142566, Int.ofNat 704212629, Int.ofNat 150575738, Int.negSucc 238880073, Int.ofNat 57895674, Int.ofNat 68970942, Int.negSucc 44662395,
    Int.negSucc 637699, Int.ofNat 16506157, Int.negSucc 1490735, Int.negSucc 4096194, Int.negSucc 5183237, Int.negSucc 1249595, Int.negSucc 7496873, Int.negSucc 11896063,
    Int.negSucc 1396411, Int.ofNat 1342976, Int.ofNat 690065, Int.ofNat 10381669, Int.ofNat 10952647, Int.negSucc 1805580, Int.negSucc 5507844, Int.ofNat 802401,
    Int.ofNat 1389199, Int.negSucc 3492323, Int.negSucc 4086806, Int.negSucc 129971, Int.ofNat 2354881, Int.ofNat 1664177, Int.ofNat 147640, Int.negSucc 442051,
    Int.negSucc 208296, Int.ofNat 18100, Int.ofNat 6815, Int.negSucc 40819, Int.negSucc 40851, Int.negSucc 2301, Int.ofNat 19829, Int.ofNat 14247,
    Int.ofNat 4587, Int.negSucc 2076, Int.negSucc 2853, Int.negSucc 1574, Int.negSucc 643, Int.negSucc 78, Int.ofNat 11, Int.ofNat 34,
    Int.ofNat 13, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 94960789348476, Int.ofNat 162731966791827, Int.negSucc 94083407270254, Int.ofNat 14976562873745, Int.ofNat 43416395787356, Int.negSucc 65741719280737, Int.ofNat 56756719743516, Int.negSucc 33285225207011,
    Int.ofNat 11634983648439, Int.ofNat 427930694963, Int.negSucc 3695174477682, Int.ofNat 2659354860360, Int.negSucc 1008670861820, Int.ofNat 134784188151, Int.ofNat 71828727268, Int.negSucc 44498645346,
    Int.ofNat 8891482009, Int.ofNat 161600646, Int.ofNat 52897689, Int.negSucc 321092062, Int.ofNat 120709458, Int.ofNat 42780305, Int.negSucc 46309843, Int.ofNat 5330938,
    Int.ofNat 27861026, Int.negSucc 12569303, Int.negSucc 3623112, Int.ofNat 6761489, Int.negSucc 8811937, Int.negSucc 4959459, Int.negSucc 5121408, Int.negSucc 10753942,
    Int.negSucc 2296843, Int.ofNat 1904069, Int.ofNat 2465929, Int.ofNat 10566461, Int.ofNat 9559451, Int.negSucc 2562589, Int.negSucc 5216608, Int.ofNat 1077404,
    Int.ofNat 1099066, Int.negSucc 3779218, Int.negSucc 3851943, Int.ofNat 232846, Int.ofNat 2477869, Int.ofNat 1538934, Int.negSucc 7083, Int.negSucc 441598,
    Int.negSucc 179052, Int.ofNat 20419, Int.ofNat 10441, Int.negSucc 46991, Int.negSucc 37646, Int.ofNat 1447, Int.ofNat 19313, Int.ofNat 14539,
    Int.ofNat 3205, Int.negSucc 2261, Int.negSucc 2757, Int.negSucc 1573, Int.negSucc 501, Int.negSucc 89, Int.ofNat 33, Int.ofNat 28,
    Int.ofNat 14, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 95218694917748, Int.ofNat 193946526732023, Int.negSucc 195751057466385, Int.ofNat 178667115149600, Int.negSucc 134899981370862, Int.ofNat 75125237933303, Int.negSucc 20818199459134, Int.negSucc 11622103052484,
    Int.ofNat 20307816782905, Int.negSucc 14772016389533, Int.ofNat 6285809371740, Int.negSucc 950795453189, Int.negSucc 729150818485, Int.ofNat 616400828511, Int.negSucc 222938719896, Int.ofNat 35212050496,
    Int.ofNat 1329841341, Int.ofNat 140104066, Int.negSucc 895077026, Int.ofNat 87250023, Int.ofNat 187969372, Int.negSucc 67275435, Int.negSucc 17621573, Int.ofNat 27889521,
    Int.ofNat 9669294, Int.negSucc 16011002, Int.ofNat 3456081, Int.ofNat 4465658, Int.negSucc 10872476, Int.negSucc 3634739, Int.negSucc 5889657, Int.negSucc 10702561,
    Int.negSucc 806571, Int.ofNat 2416309, Int.ofNat 3211319, Int.ofNat 11150560, Int.ofNat 8305972, Int.negSucc 3818988, Int.negSucc 4826432, Int.ofNat 1593919,
    Int.ofNat 659513, Int.negSucc 4151401, Int.negSucc 3503470, Int.ofNat 702514, Int.ofNat 2554557, Int.ofNat 1346805, Int.negSucc 143773, Int.negSucc 441493,
    Int.negSucc 149999, Int.ofNat 31097, Int.ofNat 7388, Int.negSucc 51101, Int.negSucc 33901, Int.ofNat 4820, Int.ofNat 19821, Int.ofNat 13730,
    Int.ofNat 2092, Int.negSucc 2491, Int.negSucc 2726, Int.negSucc 1455, Int.negSucc 408, Int.negSucc 74, Int.ofNat 43, Int.ofNat 24,
    Int.ofNat 13, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_cc1_p1 : List (List Int) := [
  [
    Int.ofNat 64906495430703, Int.negSucc 111252854415796, Int.ofNat 63282134772847, Int.negSucc 5378619088039, Int.negSucc 40584339936429, Int.ofNat 60831691384530, Int.negSucc 55338591941950, Int.ofNat 35240931017961,
    Int.negSucc 14339243784942, Int.ofNat 1158159797168, Int.ofNat 3380253521924, Int.negSucc 2907097280811, Int.ofNat 1249845652011, Int.negSucc 225341170619, Int.negSucc 61039239498, Int.ofNat 45374503206,
    Int.negSucc 5801415979, Int.negSucc 2856675514, Int.ofNat 573038569, Int.ofNat 505218721, Int.negSucc 220494362, Int.negSucc 35461456, Int.ofNat 83777360, Int.negSucc 19395840,
    Int.negSucc 14516036, Int.ofNat 7477384, Int.ofNat 7585577, Int.negSucc 7340242, Int.negSucc 9706894, Int.ofNat 397357, Int.negSucc 8977229, Int.negSucc 10889857,
    Int.ofNat 2325003, Int.ofNat 2937835, Int.ofNat 3166254, Int.ofNat 11766593, Int.ofNat 7157567, Int.negSucc 5305209, Int.negSucc 4335026, Int.ofNat 2207933,
    Int.ofNat 90931, Int.negSucc 4538546, Int.negSucc 3037787, Int.ofNat 1264699, Int.ofNat 2548570, Int.ofNat 1095565, Int.negSucc 243652, Int.negSucc 456108,
    Int.negSucc 112966, Int.ofNat 51780, Int.negSucc 8688, Int.negSucc 48866, Int.negSucc 30864, Int.ofNat 7701, Int.ofNat 21759, Int.ofNat 11187,
    Int.ofNat 1730, Int.negSucc 2967, Int.negSucc 2701, Int.negSucc 1194, Int.negSucc 412, Int.negSucc 1, Int.ofNat 29, Int.ofNat 30,
    Int.ofNat 9, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79069670287242, Int.negSucc 161950239076026, Int.ofNat 165381045647969, Int.negSucc 152499136747261, Int.ofNat 115593097190619, Int.negSucc 63668597902464, Int.ofNat 15901148429991, Int.ofNat 12634562960106,
    Int.negSucc 19830336850365, Int.ofNat 14141371515247, Int.negSucc 5886804633466, Int.ofNat 753161404411, Int.ofNat 806552444051, Int.negSucc 623515804329, Int.ofNat 199863309800, Int.negSucc 13489136965,
    Int.negSucc 10354635048, Int.ofNat 637838546, Int.ofNat 1899115963, Int.negSucc 462089754, Int.negSucc 215450045, Int.ofNat 153939958, Int.ofNat 6346040, Int.negSucc 47265171,
    Int.ofNat 24092568, Int.ofNat 5055359, Int.negSucc 6690367, Int.negSucc 4464377, Int.negSucc 5340425, Int.negSucc 3017405, Int.negSucc 10548246, Int.negSucc 7315422,
    Int.ofNat 3388961, Int.ofNat 2146769, Int.ofNat 5000463, Int.ofNat 12338036, Int.ofNat 4543923, Int.negSucc 6437743, Int.negSucc 3176826, Int.ofNat 2538966,
    Int.negSucc 739493, Int.negSucc 4759166, Int.negSucc 2372074, Int.ofNat 1747557, Int.ofNat 2495766, Int.ofNat 848712, Int.negSucc 396235, Int.negSucc 428282,
    Int.negSucc 63782, Int.ofNat 51126, Int.negSucc 12634, Int.negSucc 52260, Int.negSucc 25923, Int.ofNat 12657, Int.ofNat 20768, Int.ofNat 10278,
    Int.ofNat 431, Int.negSucc 3243, Int.negSucc 2472, Int.negSucc 1104, Int.negSucc 290, Int.ofNat 6, Int.ofNat 36, Int.ofNat 26,
    Int.ofNat 8, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 47589044298997, Int.ofNat 83598837798404, Int.negSucc 52096845389722, Int.ofNat 10292000030951, Int.ofNat 27765253301018, Int.negSucc 49303881811466, Int.ofNat 49703969906503, Int.negSucc 34777235887421,
    Int.ofNat 15970601216147, Int.negSucc 2544399910400, Int.negSucc 2859340795345, Int.ofNat 2882331114008, Int.negSucc 1307915957031, Int.ofNat 238352037561, Int.ofNat 64487769625, Int.negSucc 39030208533,
    Int.negSucc 4654143101, Int.ofNat 8489150606, Int.negSucc 1458946976, Int.negSucc 986176483, Int.ofNat 531743915, Int.ofNat 20634378, Int.negSucc 134318864, Int.ofNat 51422737,
    Int.ofNat 37670456, Int.negSucc 38307662, Int.ofNat 1149573, Int.ofNat 7737651, Int.negSucc 12745239, Int.negSucc 6357003, Int.negSucc 6487773, Int.negSucc 5587355,
    Int.ofNat 2414866, Int.ofNat 3542719, Int.ofNat 7283792, Int.ofNat 11041762, Int.ofNat 1829496, Int.negSucc 6630631, Int.negSucc 2060537, Int.ofNat 2493654,
    Int.negSucc 1549453, Int.negSucc 4788401, Int.negSucc 1635787, Int.ofNat 2208902, Int.ofNat 2389464, Int.ofNat 540115, Int.negSucc 531735, Int.negSucc 367724,
    Int.negSucc 21871, Int.ofNat 48896, Int.negSucc 17295, Int.negSucc 56352, Int.negSucc 18157, Int.ofNat 16462, Int.ofNat 19598, Int.ofNat 9316,
    Int.negSucc 1212, Int.negSucc 3208, Int.negSucc 2287, Int.negSucc 996, Int.negSucc 148, Int.negSucc 6, Int.ofNat 53, Int.ofNat 17,
    Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 55304451287568, Int.ofNat 114845681646017, Int.negSucc 121246617237721, Int.ofNat 116679179728918, Int.negSucc 93240544583077, Int.ofNat 55680195154305, Int.negSucc 18014491610901, Int.negSucc 6842235122004,
    Int.ofNat 15093005106124, Int.negSucc 11943662715024, Int.ofNat 5501590132736, Int.negSucc 1023922316152, Int.negSucc 519235369256, Int.ofNat 459604569980, Int.negSucc 121435362226, Int.negSucc 18949491451,
    Int.ofNat 17978770368, Int.ofNat 1368750267, Int.negSucc 4387359114, Int.ofNat 1332054086, Int.ofNat 208027271, Int.negSucc 297016780, Int.ofNat 108516029, Int.ofNat 34795112,
    Int.negSucc 50600105, Int.ofNat 358315, Int.ofNat 22104354, Int.negSucc 17166583, Int.negSucc 11952238, Int.ofNat 3045699, Int.negSucc 11165190, Int.negSucc 6048479,
    Int.ofNat 7379419, Int.ofNat 4117019, Int.ofNat 6333919, Int.ofNat 10715834, Int.ofNat 103703, Int.negSucc 7574477, Int.negSucc 930068, Int.ofNat 2742349,
    Int.negSucc 2527516, Int.negSucc 4801755, Int.negSucc 710696, Int.ofNat 2701969, Int.ofNat 2099504, Int.ofNat 184505, Int.negSucc 572827, Int.negSucc 322218,
    Int.ofNat 18524, Int.ofNat 56071, Int.negSucc 36551, Int.negSucc 51061, Int.negSucc 11930, Int.ofNat 19149, Int.ofNat 20063, Int.ofNat 6047,
    Int.negSucc 1628, Int.negSucc 3409, Int.negSucc 2149, Int.negSucc 693, Int.negSucc 152, Int.ofNat 51, Int.ofNat 37, Int.ofNat 19,
    Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 39831695935029, Int.negSucc 73462186446935, Int.ofNat 54801597952580, Int.negSucc 25775461357513, Int.negSucc 6158569197526, Int.ofNat 29930919517008, Int.negSucc 37708239259343, Int.ofNat 30398641065204,
    Int.negSucc 16275649465388, Int.ofNat 4298193169582, Int.ofNat 1468273959571, Int.negSucc 2223625325089, Int.ofNat 1108930374636, Int.negSucc 212335510332, Int.negSucc 48370018177, Int.ofNat 19380455937,
    Int.ofNat 16807619415, Int.negSucc 11996974071, Int.ofNat 816237274, Int.ofNat 1949990815, Int.negSucc 883154007, Int.ofNat 100705118, Int.ofNat 116638401, Int.negSucc 102356193,
    Int.ofNat 17811731, Int.ofNat 23616428, Int.negSucc 12853679, Int.negSucc 15193426, Int.ofNat 488301, Int.negSucc 4281611, Int.negSucc 12813470, Int.ofNat 1282085,
    Int.ofNat 7401479, Int.ofNat 2603292, Int.ofNat 8695308, Int.ofNat 9506550, Int.negSucc 3502403, Int.negSucc 7181560, Int.ofNat 930922, Int.ofNat 2122991,
    Int.negSucc 3661123, Int.negSucc 4303643, Int.ofNat 343863, Int.ofNat 2944832, Int.ofNat 1720493, Int.negSucc 119213, Int.negSucc 615909, Int.negSucc 249128,
    Int.ofNat 64363, Int.ofNat 44963, Int.negSucc 48951, Int.negSucc 46562, Int.negSucc 4505, Int.ofNat 22501, Int.ofNat 18085, Int.ofNat 3854,
    Int.negSucc 2385, Int.negSucc 3516, Int.negSucc 1802, Int.negSucc 526, Int.negSucc 93, Int.ofNat 73, Int.ofNat 28, Int.ofNat 20,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.ofNat 31198859478737, Int.negSucc 66388908048825, Int.ofNat 74209519567980, Int.negSucc 76675993074288, Int.ofNat 66824350372392, Int.negSucc 45413906050208, Int.ofNat 20406915967585, Int.negSucc 1159686894132,
    Int.negSucc 7663683539245, Int.ofNat 7772389999434, Int.negSucc 4202347359908, Int.ofNat 1103560777353, Int.ofNat 171380416884, Int.negSucc 243487669157, Int.ofNat 43170163846, Int.ofNat 33648684447,
    Int.negSucc 14494259652, Int.negSucc 5628155974, Int.ofNat 5554931606, Int.negSucc 839814542, Int.negSucc 591253534, Int.ofNat 373111645, Int.negSucc 154064822, Int.ofNat 24949027,
    Int.ofNat 55913342, Int.negSucc 45264238, Int.negSucc 3033903, Int.ofNat 2659788, Int.negSucc 9236676, Int.negSucc 7512051, Int.negSucc 5827563, Int.ofNat 3134294,
    Int.ofNat 5657951, Int.ofNat 4556606, Int.ofNat 9950341, Int.ofNat 6109756, Int.negSucc 5953922, Int.negSucc 5686291, Int.ofNat 2106928, Int.ofNat 1086514,
    Int.negSucc 4433965, Int.negSucc 3526139, Int.ofNat 1358249, Int.ofNat 3009160, Int.ofNat 1283288, Int.negSucc 407830, Int.negSucc 638775, Int.negSucc 131418,
    Int.ofNat 94606, Int.ofNat 17214, Int.negSucc 50105, Int.negSucc 44392, Int.ofNat 4834, Int.ofNat 25111, Int.ofNat 14364, Int.ofNat 2798,
    Int.negSucc 3785, Int.negSucc 3155, Int.negSucc 1441, Int.negSucc 466, Int.ofNat 45, Int.ofNat 34, Int.ofNat 43, Int.ofNat 9,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 32679569869502, Int.ofNat 62900810763160, Int.negSucc 53786814413105, Int.ofNat 35812819769112, Int.negSucc 11578420518307, Int.negSucc 10744507656586, Int.ofNat 22807261458289, Int.negSucc 22321483446474,
    Int.ofNat 14037683691218, Int.negSucc 5136243018644, Int.negSucc 1714882935, Int.ofNat 1272855457800, Int.negSucc 757846544158, Int.ofNat 167264201215, Int.ofNat 18426570847, Int.ofNat 994161067,
    Int.negSucc 20208665817, Int.ofNat 8748624448, Int.ofNat 1876777433, Int.negSucc 2343871786, Int.ofNat 323126203, Int.ofNat 218494607, Int.negSucc 98908926, Int.ofNat 70656662,
    Int.negSucc 43574422, Int.negSucc 18307997, Int.ofNat 22363858, Int.negSucc 17463805, Int.negSucc 8139215, Int.negSucc 1661048, Int.negSucc 6936457, Int.ofNat 5118112,
    Int.ofNat 7652710, Int.ofNat 4872137, Int.ofNat 9214598, Int.ofNat 3258549, Int.negSucc 7591080, Int.negSucc 4166513, Int.ofNat 3116992, Int.negSucc 121177,
    Int.negSucc 5087849, Int.negSucc 2435978, Int.ofNat 2336803, Int.ofNat 2897618, Int.ofNat 723847, Int.negSucc 673249, Int.negSucc 540612, Int.negSucc 37005,
    Int.ofNat 99299, Int.ofNat 4850, Int.negSucc 61939, Int.negSucc 34285, Int.ofNat 13706, Int.ofNat 24544, Int.ofNat 12455, Int.negSucc 47,
    Int.negSucc 4045, Int.negSucc 2826, Int.negSucc 1228, Int.negSucc 225, Int.ofNat 42, Int.ofNat 52, Int.ofNat 32, Int.ofNat 8,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12156513468830, Int.ofNat 27389258578994, Int.negSucc 34691364277978, Int.ofNat 41328969325552, Int.negSucc 42037834153259, Int.ofNat 34515770620625, Int.negSucc 21210830773337, Int.ofNat 7743519353162,
    Int.ofNat 1010371677517, Int.negSucc 3849430220282, Int.ofNat 2927661996163, Int.negSucc 1172750458623, Int.ofNat 167682277133, Int.ofNat 47553761511, Int.ofNat 8054769966, Int.negSucc 30126507835,
    Int.ofNat 6658978142, Int.ofNat 6978136853, Int.negSucc 3474890664, Int.negSucc 865590609, Int.ofNat 866372965, Int.ofNat 25688295, Int.negSucc 102938103, Int.negSucc 4060268,
    Int.negSucc 30316470, Int.ofNat 29460635, Int.negSucc 271865, Int.negSucc 27936908, Int.ofNat 2266739, Int.negSucc 2099253, Int.negSucc 6052711, Int.ofNat 8554673,
    Int.ofNat 7832822, Int.ofNat 5110672, Int.ofNat 7865167, Int.negSucc 181196, Int.negSucc 8122828, Int.negSucc 2019713, Int.ofNat 3390184, Int.negSucc 1673913,
    Int.negSucc 5200414, Int.negSucc 1042450, Int.ofNat 3112068, Int.ofNat 2524250, Int.ofNat 113658, Int.negSucc 813733, Int.negSucc 398643, Int.ofNat 33609,
    Int.ofNat 103821, Int.negSucc 16658, Int.negSucc 71094, Int.negSucc 18237, Int.ofNat 19284, Int.ofNat 23748, Int.ofNat 9668, Int.negSucc 2827,
    Int.negSucc 3674, Int.negSucc 2667, Int.negSucc 889, Int.negSucc 33, Int.ofNat 10, Int.ofNat 84, Int.ofNat 10, Int.ofNat 11,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
]
]

private def st_LHB_cc1_p2 : List (List Int) := [
  [
    Int.ofNat 24853759747723, Int.negSucc 49422826850535, Int.ofNat 46423075804513, Int.negSucc 36939162964126, Int.ofNat 20653775504453, Int.negSucc 2618161233520, Int.negSucc 10146406186959, Int.ofNat 13959157910921,
    Int.negSucc 10635584795295, Int.ofNat 5036268083235, Int.negSucc 1030399480750, Int.negSucc 435525543593, Int.ofNat 414528491331, Int.negSucc 114366708729, Int.negSucc 34334380, Int.negSucc 7527109243,
    Int.ofNat 14359361670, Int.negSucc 3439970924, Int.negSucc 2747995313, Int.ofNat 982676284, Int.ofNat 781327144, Int.negSucc 350119978, Int.negSucc 184353600, Int.ofNat 97498104,
    Int.ofNat 25801721, Int.negSucc 8398495, Int.negSucc 28235956, Int.negSucc 7301352, Int.ofNat 9350943, Int.negSucc 10877399, Int.negSucc 1055901, Int.ofNat 14048527,
    Int.ofNat 4782078, Int.ofNat 3998905, Int.ofNat 7805891, Int.negSucc 3402271, Int.negSucc 8834454, Int.ofNat 621543, Int.ofNat 3402369, Int.negSucc 3544976,
    Int.negSucc 4856192, Int.ofNat 671680, Int.ofNat 3603738, Int.ofNat 1790151, Int.negSucc 400806, Int.negSucc 809428, Int.negSucc 284970, Int.ofNat 126049,
    Int.ofNat 88084, Int.negSucc 55129, Int.negSucc 58001, Int.negSucc 9254, Int.ofNat 25729, Int.ofNat 22534, Int.ofNat 4110, Int.negSucc 3019,
    Int.negSucc 4209, Int.negSucc 2107, Int.negSucc 461, Int.negSucc 69, Int.ofNat 108, Int.ofNat 37, Int.ofNat 19, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 62769753244, Int.negSucc 1812185397516, Int.ofNat 7362094439244, Int.negSucc 15058012906770, Int.ofNat 21600587485442, Int.negSucc 23300186811012, Int.ofNat 18911827630817, Int.negSucc 10871983848319,
    Int.ofNat 3380933251675, Int.ofNat 781641815913, Int.negSucc 1667603331133, Int.ofNat 1013178318182, Int.negSucc 323915979699, Int.ofNat 57375367309, Int.negSucc 26449256752, Int.ofNat 21558817468,
    Int.negSucc 3695194377, Int.negSucc 3666046304, Int.ofNat 455799018, Int.ofNat 1296314191, Int.ofNat 81872562, Int.negSucc 735115635, Int.ofNat 138758752, Int.ofNat 221996880,
    Int.negSucc 94228362, Int.negSucc 43803309, Int.ofNat 8490607, Int.ofNat 7131816, Int.negSucc 6856173, Int.negSucc 10272332, Int.ofNat 11347986, Int.ofNat 10956161,
    Int.ofNat 842639, Int.ofNat 7502049, Int.ofNat 5066915, Int.negSucc 8447386, Int.negSucc 6387808, Int.ofNat 3648938, Int.ofNat 1483872, Int.negSucc 5188123,
    Int.negSucc 3382359, Int.ofNat 2291151, Int.ofNat 3472321, Int.ofNat 994781, Int.negSucc 784003, Int.negSucc 760541, Int.negSucc 102435, Int.ofNat 178921,
    Int.ofNat 40510, Int.negSucc 71496, Int.negSucc 48664, Int.ofNat 3962, Int.ofNat 30280, Int.ofNat 17375, Int.ofNat 1117, Int.negSucc 4174,
    Int.negSucc 4057, Int.negSucc 1374, Int.negSucc 320, Int.ofNat 31, Int.ofNat 114, Int.ofNat 17, Int.ofNat 21, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 16961131993766, Int.ofNat 34584544089543, Int.negSucc 34854683987952, Int.ofNat 31311563380652, Int.negSucc 22369272454783, Int.ofNat 10261762033118, Int.ofNat 385225621437, Int.negSucc 5994715834941,
    Int.ofNat 6328673749550, Int.negSucc 3862791128868, Int.ofNat 1365492319707, Int.negSucc 104611611315, Int.negSucc 143461695637, Int.ofNat 54597773610, Int.ofNat 860941908, Int.ofNat 2548110959,
    Int.negSucc 6550354515, Int.ofNat 1221540649, Int.ofNat 715633209, Int.ofNat 1026492319, Int.negSucc 1047546483, Int.negSucc 368569678, Int.ofNat 716428293, Int.negSucc 116502903,
    Int.negSucc 228651313, Int.ofNat 97835071, Int.ofNat 21707597, Int.negSucc 35469686, Int.negSucc 1337388, Int.ofNat 7469048, Int.ofNat 7570915, Int.ofNat 5847404,
    Int.ofNat 5790463, Int.ofNat 6337252, Int.negSucc 1887669, Int.negSucc 8390369, Int.negSucc 2292171, Int.ofNat 3660304, Int.negSucc 792643, Int.negSucc 5347293,
    Int.negSucc 1627770, Int.ofNat 3390328, Int.ofNat 3042638, Int.ofNat 174727, Int.negSucc 1095348, Int.negSucc 573981, Int.ofNat 102411, Int.ofNat 156141,
    Int.negSucc 5702, Int.negSucc 73189, Int.negSucc 41175, Int.ofNat 21197, Int.ofNat 29158, Int.ofNat 12022, Int.negSucc 969, Int.negSucc 5895,
    Int.negSucc 2710, Int.negSucc 1116, Int.negSucc 157, Int.ofNat 182, Int.ofNat 16, Int.ofNat 54, Int.negSucc 2, Int.ofNat 4,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.ofNat 6629256446421, Int.negSucc 12447312784367, Int.ofNat 9200333469173, Int.negSucc 2573885163322, Int.negSucc 6023208553729, Int.ofNat 12801921470615, Int.negSucc 14496266846314, Int.ofNat 11110820751582,
    Int.negSucc 5639320537949, Int.ofNat 1333405865696, Int.ofNat 544128699099, Int.negSucc 693978946122, Int.ofNat 328344218781, Int.negSucc 91680263102, Int.ofNat 28474690170, Int.negSucc 15919808549,
    Int.ofNat 5072961505, Int.negSucc 325631141, Int.ofNat 834258495, Int.negSucc 98025835, Int.negSucc 1399797621, Int.ofNat 982324924, Int.ofNat 313270453, Int.negSucc 625014880,
    Int.ofNat 120298058, Int.ofNat 163901173, Int.negSucc 110363667, Int.negSucc 9992660, Int.ofNat 30150656, Int.negSucc 7687947, Int.ofNat 7873945, Int.ofNat 12352921,
    Int.ofNat 1198699, Int.ofNat 1916833, Int.negSucc 2250618, Int.negSucc 7988182, Int.negSucc 749886, Int.ofNat 4147661, Int.negSucc 2581053, Int.negSucc 5514174,
    Int.ofNat 491923, Int.ofNat 4322747, Int.ofNat 2094955, Int.negSucc 742479, Int.negSucc 1090240, Int.negSucc 261866, Int.ofNat 180281, Int.ofNat 125179,
    Int.negSucc 38731, Int.negSucc 84087, Int.negSucc 16582, Int.ofNat 30272, Int.ofNat 26061, Int.ofNat 7486, Int.negSucc 4817, Int.negSucc 4913,
    Int.negSucc 2282, Int.negSucc 722, Int.ofNat 130, Int.ofNat 87, Int.ofNat 55, Int.ofNat 27, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 8407276216406, Int.negSucc 17680097672809, Int.ofNat 19535191950703, Int.negSucc 20508608145788, Int.ofNat 18693198132891, Int.negSucc 13594620052063, Int.ofNat 6790102997258, Int.negSucc 941680167558,
    Int.negSucc 2117967191510, Int.ofNat 2471318096545, Int.negSucc 1516876434920, Int.ofNat 579565821095, Int.negSucc 135831168563, Int.ofNat 29717929566, Int.negSucc 16166800450, Int.ofNat 5113001715,
    Int.ofNat 1412053893, Int.negSucc 1397062404, Int.ofNat 1515789380, Int.negSucc 1918417051, Int.ofNat 412709611, Int.ofNat 1194812644, Int.negSucc 942600304, Int.negSucc 156774192,
    Int.ofNat 474099993, Int.negSucc 148720478, Int.negSucc 112958833, Int.ofNat 89759341, Int.negSucc 5679468, Int.negSucc 14141843, Int.ofNat 25403761, Int.ofNat 2595268,
    Int.negSucc 3391329, Int.ofNat 4856550, Int.negSucc 5916362, Int.negSucc 8126676, Int.ofNat 3524543, Int.ofNat 3101596, Int.negSucc 5523757, Int.negSucc 3981482,
    Int.ofNat 3073852, Int.ofNat 4146653, Int.ofNat 724067, Int.negSucc 1270534, Int.negSucc 833225, Int.negSucc 20023, Int.ofNat 212620, Int.ofNat 92318,
    Int.negSucc 86215, Int.negSucc 76674, Int.ofNat 12820, Int.ofNat 31642, Int.ofNat 22015, Int.ofNat 1805, Int.negSucc 6927, Int.negSucc 3528,
    Int.negSucc 2105, Int.negSucc 86, Int.ofNat 173, Int.ofNat 22, Int.ofNat 100, Int.negSucc 17, Int.ofNat 14, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 8514095363998, Int.ofNat 16929100635067, Int.negSucc 15591781910290, Int.ofNat 11268361082585, Int.negSucc 4033145265895, Int.negSucc 3459415046558, Int.ofNat 7925669196593, Int.negSucc 8080561481787,
    Int.ofNat 5338832554697, Int.negSucc 2216525291537, Int.ofNat 324954202602, Int.ofNat 249352091765, Int.negSucc 195040037065, Int.ofNat 67156037210, Int.negSucc 19313575522, Int.ofNat 10677890054,
    Int.negSucc 5600549101, Int.ofNat 2133441683, Int.negSucc 717118406, Int.negSucc 983801317, Int.ofNat 1854904929, Int.negSucc 682005554, Int.negSucc 759807862, Int.ofNat 734843954,
    Int.ofNat 6593081, Int.negSucc 315239609, Int.ofNat 119165708, Int.ofNat 56704151, Int.negSucc 53658831, Int.ofNat 22349671, Int.ofNat 18034413, Int.negSucc 9749371,
    Int.ofNat 4773115, Int.ofNat 1343108, Int.negSucc 11256905, Int.negSucc 2507051, Int.ofNat 6129513, Int.negSucc 1095809, Int.negSucc 6473303, Int.negSucc 843381,
    Int.ofNat 4559461, Int.ofNat 3041067, Int.negSucc 501195, Int.negSucc 1382349, Int.negSucc 525494, Int.ofNat 164618, Int.ofNat 256027, Int.negSucc 9153,
    Int.negSucc 115927, Int.negSucc 33905, Int.ofNat 20987, Int.ofNat 35807, Int.ofNat 14526, Int.negSucc 4566, Int.negSucc 5403, Int.negSucc 3993,
    Int.negSucc 769, Int.ofNat 109, Int.ofNat 40, Int.ofNat 156, Int.negSucc 5, Int.ofNat 16, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 2727505142168, Int.ofNat 6057927192562, Int.negSucc 7762061343045, Int.ofNat 9990743051911, Int.negSucc 11482405808804, Int.ofNat 10930244739424, Int.negSucc 8111692373031, Int.ofNat 4246946664843,
    Int.negSucc 1059829892080, Int.negSucc 517589334710, Int.ofNat 743272230293, Int.negSucc 428125635026, Int.ofNat 152117582409, Int.negSucc 43945141577, Int.ofNat 18180044391, Int.negSucc 7488338259,
    Int.ofNat 594222384, Int.ofNat 1676407338, Int.negSucc 2191543010, Int.ofNat 1637335454, Int.ofNat 170267968, Int.negSucc 1360383667, Int.ofNat 697876658, Int.ofNat 372718055,
    Int.negSucc 508256410, Int.ofNat 35470854, Int.ofNat 181330609, Int.negSucc 71413695, Int.negSucc 20095109, Int.ofNat 40911543, Int.negSucc 2702524, Int.negSucc 4629022,
    Int.ofNat 5679998, Int.negSucc 6933297, Int.negSucc 8483985, Int.ofNat 3204712, Int.ofNat 4078660, Int.negSucc 4455951, Int.negSucc 5076876, Int.ofNat 2090395,
    Int.ofNat 4932194, Int.ofNat 1501165, Int.negSucc 1421505, Int.negSucc 1244542, Int.negSucc 133324, Int.ofNat 345069, Int.ofNat 154121, Int.negSucc 95230,
    Int.negSucc 90932, Int.negSucc 11835, Int.ofNat 34962, Int.ofNat 32694, Int.ofNat 4203, Int.negSucc 6017, Int.negSucc 5883, Int.negSucc 2667,
    Int.ofNat 56, Int.negSucc 51, Int.ofNat 200, Int.ofNat 77, Int.negSucc 17, Int.ofNat 25, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 7509617571262, Int.negSucc 15345432417296, Int.ofNat 15369192037579, Int.negSucc 13269182196301, Int.ofNat 8409319073529, Int.negSucc 2294415498988, Int.negSucc 2514232481590, Int.ofNat 4398214097463,
    Int.negSucc 3685928590510, Int.ofNat 1948193928693, Int.negSucc 570953805189, Int.negSucc 16823896682, Int.ofNat 95616579472, Int.negSucc 40636810983, Int.ofNat 10886404734, Int.negSucc 6603443868,
    Int.ofNat 4892327658, Int.negSucc 2264395112, Int.ofNat 276773008, Int.ofNat 1225287555, Int.negSucc 1520216459, Int.ofNat 274479295, Int.ofNat 772977512, Int.negSucc 538920908,
    Int.negSucc 161470516, Int.ofNat 291812313, Int.negSucc 22714633, Int.negSucc 90393252, Int.ofNat 43607604, Int.ofNat 26153584, Int.negSucc 13154772, Int.negSucc 918497,
    Int.ofNat 268576, Int.negSucc 8288452, Int.negSucc 2853836, Int.ofNat 4883878, Int.ofNat 562646, Int.negSucc 6029743, Int.negSucc 2390699, Int.ofNat 4543461,
    Int.ofNat 4148305, Int.negSucc 291978, Int.negSucc 1901768, Int.negSucc 774813, Int.ofNat 297633, Int.ofNat 326448, Int.negSucc 1895, Int.negSucc 100993,
    Int.negSucc 70965, Int.ofNat 8730, Int.ofNat 49758, Int.ofNat 18331, Int.negSucc 1161, Int.negSucc 7589, Int.negSucc 5647, Int.negSucc 280,
    Int.negSucc 433, Int.ofNat 308, Int.ofNat 186, Int.negSucc 59, Int.ofNat 66, Int.negSucc 26, Int.ofNat 8, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHB_cc1_p3 : List (List Int) := [
  [
    Int.negSucc 2243233538699, Int.ofNat 4264793623467, Int.negSucc 2931663902813, Int.negSucc 405165678939, Int.ofNat 5025401705504, Int.negSucc 8554213631480, Int.ofNat 8976748930949, Int.negSucc 6437991196206,
    Int.ofNat 2915161563577, Int.negSucc 366272231106, Int.negSucc 605187691351, Int.ofNat 562783461144, Int.negSucc 269878972981, Int.ofNat 88151102817, Int.negSucc 26675977178, Int.ofNat 9539189902,
    Int.negSucc 1950016147, Int.negSucc 1391630085, Int.ofNat 2006751449, Int.negSucc 1177721544, Int.negSucc 364747968, Int.ofNat 1068171542, Int.negSucc 413524969, Int.negSucc 390776023,
    Int.ofNat 340666367, Int.ofNat 75736072, Int.negSucc 149389850, Int.ofNat 10685048, Int.ofNat 65609717, Int.negSucc 7174791, Int.negSucc 19354061, Int.ofNat 3674831,
    Int.negSucc 460317, Int.negSucc 7476505, Int.ofNat 334033, Int.ofNat 4529715, Int.negSucc 2682711, Int.negSucc 5896705, Int.ofNat 1214248, Int.ofNat 5815450,
    Int.ofNat 2159318, Int.negSucc 1869126, Int.negSucc 1682939, Int.negSucc 49888, Int.ofNat 448640, Int.ofNat 164966, Int.negSucc 54826, Int.negSucc 117032,
    Int.negSucc 46519, Int.ofNat 46255, Int.ofNat 40525, Int.ofNat 8115, Int.negSucc 6245, Int.negSucc 8419, Int.negSucc 2548, Int.negSucc 427,
    Int.ofNat 98, Int.ofNat 352, Int.negSucc 15, Int.ofNat 41, Int.ofNat 7, Int.negSucc 9, Int.ofNat 3, Int.negSucc 4,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 4287365712673, Int.ofNat 8968067613010, Int.negSucc 9832954087111, Int.ofNat 10304203213709, Int.negSucc 9382177642039, Int.ofNat 6711436076331, Int.negSucc 3077846206216, Int.negSucc 50375832242,
    Int.ofNat 1625806524465, Int.negSucc 1690478155367, Int.ofNat 1042647950453, Int.negSucc 431957298103, Int.ofNat 123086857581, Int.negSucc 27749833006, Int.ofNat 6514490763, Int.ofNat 584344859,
    Int.negSucc 2798927113, Int.ofNat 1872261595, Int.negSucc 285013796, Int.negSucc 960601891, Int.ofNat 1100368608, Int.negSucc 180409830, Int.negSucc 565747957, Int.ofNat 342655581,
    Int.ofNat 151774838, Int.negSucc 167230028, Int.negSucc 29471158, Int.ofNat 80211812, Int.ofNat 19005951, Int.negSucc 34154206, Int.negSucc 6979594, Int.ofNat 10822934,
    Int.negSucc 4552823, Int.negSucc 7485477, Int.ofNat 3332138, Int.ofNat 3288392, Int.negSucc 5333108, Int.negSucc 3958521, Int.ofNat 4738919, Int.ofNat 5318572,
    Int.negSucc 472980, Int.negSucc 2602023, Int.negSucc 828912, Int.ofNat 478703, Int.ofNat 356650, Int.ofNat 35710, Int.negSucc 97641, Int.negSucc 123642,
    Int.ofNat 9587, Int.ofNat 64122, Int.ofNat 19840, Int.ofNat 2124, Int.negSucc 10191, Int.negSucc 6775, Int.negSucc 278, Int.negSucc 724,
    Int.ofNat 746, Int.ofNat 37, Int.negSucc 29, Int.ofNat 98, Int.negSucc 60, Int.ofNat 28, Int.negSucc 12, Int.ofNat 2,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3943597759797, Int.negSucc 7956057937428, Int.ofNat 7494433879636, Int.negSucc 5344571864204, Int.ofNat 1433688505581, Int.ofNat 2719890756764, Int.negSucc 5163854349386, Int.ofNat 5109754793565,
    Int.negSucc 3377418903942, Int.ofNat 1447005061313, Int.negSucc 264155308238, Int.negSucc 122759891993, Int.ofNat 117491810254, Int.negSucc 48357224754, Int.ofNat 15760303321, Int.negSucc 6290792302,
    Int.ofNat 1777410791, Int.ofNat 751310106, Int.negSucc 1401143468, Int.ofNat 835471284, Int.ofNat 197350463, Int.negSucc 726824171, Int.ofNat 320941497, Int.ofNat 219237300,
    Int.negSucc 189898944, Int.negSucc 36525668, Int.ofNat 66036394, Int.ofNat 42941160, Int.negSucc 26111959, Int.negSucc 33011992, Int.ofNat 17025469, Int.ofNat 9951868,
    Int.negSucc 16575056, Int.negSucc 3729400, Int.ofNat 10152813, Int.negSucc 1100040, Int.negSucc 8891737, Int.ofNat 1134015, Int.ofNat 7772525, Int.ofNat 2160739,
    Int.negSucc 2921962, Int.negSucc 1911100, Int.ofNat 215168, Int.ofNat 530946, Int.ofNat 197625, Int.negSucc 34688, Int.negSucc 180131, Int.negSucc 51637,
    Int.ofNat 62234, Int.ofNat 38264, Int.ofNat 16864, Int.negSucc 9226, Int.negSucc 10689, Int.negSucc 1989, Int.negSucc 1557, Int.ofNat 1103,
    Int.ofNat 109, Int.negSucc 67, Int.ofNat 182, Int.negSucc 94, Int.ofNat 36, Int.negSucc 11, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 1390526138409, Int.negSucc 2978861633934, Int.ofNat 3696280155424, Int.negSucc 4953366528336, Int.ofNat 6169281099703, Int.negSucc 6390317072666, Int.ofNat 5152328942173, Int.negSucc 2986962475794,
    Int.ofNat 969591508009, Int.ofNat 168252115032, Int.negSucc 441734854713, Int.ofNat 300073987920, Int.negSucc 124881097962, Int.ofNat 38081665699, Int.negSucc 10628051842, Int.ofNat 2031562874,
    Int.ofNat 1088750434, Int.negSucc 1267219037, Int.ofNat 284404455, Int.ofNat 595965513, Int.negSucc 782432913, Int.ofNat 218152362, Int.ofNat 331361123, Int.negSucc 260855219,
    Int.negSucc 11829546, Int.ofNat 69759744, Int.ofNat 21748160, Int.ofNat 8712338, Int.negSucc 53562430, Int.ofNat 2166751, Int.ofNat 35780442, Int.negSucc 20229848,
    Int.negSucc 18393145, Int.ofNat 16588186, Int.ofNat 5782619, Int.negSucc 12727271, Int.negSucc 3218217, Int.ofNat 8588089, Int.ofNat 4866897, Int.negSucc 2082856,
    Int.negSucc 2806896, Int.negSucc 533229, Int.ofNat 559913, Int.ofNat 445075, Int.ofNat 84555, Int.negSucc 201435, Int.negSucc 128615, Int.ofNat 37231,
    Int.ofNat 49438, Int.ofNat 34964, Int.ofNat 1448, Int.negSucc 15523, Int.negSucc 4764, Int.negSucc 2749, Int.ofNat 760, Int.ofNat 843,
    Int.negSucc 445, Int.ofNat 381, Int.negSucc 90, Int.negSucc 22, Int.ofNat 40, Int.negSucc 28, Int.ofNat 11, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 3198181582591, Int.ofNat 6620899915419, Int.negSucc 6876842609472, Int.ofNat 6298731345762, Int.negSucc 4408350653880, Int.ofNat 1660855202387, Int.ofNat 818942524873, Int.negSucc 2089317238966,
    Int.ofNat 2040612807697, Int.negSucc 1287978354447, Int.ofNat 543280950489, Int.negSucc 133976253244, Int.ofNat 5800287868, Int.ofNat 8211454197, Int.negSucc 4528292514, Int.ofNat 2905329252,
    Int.negSucc 1236906020, Int.negSucc 347073111, Int.ofNat 877172930, Int.negSucc 578345594, Int.negSucc 75964546, Int.ofNat 493461944, Int.negSucc 298942006, Int.negSucc 47966271,
    Int.ofNat 139574785, Int.negSucc 38579754, Int.ofNat 32119166, Int.negSucc 37237881, Int.negSucc 36883108, Int.ofNat 59910475, Int.negSucc 8935327, Int.negSucc 41520062,
    Int.ofNat 20530175, Int.ofNat 16335649, Int.negSucc 16788497, Int.negSucc 6931127, Int.ofNat 8727637, Int.ofNat 5959781, Int.negSucc 304016, Int.negSucc 2609919,
    Int.negSucc 1777299, Int.ofNat 116029, Int.ofNat 830994, Int.ofNat 331651, Int.negSucc 250988, Int.negSucc 194270, Int.ofNat 19464, Int.ofNat 24211,
    Int.ofNat 53281, Int.ofNat 27035, Int.negSucc 20482, Int.negSucc 7860, Int.negSucc 5139, Int.negSucc 67, Int.ofNat 1966, Int.negSucc 1051,
    Int.ofNat 718, Int.negSucc 95, Int.negSucc 110, Int.ofNat 118, Int.negSucc 70, Int.ofNat 28, Int.negSucc 10, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 663924372270, Int.negSucc 1253314868608, Int.ofNat 729852618289, Int.ofNat 660993595790, Int.negSucc 2645449463267, Int.ofNat 4200450372895, Int.negSucc 4408227998352, Int.ofNat 3274041625756,
    Int.negSucc 1640854612535, Int.ofNat 396820234380, Int.ofNat 143946994957, Int.negSucc 199719049062, Int.ofNat 105952757953, Int.negSucc 36796458768, Int.ofNat 10875205965, Int.negSucc 2887538021,
    Int.negSucc 187706035, Int.ofNat 797702976, Int.negSucc 230392175, Int.negSucc 382353689, Int.ofNat 562175954, Int.negSucc 206005418, Int.negSucc 189368066, Int.ofNat 254471516,
    Int.negSucc 74065269, Int.negSucc 12545667, Int.ofNat 29173594, Int.negSucc 74638839, Int.ofNat 54199224, Int.ofNat 23514094, Int.negSucc 64551328, Int.ofNat 14443848,
    Int.ofNat 32340286, Int.negSucc 19970907, Int.negSucc 11675596, Int.ofNat 9652931, Int.ofNat 5410350, Int.ofNat 1256543, Int.negSucc 813581, Int.negSucc 3114596,
    Int.negSucc 1084089, Int.ofNat 1304504, Int.ofNat 758525, Int.negSucc 326534, Int.negSucc 257242, Int.ofNat 14067, Int.negSucc 15134, Int.ofNat 47728,
    Int.ofNat 62642, Int.negSucc 11708, Int.negSucc 17499, Int.negSucc 6781, Int.negSucc 1033, Int.ofNat 1845, Int.negSucc 577, Int.ofNat 555,
    Int.ofNat 83, Int.negSucc 199, Int.ofNat 137, Int.negSucc 51, Int.ofNat 4, Int.ofNat 5, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 3155944725888, Int.negSucc 6548242291301, Int.ofNat 6816771659556, Int.negSucc 6254335494326, Int.ofNat 4477604800670, Int.negSucc 2021709083521, Int.negSucc 81195170315, Int.ofNat 1114047739727,
    Int.negSucc 1109307788610, Int.ofNat 616971635090, Int.negSucc 171100158757, Int.negSucc 26771413047, Int.ofNat 48065223027, Int.negSucc 20923307275, Int.ofNat 5220370634, Int.negSucc 2007250401,
    Int.ofNat 1133464801, Int.negSucc 7301353, Int.negSucc 545901477, Int.ofNat 432812377, Int.ofNat 37580985, Int.negSucc 357213652, Int.ofNat 293250196, Int.negSucc 5156383,
    Int.negSucc 126707960, Int.ofNat 99579701, Int.negSucc 66611183, Int.ofNat 3609792, Int.ofNat 64262327, Int.negSucc 69916128, Int.negSucc 7487531, Int.ofNat 51367415,
    Int.negSucc 18340421, Int.negSucc 20731274, Int.ofNat 11878846, Int.ofNat 5502171, Int.ofNat 1019962, Int.ofNat 1941669, Int.negSucc 3619040, Int.negSucc 3047556,
    Int.ofNat 1564185, Int.ofNat 1447993, Int.negSucc 378243, Int.negSucc 372886, Int.ofNat 39556, Int.negSucc 41606, Int.negSucc 3294, Int.ofNat 102680,
    Int.ofNat 16622, Int.negSucc 33034, Int.negSucc 7311, Int.negSucc 2794, Int.ofNat 602, Int.ofNat 753, Int.negSucc 23, Int.ofNat 563,
    Int.negSucc 440, Int.ofNat 182, Int.ofNat 6, Int.negSucc 66, Int.ofNat 51, Int.negSucc 28, Int.ofNat 8, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 2926919080249, Int.ofNat 5985844154384, Int.negSucc 5613897197626, Int.ofNat 3493895717884, Int.ofNat 251097255468, Int.negSucc 3806896402054, Int.ofNat 5264026279552, Int.negSucc 4288893652373,
    Int.ofNat 2147531156075, Int.negSucc 366238010400, Int.negSucc 406901500179, Int.ofNat 431234213040, Int.negSucc 223860820647, Int.ofNat 75157926703, Int.negSucc 19314177361, Int.ofNat 5297809694,
    Int.negSucc 1162142122, Int.negSucc 343478814, Int.ofNat 352140970, Int.ofNat 147699697, Int.negSucc 395405969, Int.ofNat 228537680, Int.ofNat 127620576, Int.negSucc 247764811,
    Int.ofNat 116800332, Int.ofNat 11223377, Int.negSucc 78590643, Int.ofNat 84953529, Int.negSucc 38972331, Int.negSucc 43977321, Int.ofNat 62682455, Int.negSucc 5074541,
    Int.negSucc 34873204, Int.ofNat 12316408, Int.ofNat 9881577, Int.negSucc 1166079, Int.ofNat 3311505, Int.negSucc 2390266, Int.negSucc 4952866, Int.ofNat 1041369,
    Int.ofNat 2270411, Int.negSucc 226165, Int.negSucc 530609, Int.ofNat 40125, Int.negSucc 54794, Int.negSucc 56566, Int.ofNat 120849, Int.ofNat 53116,
    Int.negSucc 37255, Int.negSucc 12293, Int.negSucc 4597, Int.negSucc 1689, Int.ofNat 1975, Int.ofNat 143, Int.ofNat 543, Int.negSucc 453,
    Int.ofNat 164, Int.ofNat 60, Int.negSucc 110, Int.ofNat 68, Int.negSucc 28, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
]
]

private def st_LHB_cc1_p4 : List (List Int) := [
  [
    Int.negSucc 81337773214, Int.ofNat 228180298300, Int.negSucc 869033265845, Int.ofNat 2621703753002, Int.negSucc 4885633498167, Int.ofNat 6093962761713, Int.negSucc 5226910262012, Int.ofNat 2838724769695,
    Int.negSucc 453321892312, Int.negSucc 824914646290, Int.ofNat 971131123947, Int.negSucc 602379862318, Int.ofNat 249268284548, Int.negSucc 73770863219, Int.ofNat 17820500886, Int.negSucc 4203232285,
    Int.ofNat 576748916, Int.ofNat 242749504, Int.negSucc 27302670, Int.negSucc 179581174, Int.ofNat 92393482, Int.ofNat 171343784, Int.negSucc 248663203, Int.ofNat 62615868,
    Int.ofNat 106785853, Int.negSucc 138673400, Int.ofNat 65102092, Int.ofNat 21256668, Int.negSucc 80026982, Int.ofNat 56512477, Int.ofNat 20777944, Int.negSucc 51061065,
    Int.ofNat 8019362, Int.ofNat 20694410, Int.negSucc 4937871, Int.ofNat 1062547, Int.ofNat 1371824, Int.negSucc 5838999, Int.negSucc 958101, Int.ofNat 3025162,
    Int.ofNat 484904, Int.negSucc 773897, Int.negSucc 115824, Int.ofNat 19040, Int.negSucc 92706, Int.ofNat 87885, Int.ofNat 104575, Int.negSucc 35562,
    Int.negSucc 15693, Int.negSucc 4529, Int.negSucc 11038, Int.ofNat 7361, Int.negSucc 409, Int.negSucc 413, Int.ofNat 885, Int.negSucc 840,
    Int.ofNat 546, Int.negSucc 194, Int.negSucc 21, Int.ofNat 72, Int.negSucc 58, Int.ofNat 26, Int.negSucc 13, Int.ofNat 2,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 1519031995703, Int.negSucc 3239078312776, Int.ofNat 3735834756071, Int.negSucc 4131059242835, Int.ofNat 3803630945347, Int.negSucc 2413390296252, Int.ofNat 383756198511, Int.ofNat 1322086560356,
    Int.negSucc 1996070224790, Int.ofNat 1695547063557, Int.negSucc 999589305307, Int.ofNat 424805572412, Int.negSucc 130147398504, Int.ofNat 29109780042, Int.negSucc 4917120282, Int.ofNat 265030338,
    Int.ofNat 346787843, Int.negSucc 101285820, Int.negSucc 19464865, Int.negSucc 26523057, Int.ofNat 124754427, Int.negSucc 121797118, Int.negSucc 41813392, Int.ofNat 154367763,
    Int.negSucc 119186980, Int.negSucc 1037932, Int.ofNat 78657381, Int.negSucc 86304480, Int.ofNat 26612586, Int.ofNat 48935460, Int.negSucc 58903400, Int.negSucc 2351020,
    Int.ofNat 34152412, Int.negSucc 8163994, Int.negSucc 4207937, Int.ofNat 6742285, Int.negSucc 5734427, Int.negSucc 4136378, Int.ofNat 3710765, Int.ofNat 1692173,
    Int.negSucc 1121370, Int.negSucc 407914, Int.ofNat 182830, Int.negSucc 130328, Int.ofNat 33266, Int.ofNat 161489, Int.negSucc 46570, Int.negSucc 760,
    Int.negSucc 3788, Int.negSucc 31129, Int.ofNat 18597, Int.negSucc 2299, Int.negSucc 1777, Int.ofNat 3299, Int.negSucc 2852, Int.ofNat 1558,
    Int.negSucc 358, Int.negSucc 218, Int.ofNat 284, Int.negSucc 177, Int.ofNat 72, Int.negSucc 24, Int.ofNat 2, Int.negSucc 1,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 884517719363, Int.ofNat 1802309726494, Int.negSucc 1607887220923, Int.ofNat 681575926031, Int.ofNat 984155768050, Int.negSucc 2675243345905, Int.ofNat 3498355445188, Int.negSucc 3130616662357,
    Int.ofNat 2017029689527, Int.negSucc 895569554478, Int.ofNat 214729253571, Int.ofNat 27384632735, Int.negSucc 48704157617, Int.ofNat 22558349215, Int.negSucc 7139593448, Int.ofNat 2078453058,
    Int.negSucc 378266729, Int.negSucc 87800560, Int.ofNat 46780700, Int.ofNat 26911889, Int.negSucc 16093360, Int.negSucc 84123596, Int.ofNat 122256472, Int.negSucc 44534424,
    Int.negSucc 71955134, Int.ofNat 102410307, Int.negSucc 52363672, Int.negSucc 21546955, Int.ofNat 67104688, Int.negSucc 48734348, Int.negSucc 20022376, Int.ofNat 45359290,
    Int.negSucc 6627288, Int.negSucc 12249986, Int.ofNat 11414784, Int.negSucc 4106724, Int.negSucc 7604494, Int.ofNat 4055811, Int.ofNat 3021425, Int.negSucc 1390203,
    Int.negSucc 709176, Int.ofNat 294197, Int.negSucc 149702, Int.negSucc 4106, Int.ofNat 204497, Int.negSucc 64523, Int.ofNat 16046, Int.ofNat 10854,
    Int.negSucc 56861, Int.ofNat 22358, Int.ofNat 2293, Int.negSucc 4203, Int.ofNat 4759, Int.negSucc 4134, Int.ofNat 2172, Int.negSucc 188,
    Int.negSucc 661, Int.ofNat 592, Int.negSucc 282, Int.ofNat 68, Int.ofNat 4, Int.negSucc 18, Int.ofNat 8, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 1151843277215, Int.ofNat 2395050294661, Int.negSucc 2629734452455, Int.ofNat 2865051975196, Int.negSucc 2864773025890, Int.ofNat 2444175398888, Int.negSucc 1652542767968, Int.ofNat 779880843804,
    Int.negSucc 143576054375, Int.negSucc 135038550604, Int.ofNat 154959556195, Int.negSucc 85893406156, Int.ofNat 31100040556, Int.negSucc 8386273024, Int.ofNat 1923660977, Int.negSucc 99193770,
    Int.negSucc 278558732, Int.ofNat 112376633, Int.ofNat 2532278, Int.negSucc 1828226, Int.negSucc 47803852, Int.ofNat 42854038, Int.ofNat 27158999, Int.negSucc 94715304,
    Int.ofNat 72803142, Int.ofNat 5665049, Int.negSucc 62356740, Int.ofNat 61055033, Int.negSucc 19032271, Int.negSucc 39247672, Int.ofNat 48174386, Int.ofNat 1797135,
    Int.negSucc 21898001, Int.ofNat 13686870, Int.negSucc 557704, Int.negSucc 10923602, Int.ofNat 3967135, Int.ofNat 4259730, Int.negSucc 1563277, Int.negSucc 836239,
    Int.ofNat 256639, Int.negSucc 234940, Int.ofNat 64355, Int.ofNat 258135, Int.negSucc 141899, Int.ofNat 31658, Int.ofNat 67976, Int.negSucc 96909,
    Int.ofNat 10505, Int.ofNat 19594, Int.negSucc 7863, Int.ofNat 4178, Int.negSucc 4757, Int.ofNat 2857, Int.ofNat 248, Int.negSucc 1598,
    Int.ofNat 1228, Int.negSucc 467, Int.ofNat 18, Int.ofNat 97, Int.negSucc 80, Int.ofNat 38, Int.negSucc 16, Int.ofNat 3,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 730191970352, Int.negSucc 1540484937963, Int.ofNat 1635792832073, Int.negSucc 1447980381249, Int.ofNat 821434284587, Int.ofNat 66220168126, Int.negSucc 810394277436, Int.ofNat 1097088778501,
    Int.negSucc 927792253798, Int.ofNat 553957602044, Int.negSucc 232660071421, Int.ofNat 62684610992, Int.negSucc 6754906665, Int.negSucc 2631935950, Int.ofNat 2224104044, Int.negSucc 1131888013,
    Int.ofNat 233812354, Int.ofNat 121780257, Int.negSucc 87057177, Int.negSucc 5128318, Int.ofNat 9807484, Int.ofNat 36942137, Int.negSucc 64411795, Int.ofNat 18712339,
    Int.ofNat 51125758, Int.negSucc 72046128, Int.ofNat 28717325, Int.ofNat 20180849, Int.negSucc 49426377, Int.ofNat 36899148, Int.ofNat 16819623, Int.negSucc 30175238,
    Int.ofNat 11328995, Int.ofNat 5430607, Int.negSucc 13723097, Int.ofNat 3082201, Int.ofNat 5670708, Int.negSucc 1804824, Int.negSucc 789382, Int.ofNat 175467,
    Int.negSucc 522423, Int.ofNat 309719, Int.ofNat 363990, Int.negSucc 350349, Int.ofNat 72012, Int.ofNat 173062, Int.negSucc 156499, Int.negSucc 14652,
    Int.ofNat 44120, Int.negSucc 6358, Int.negSucc 1154, Int.negSucc 5633, Int.ofNat 5468, Int.negSucc 248, Int.negSucc 2551, Int.ofNat 2067,
    Int.negSucc 732, Int.negSucc 38, Int.ofNat 204, Int.negSucc 142, Int.ofNat 60, Int.negSucc 21, Int.ofNat 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 1230751247321, Int.negSucc 2505602857359, Int.ofNat 2496400737049, Int.negSucc 2195822826890, Int.ofNat 1585707722893, Int.negSucc 917950767102, Int.ofNat 465775988116, Int.negSucc 294169918236,
    Int.ofNat 276561340678, Int.negSucc 264983322547, Int.ofNat 204254248107, Int.negSucc 119596947792, Int.ofNat 51159555807, Int.negSucc 14672675820, Int.ofNat 2404623147, Int.negSucc 491396393,
    Int.ofNat 468658083, Int.negSucc 207082960, Int.negSucc 40899260, Int.ofNat 73826080, Int.negSucc 5848922, Int.negSucc 33718643, Int.negSucc 6607306, Int.ofNat 56979338,
    Int.negSucc 51141960, Int.negSucc 11136121, Int.ofNat 49920846, Int.negSucc 42053038, Int.ofNat 11747932, Int.ofNat 33442256, Int.negSucc 32098637, Int.ofNat 2216523,
    Int.ofNat 13729329, Int.negSucc 14913154, Int.ofNat 225211, Int.ofNat 7926058, Int.negSucc 1991117, Int.negSucc 1077650, Int.ofNat 317206, Int.negSucc 973154,
    Int.ofNat 610495, Int.ofNat 606940, Int.negSucc 690032, Int.ofNat 78893, Int.ofNat 362510, Int.negSucc 221723, Int.negSucc 82217, Int.ofNat 87715,
    Int.ofNat 5148, Int.negSucc 18949, Int.negSucc 2615, Int.ofNat 8686, Int.negSucc 1629, Int.negSucc 2943, Int.ofNat 2320, Int.negSucc 467,
    Int.negSucc 379, Int.ofNat 361, Int.negSucc 146, Int.ofNat 14, Int.ofNat 18, Int.negSucc 17, Int.ofNat 6, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2049769245457, Int.ofNat 4284153957614, Int.negSucc 4262314477972, Int.ofNat 3069452948760, Int.negSucc 684205390686, Int.negSucc 1708558378519, Int.ofNat 2806107797228, Int.negSucc 2338168985325,
    Int.ofNat 1098393954375, Int.negSucc 62399724864, Int.negSucc 356026900155, Int.ofNat 321860525283, Int.negSucc 161050814545, Int.ofNat 52904826621, Int.negSucc 13092464501, Int.ofNat 3694963406,
    Int.negSucc 1136220262, Int.negSucc 48350242, Int.ofNat 289204935, Int.negSucc 102326269, Int.negSucc 61688283, Int.ofNat 50996375, Int.ofNat 25209652, Int.negSucc 38713059,
    Int.negSucc 23847276, Int.ofNat 58137105, Int.negSucc 23608602, Int.negSucc 16234828, Int.ofNat 44093689, Int.negSucc 24827842, Int.negSucc 13122359, Int.ofNat 22403149,
    Int.negSucc 12374185, Int.negSucc 6055678, Int.ofNat 11341808, Int.negSucc 1228905, Int.negSucc 2909002, Int.ofNat 956743, Int.negSucc 1051158, Int.ofNat 564455,
    Int.ofNat 971095, Int.negSucc 1016444, Int.negSucc 21317, Int.ofNat 639840, Int.negSucc 271539, Int.negSucc 212159, Int.ofNat 157605, Int.ofNat 30615,
    Int.negSucc 54636, Int.ofNat 5839, Int.ofNat 13686, Int.negSucc 5255, Int.negSucc 2238, Int.ofNat 2125, Int.negSucc 41, Int.negSucc 710,
    Int.ofNat 435, Int.negSucc 78, Int.negSucc 68, Int.ofNat 68, Int.negSucc 40, Int.ofNat 13, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1548673825199, Int.negSucc 3146111653322, Int.ofNat 2629233127611, Int.negSucc 591771227434, Int.negSucc 2530771983321, Int.ofNat 4894637323713, Int.negSucc 4999252843408, Int.ofNat 3097258168880,
    Int.negSucc 752850871065, Int.negSucc 683703708948, Int.ofNat 969664823572, Int.negSucc 648481405587, Int.ofNat 283676406179, Int.negSucc 87143953574, Int.ofNat 20991880070, Int.negSucc 5083306451,
    Int.ofNat 955450936, Int.ofNat 281066305, Int.negSucc 281698334, Int.negSucc 16336957, Int.ofNat 130308037, Int.negSucc 54249384, Int.negSucc 32251106, Int.ofNat 15683207,
    Int.ofNat 31290205, Int.negSucc 10216876, Int.negSucc 23522448, Int.ofNat 38670454, Int.negSucc 13376401, Int.negSucc 25229589, Int.ofNat 27153388, Int.negSucc 6801207,
    Int.negSucc 14179213, Int.ofNat 15500208, Int.ofNat 638972, Int.negSucc 7278988, Int.ofNat 2687232, Int.negSucc 8724, Int.negSucc 684737, Int.ofNat 1398898,
    Int.negSucc 868597, Int.negSucc 378633, Int.ofNat 854360, Int.negSucc 171063, Int.negSucc 405498, Int.ofNat 191705, Int.ofNat 114409, Int.negSucc 114833,
    Int.ofNat 6950, Int.ofNat 33517, Int.negSucc 18123, Int.ofNat 1615, Int.ofNat 2153, Int.negSucc 1172, Int.ofNat 553, Int.negSucc 464,
    Int.ofNat 311, Int.negSucc 109, Int.negSucc 16, Int.ofNat 43, Int.negSucc 32, Int.ofNat 13, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
]
]

private def st_LHB_cc1_p5 : List (List Int) := [
  [
    Int.ofNat 671363856197, Int.negSucc 1440378168345, Int.ofNat 1866034283915, Int.negSucc 2660668142030, Int.ofNat 3314355339041, Int.negSucc 3076088460599, Int.ofNat 1775676382713, Int.negSucc 100559608592,
    Int.negSucc 1037218408307, Int.ofNat 1276691791412, Int.negSucc 918652555965, Int.ofNat 457442869676, Int.negSucc 163357434302, Int.ofNat 43096402459, Int.negSucc 9468447425, Int.ofNat 1925447401,
    Int.negSucc 73621936, Int.negSucc 222641938, Int.ofNat 42181181, Int.ofNat 97341590, Int.negSucc 74021819, Int.negSucc 16429835, Int.ofNat 46562092, Int.negSucc 4416436,
    Int.negSucc 2155624, Int.negSucc 11469408, Int.ofNat 16310824, Int.negSucc 8607, Int.negSucc 25880305, Int.ofNat 21175347, Int.ofNat 1615355, Int.negSucc 19054889,
    Int.ofNat 15989408, Int.ofNat 3515776, Int.negSucc 11840407, Int.ofNat 4572511, Int.ofNat 1894820, Int.negSucc 3062634, Int.ofNat 1879410, Int.ofNat 8113,
    Int.negSucc 1164167, Int.ofNat 905865, Int.ofNat 236095, Int.negSucc 694869, Int.ofNat 135414, Int.ofNat 301422, Int.negSucc 203549, Int.negSucc 12256,
    Int.ofNat 75316, Int.negSucc 40260, Int.ofNat 8146, Int.ofNat 1314, Int.negSucc 2861, Int.ofNat 3500, Int.negSucc 3008, Int.ofNat 1558,
    Int.negSucc 297, Int.negSucc 256, Int.ofNat 295, Int.negSucc 179, Int.ofNat 73, Int.negSucc 25, Int.ofNat 5, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1527511957734, Int.ofNat 3188617393958, Int.negSucc 3238110701209, Int.ofNat 2539885810368, Int.negSucc 887704748108, Int.negSucc 1116373702540, Int.ofNat 2502455478694, Int.negSucc 2720645607127,
    Int.ofNat 2002788965333, Int.negSucc 1027117262857, Int.ofNat 328893341853, Int.negSucc 26953807276, Int.negSucc 32423670549, Int.ofNat 18718858885, Int.negSucc 5828644581, Int.ofNat 1761106746,
    Int.negSucc 561302859, Int.ofNat 12255154, Int.ofNat 120830767, Int.negSucc 50664179, Int.negSucc 34096491, Int.ofNat 60739512, Int.negSucc 10022900, Int.negSucc 16489367,
    Int.ofNat 5833427, Int.ofNat 869500, Int.ofNat 4937228, Int.negSucc 17224277, Int.ofNat 9004302, Int.ofNat 9717761, Int.negSucc 18870752, Int.ofNat 10971721,
    Int.ofNat 7997194, Int.negSucc 14475747, Int.ofNat 4278447, Int.ofNat 4726074, Int.negSucc 5338485, Int.ofNat 1705396, Int.ofNat 1536890, Int.negSucc 2092341,
    Int.ofNat 636160, Int.ofNat 949982, Int.negSucc 1003859, Int.negSucc 66492, Int.ofNat 582603, Int.negSucc 277275, Int.negSucc 79189, Int.ofNat 134529,
    Int.negSucc 53817, Int.ofNat 5939, Int.ofNat 1137, Int.negSucc 2555, Int.ofNat 5992, Int.negSucc 6276, Int.ofNat 3318, Int.negSucc 453,
    Int.negSucc 736, Int.ofNat 719, Int.negSucc 378, Int.ofNat 127, Int.negSucc 25, Int.negSucc 5, Int.ofNat 4, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 731972656258, Int.negSucc 1535574927871, Int.ofNat 1281268463973, Int.ofNat 18136399691, Int.negSucc 2170230331917, Int.ofNat 3956786256924, Int.negSucc 4248161298065, Int.ofNat 3039484227972,
    Int.negSucc 1314119716652, Int.ofNat 68752015470, Int.ofNat 387563017554, Int.negSucc 337248540935, Int.ofNat 164201337268, Int.negSucc 53596563472, Int.ofNat 13345087761, Int.negSucc 3285258551,
    Int.ofNat 687873684, Int.ofNat 116334542, Int.negSucc 153238078, Int.ofNat 2470068, Int.ofNat 76601379, Int.negSucc 29474844, Int.negSucc 32962624, Int.ofNat 30256576,
    Int.negSucc 3847038, Int.negSucc 7080751, Int.negSucc 837806, Int.ofNat 272041, Int.ofNat 9278266, Int.negSucc 12267603, Int.ofNat 4043703, Int.ofNat 10660910,
    Int.negSucc 14021733, Int.ofNat 2102472, Int.ofNat 7712857, Int.negSucc 6768041, Int.ofNat 549032, Int.ofNat 3506272, Int.negSucc 2747275, Int.negSucc 167939,
    Int.ofNat 1904336, Int.negSucc 1166672, Int.negSucc 521644, Int.ofNat 972321, Int.negSucc 292899, Int.negSucc 241993, Int.ofNat 232330, Int.negSucc 55797,
    Int.negSucc 14399, Int.ofNat 7941, Int.negSucc 3803, Int.ofNat 10316, Int.negSucc 11094, Int.ofNat 4923, Int.ofNat 699, Int.negSucc 2436,
    Int.ofNat 1716, Int.negSucc 649, Int.ofNat 62, Int.ofNat 94, Int.negSucc 84, Int.ofNat 41, Int.negSucc 17, Int.ofNat 4,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 386397896322, Int.ofNat 666717907663, Int.negSucc 64454873507, Int.negSucc 1315606568261, Int.ofNat 2920647845106, Int.negSucc 3604307616637, Int.ofNat 2772055200286, Int.negSucc 1009435276245,
    Int.negSucc 525922248775, Int.ofNat 1143384361352, Int.negSucc 975738546623, Int.ofNat 542354360489, Int.negSucc 212449190860, Int.ofNat 59965259138, Int.negSucc 12920840637, Int.ofNat 2500460957,
    Int.negSucc 361380149, Int.negSucc 98035490, Int.ofNat 93787136, Int.ofNat 7536212, Int.negSucc 40202413, Int.negSucc 2773003, Int.ofNat 26529942, Int.negSucc 10007407,
    Int.negSucc 11501124, Int.ofNat 12084847, Int.negSucc 5713166, Int.ofNat 3150572, Int.negSucc 600751, Int.negSucc 2938527, Int.ofNat 8530192, Int.negSucc 8415242,
    Int.negSucc 1215401, Int.ofNat 8220599, Int.negSucc 5739053, Int.negSucc 973801, Int.ofNat 4629538, Int.negSucc 2726358, Int.negSucc 1170328, Int.ofNat 2779799,
    Int.negSucc 1125956, Int.negSucc 1173700, Int.ofNat 1432013, Int.negSucc 244294, Int.negSucc 499652, Int.ofNat 371747, Int.negSucc 51266, Int.negSucc 48868,
    Int.ofNat 20443, Int.negSucc 8417, Int.ofNat 19735, Int.negSucc 19807, Int.ofNat 6865, Int.ofNat 3797, Int.negSucc 6062, Int.ofNat 3614,
    Int.negSucc 1016, Int.negSucc 191, Int.ofNat 389, Int.negSucc 254, Int.ofNat 110, Int.negSucc 38, Int.ofNat 7, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 48507195152, Int.ofNat 176995618940, Int.negSucc 434165639155, Int.ofNat 779449181018, Int.negSucc 890946420860, Int.ofNat 467632539610, Int.ofNat 382017502591, Int.negSucc 1158968394852,
    Int.ofNat 1427027068002, Int.negSucc 1169923945011, Int.ofNat 696948204886, Int.negSucc 307000421326, Int.ofNat 98969336807, Int.negSucc 22845710732, Int.ofNat 3806934120, Int.negSucc 565906766,
    Int.ofNat 110501012, Int.ofNat 17956979, Int.negSucc 46957401, Int.ofNat 5413458, Int.ofNat 15319069, Int.negSucc 5430125, Int.negSucc 1618066, Int.negSucc 3841842,
    Int.ofNat 7023334, Int.negSucc 4588596, Int.ofNat 156007, Int.ofNat 5614643, Int.negSucc 6804006, Int.ofNat 4527126, Int.negSucc 1154028, Int.negSucc 4417768,
    Int.ofNat 6336540, Int.negSucc 2055559, Int.negSucc 2965297, Int.ofNat 4102065, Int.negSucc 1244513, Int.negSucc 2153062, Int.ofNat 2936148, Int.negSucc 691707,
    Int.negSucc 1798052, Int.ofNat 1756232, Int.negSucc 91995, Int.negSucc 811934, Int.ofNat 504685, Int.negSucc 3750, Int.negSucc 113602, Int.ofNat 33954,
    Int.negSucc 2673, Int.ofNat 23626, Int.negSucc 28394, Int.ofNat 9290, Int.ofNat 7401, Int.negSucc 10251, Int.ofNat 5480, Int.negSucc 989,
    Int.negSucc 791, Int.ofNat 832, Int.negSucc 435, Int.ofNat 143, Int.negSucc 26, Int.negSucc 6, Int.ofNat 4, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 306418855328, Int.ofNat 653627384367, Int.negSucc 707792220818, Int.ofNat 678095155345, Int.negSucc 593256254818, Int.ofNat 572195945429, Int.negSucc 652127920133, Int.ofNat 729517198135,
    Int.negSucc 683968195580, Int.ofNat 507760961892, Int.negSucc 292835485255, Int.ofNat 128917276852, Int.negSucc 42000468972, Int.ofNat 9731851091, Int.negSucc 1825017429, Int.ofNat 616828061,
    Int.negSucc 259601351, Int.negSucc 17043601, Int.ofNat 74548992, Int.negSucc 9627617, Int.negSucc 31338232, Int.ofNat 19366208, Int.ofNat 3818419, Int.negSucc 9245515,
    Int.ofNat 2204864, Int.ofNat 2099175, Int.ofNat 2531955, Int.negSucc 6016150, Int.ofNat 2309326, Int.ofNat 2769448, Int.negSucc 5461367, Int.ofNat 3475668,
    Int.ofNat 1763734, Int.negSucc 4416631, Int.ofNat 2310092, Int.ofNat 1432727, Int.negSucc 3058904, Int.ofNat 2034690, Int.ofNat 409228, Int.negSucc 2253268,
    Int.ofNat 1690241, Int.ofNat 224198, Int.negSucc 1114342, Int.ofNat 585971, Int.ofNat 98707, Int.negSucc 216886, Int.ofNat 53466, Int.ofNat 18442,
    Int.ofNat 12596, Int.negSucc 31007, Int.ofNat 11224, Int.ofNat 10273, Int.negSucc 13683, Int.ofNat 6515, Int.negSucc 186, Int.negSucc 1882,
    Int.ofNat 1443, Int.negSucc 590, Int.ofNat 96, Int.ofNat 49, Int.negSucc 56, Int.ofNat 29, Int.negSucc 14, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 394889029476, Int.negSucc 825097310556, Int.ofNat 829780730023, Int.negSucc 639223462872, Int.ofNat 260177449790, Int.ofNat 100930070826, Int.negSucc 243107349874, Int.ofNat 155058727342,
    Int.ofNat 13752913673, Int.negSucc 118076809257, Int.ofNat 122705408684, Int.negSucc 76328028319, Int.ofNat 32648051617, Int.negSucc 10301488468, Int.ofNat 2889223832, Int.negSucc 878015747,
    Int.ofNat 140396687, Int.ofNat 91652933, Int.negSucc 47235446, Int.negSucc 24988068, Int.ofNat 29994694, Int.ofNat 1115076, Int.negSucc 17640926, Int.ofNat 8576803,
    Int.ofNat 4111373, Int.negSucc 3645682, Int.negSucc 2391652, Int.ofNat 1996947, Int.ofNat 2099214, Int.negSucc 3844608, Int.ofNat 1243319, Int.ofNat 3112924,
    Int.negSucc 3948135, Int.ofNat 235606, Int.ofNat 3584993, Int.negSucc 3356387, Int.ofNat 429631, Int.ofNat 1946881, Int.negSucc 2475871, Int.ofNat 1107434,
    Int.ofNat 771731, Int.negSucc 1331212, Int.ofNat 527252, Int.ofNat 261139, Int.negSucc 317154, Int.ofNat 51446, Int.ofNat 55252, Int.negSucc 2241,
    Int.negSucc 36801, Int.ofNat 16591, Int.ofNat 12018, Int.negSucc 17410, Int.ofNat 8001, Int.ofNat 418, Int.negSucc 2933, Int.ofNat 2056,
    Int.negSucc 748, Int.ofNat 54, Int.ofNat 123, Int.negSucc 102, Int.ofNat 49, Int.negSucc 21, Int.ofNat 5, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 1061561570514, Int.negSucc 2106428281955, Int.ofNat 1883511286761, Int.negSucc 1210164878602, Int.ofNat 214202817251, Int.ofNat 603907026130, Int.negSucc 832575889303, Int.ofNat 515624064364,
    Int.negSucc 39469398434, Int.negSucc 252910689187, Int.ofNat 287795208134, Int.negSucc 186559111324, Int.ofNat 81702342921, Int.negSucc 24480982043, Int.ofNat 4980412221, Int.negSucc 951974435,
    Int.ofNat 354559787, Int.negSucc 80982958, Int.negSucc 63101461, Int.ofNat 54161171, Int.ofNat 7177878, Int.negSucc 31424546, Int.ofNat 10163603, Int.ofNat 12140102,
    Int.negSucc 9891820, Int.negSucc 2604138, Int.ofNat 5446007, Int.negSucc 108590, Int.negSucc 3197303, Int.ofNat 924499, Int.ofNat 2846534, Int.negSucc 2655265,
    Int.negSucc 1441671, Int.ofNat 4550629, Int.negSucc 2697775, Int.negSucc 1537676, Int.ofNat 3304377, Int.negSucc 2091493, Int.negSucc 32359, Int.ofNat 1395315,
    Int.negSucc 1279056, Int.ofNat 228232, Int.ofNat 488329, Int.negSucc 371923, Int.negSucc 14924, Int.ofNat 128824, Int.negSucc 21046, Int.negSucc 54088,
    Int.ofNat 32090, Int.ofNat 9681, Int.negSucc 20384, Int.ofNat 9542, Int.ofNat 692, Int.negSucc 3378, Int.ofNat 2025, Int.negSucc 489,
    Int.negSucc 135, Int.ofNat 178, Int.negSucc 86, Int.ofNat 18, Int.ofNat 0, Int.negSucc 6, Int.ofNat 1, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1
]
]

private def st_LHB_cc1_p6 : List (List Int) := [
  [
    Int.negSucc 1443305742153, Int.ofNat 2959324386870, Int.negSucc 2760307621396, Int.ofNat 1649074464438, Int.ofNat 221840810522, Int.negSucc 1829907426809, Int.ofNat 2251598110116, Int.negSucc 1506195351060,
    Int.ofNat 387467728503, Int.ofNat 349674934013, Int.negSucc 513876042842, Int.ofNat 352934477365, Int.negSucc 157924661116, Int.ofNat 48948302687, Int.negSucc 11519346217, Int.ofNat 2845923620,
    Int.negSucc 736368316, Int.negSucc 54985225, Int.ofNat 177033717, Int.negSucc 36430266, Int.negSucc 60785870, Int.ofNat 41312603, Int.ofNat 15620683, Int.negSucc 26724714,
    Int.ofNat 166073, Int.ofNat 14189686, Int.negSucc 5861752, Int.negSucc 4707506, Int.ofNat 4887878, Int.ofNat 908890, Int.negSucc 2768663, Int.negSucc 1044059,
    Int.ofNat 4510489, Int.negSucc 2304731, Int.negSucc 2900476, Int.ofNat 4385863, Int.negSucc 1431899, Int.negSucc 1540387, Int.ofNat 1993241, Int.negSucc 790871,
    Int.negSucc 399850, Int.ofNat 697001, Int.negSucc 252418, Int.negSucc 196589, Int.ofNat 220517, Int.negSucc 14473, Int.negSucc 95701, Int.ofNat 58789,
    Int.ofNat 4503, Int.negSucc 23235, Int.ofNat 11788, Int.negSucc 257, Int.negSucc 2587, Int.ofNat 1256, Int.negSucc 26, Int.negSucc 257,
    Int.ofNat 125, Int.negSucc 1, Int.negSucc 40, Int.ofNat 30, Int.negSucc 19, Int.ofNat 6, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 634089356457, Int.negSucc 1356726160590, Int.ofNat 1188587972691, Int.negSucc 121652016467, Int.negSucc 1620900140775, Int.ofNat 2929206322628, Int.negSucc 2898146156346, Int.ofNat 1697688983633,
    Int.negSucc 285846724013, Int.negSucc 535576851890, Int.ofNat 652540689797, Int.negSucc 418529427192, Int.ofNat 179002562088, Int.negSucc 54283070052, Int.ofNat 13205201739, Int.negSucc 3376860636,
    Int.ofNat 684454346, Int.ofNat 185243356, Int.negSucc 187587541, Int.negSucc 16742416, Int.ofNat 87143153, Int.negSucc 23529755, Int.negSucc 35437985, Int.ofNat 21198646,
    Int.ofNat 12948431, Int.negSucc 15063893, Int.negSucc 2071554, Int.ofNat 10137752, Int.negSucc 4093232, Int.negSucc 2971226, Int.ofNat 2220540, Int.ofNat 2308875,
    Int.negSucc 2490408, Int.negSucc 2202834, Int.ofNat 4589528, Int.negSucc 1435096, Int.negSucc 2452947, Int.ofNat 2585532, Int.negSucc 267708, Int.negSucc 1199590,
    Int.ofNat 869071, Int.ofNat 106600, Int.negSucc 546110, Int.ofNat 298119, Int.ofNat 90913, Int.negSucc 209072, Int.ofNat 103376, Int.ofNat 8883,
    Int.negSucc 38583, Int.ofNat 22978, Int.negSucc 7468, Int.ofNat 1716, Int.ofNat 90, Int.negSucc 1173, Int.ofNat 1473, Int.negSucc 1023,
    Int.ofNat 402, Int.negSucc 27, Int.negSucc 88, Int.ofNat 73, Int.negSucc 40, Int.ofNat 13, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 339206336172, Int.negSucc 777284086410, Int.ofNat 1114257627346, Int.negSucc 1628068761779, Int.ofNat 1953889569156, Int.negSucc 1665576055521, Int.ofNat 753440091754, Int.ofNat 287469742054,
    Int.negSucc 902058249644, Int.ofNat 932223203187, Int.negSucc 622706674616, Int.ofNat 295304705127, Int.negSucc 101520211013, Int.ofNat 26062304862, Int.negSucc 5607284594, Int.ofNat 1013704233,
    Int.ofNat 74326965, Int.negSucc 159750870, Int.ofNat 8623794, Int.ofNat 65659463, Int.negSucc 32116907, Int.negSucc 24283620, Int.ofNat 26324544, Int.ofNat 5085032,
    Int.negSucc 13855032, Int.negSucc 288985, Int.ofNat 9518885, Int.negSucc 5114317, Int.negSucc 2867718, Int.ofNat 4342041, Int.negSucc 150301, Int.negSucc 2014356,
    Int.negSucc 785076, Int.ofNat 3276546, Int.negSucc 1187411, Int.negSucc 2335687, Int.ofNat 2490180, Int.ofNat 104827, Int.negSucc 1670284, Int.ofNat 893381,
    Int.ofNat 531365, Int.negSucc 926453, Int.ofNat 327928, Int.ofNat 289731, Int.negSucc 382066, Int.ofNat 150211, Int.ofNat 35779, Int.negSucc 71045,
    Int.ofNat 41959, Int.negSucc 19418, Int.ofNat 9429, Int.negSucc 1612, Int.negSucc 4431, Int.ofNat 5877, Int.negSucc 3822, Int.ofNat 1263,
    Int.ofNat 150, Int.negSucc 490, Int.ofNat 355, Int.negSucc 174, Int.ofNat 61, Int.negSucc 17, Int.ofNat 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1776812333543, Int.ofNat 3697178796579, Int.negSucc 3568295561398, Int.ofNat 2239698843378, Int.ofNat 265626199968, Int.negSucc 2711681307400, Int.ofNat 3748514670494, Int.negSucc 3098317946040,
    Int.ofNat 1608671026893, Int.negSucc 339283164854, Int.negSucc 238921478836, Int.ofNat 285944620755, Int.negSucc 154819026948, Int.ofNat 53304196729, Int.negSucc 13414948287, Int.ofNat 3423017327,
    Int.negSucc 907688831, Int.negSucc 31285167, Int.ofNat 193954548, Int.negSucc 54910919, Int.negSucc 60091603, Int.ofNat 54173242, Int.ofNat 9844974, Int.negSucc 29864287,
    Int.ofNat 3017823, Int.ofNat 14370065, Int.negSucc 6624514, Int.negSucc 5628362, Int.ofNat 7271782, Int.negSucc 466959, Int.negSucc 4027666, Int.ofNat 1327396,
    Int.ofNat 2712282, Int.negSucc 1847621, Int.negSucc 1752327, Int.ofNat 2349738, Int.ofNat 343883, Int.negSucc 2000848, Int.ofNat 777306, Int.ofNat 1072454,
    Int.negSucc 1307431, Int.ofNat 239460, Int.ofNat 611145, Int.negSucc 586932, Int.ofNat 150367, Int.ofNat 117518, Int.negSucc 124643, Int.ofNat 56223,
    Int.negSucc 22856, Int.ofNat 13239, Int.negSucc 1451, Int.negSucc 9756, Int.ofNat 11821, Int.negSucc 6805, Int.ofNat 1388, Int.ofNat 1124,
    Int.negSucc 1316, Int.ofNat 734, Int.negSucc 261, Int.ofNat 42, Int.ofNat 10, Int.negSucc 15, Int.ofNat 6, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 1467531953091, Int.negSucc 2940224779429, Int.ofNat 2345717561834, Int.negSucc 305002901692, Int.negSucc 2688098880279, Int.ofNat 4841300070773, Int.negSucc 4772495048354, Int.ofNat 2818893514836,
    Int.negSucc 535486580714, Int.negSucc 800659402752, Int.ofNat 1011382891232, Int.negSucc 656785906808, Int.ofNat 283963866057, Int.negSucc 86737434569, Int.ofNat 20443787180, Int.negSucc 4603655783,
    Int.ofNat 826099827, Int.ofNat 196917335, Int.negSucc 205259081, Int.negSucc 8712837, Int.ofNat 92067533, Int.negSucc 28392170, Int.negSucc 38542448, Int.ofNat 26048301,
    Int.ofNat 11164059, Int.negSucc 15706516, Int.negSucc 538224, Int.ofNat 8854854, Int.negSucc 2969147, Int.negSucc 5024828, Int.ofNat 4194065, Int.ofNat 2000622,
    Int.negSucc 4044326, Int.ofNat 514178, Int.ofNat 2220351, Int.negSucc 705707, Int.negSucc 1480780, Int.ofNat 711159, Int.ofNat 1392162, Int.negSucc 1651758,
    Int.ofNat 91558, Int.ofNat 1098569, Int.negSucc 909721, Int.ofNat 131678, Int.ofNat 287707, Int.negSucc 245904, Int.ofNat 93448, Int.negSucc 23894,
    Int.ofNat 6376, Int.ofNat 11988, Int.negSucc 27083, Int.ofNat 24205, Int.negSucc 9881, Int.negSucc 1722, Int.ofNat 5256, Int.negSucc 3772,
    Int.ofNat 1460, Int.negSucc 145, Int.negSucc 238, Int.ofNat 206, Int.negSucc 109, Int.ofNat 41, Int.negSucc 14, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 535507668375, Int.negSucc 1163108082112, Int.ofNat 1513250586198, Int.negSucc 2082706435732, Int.ofNat 2420912379592, Int.negSucc 1977840905305, Int.ofNat 748037834392, Int.ofNat 609239772649,
    Int.negSucc 1368007450412, Int.ofNat 1341888488954, Int.negSucc 877821930874, Int.ofNat 411427113192, Int.negSucc 139877345319, Int.ofNat 35128883157, Int.negSucc 7297984054, Int.ofNat 1421690728,
    Int.negSucc 44371806, Int.negSucc 178884071, Int.ofNat 51540101, Int.ofNat 60295087, Int.negSucc 47669540, Int.negSucc 18347939, Int.ofNat 30769330, Int.ofNat 2724641,
    Int.negSucc 17817946, Int.ofNat 5709817, Int.ofNat 6340449, Int.negSucc 5223040, Int.negSucc 2270535, Int.ofNat 3708903, Int.ofNat 1878334, Int.negSucc 5169078,
    Int.ofNat 2038783, Int.ofNat 2275586, Int.negSucc 2456163, Int.ofNat 70770, Int.ofNat 412741, Int.ofNat 1126887, Int.negSucc 1423477, Int.negSucc 280840,
    Int.ofNat 1633047, Int.negSucc 1213333, Int.ofNat 27159, Int.ofNat 568202, Int.negSucc 439293, Int.ofNat 151321, Int.negSucc 16721, Int.negSucc 18865,
    Int.ofNat 46321, Int.negSucc 61597, Int.ofNat 44565, Int.negSucc 11723, Int.negSucc 10311, Int.ofNat 14162, Int.negSucc 8440, Int.ofNat 2457,
    Int.ofNat 428, Int.negSucc 973, Int.ofNat 652, Int.negSucc 297, Int.ofNat 98, Int.negSucc 27, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 1496620131602, Int.ofNat 3093468831096, Int.negSucc 2892478290349, Int.ofNat 1571082735022, Int.ofNat 806653652547, Int.negSucc 3065569095463, Int.ofNat 3947674878419, Int.negSucc 3216583834343,
    Int.ofNat 1698977004928, Int.negSucc 415130696765, Int.negSucc 183816116924, Int.ofNat 254889001933, Int.negSucc 141966735253, Int.ofNat 49555271365, Int.negSucc 12529268643, Int.ofNat 3085967284,
    Int.negSucc 759738386, Int.negSucc 36241212, Int.ofNat 163999132, Int.negSucc 49036074, Int.negSucc 48254434, Int.ofNat 42884236, Int.ofNat 12928626, Int.negSucc 28533032,
    Int.ofNat 3108603, Int.ofNat 13385785, Int.negSucc 8023056, Int.negSucc 2060201, Int.ofNat 3288952, Int.ofNat 2761285, Int.negSucc 5451614, Int.ofNat 862316,
    Int.ofNat 4376011, Int.negSucc 4171588, Int.ofNat 586817, Int.ofNat 893609, Int.ofNat 367510, Int.negSucc 744720, Int.negSucc 898529, Int.ofNat 2045995,
    Int.negSucc 1168987, Int.negSucc 398457, Int.ofNat 1001329, Int.negSucc 619485, Int.ofNat 111268, Int.ofNat 87805, Int.negSucc 98284, Int.ofNat 92892,
    Int.negSucc 84975, Int.ofNat 46608, Int.ofNat 2057, Int.negSucc 27257, Int.ofNat 24368, Int.negSucc 10596, Int.ofNat 473, Int.ofNat 2829,
    Int.negSucc 2335, Int.ofNat 1088, Int.negSucc 306, Int.ofNat 12, Int.ofNat 38, Int.negSucc 29, Int.ofNat 11, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 632394232749, Int.negSucc 1263187322195, Int.ofNat 832614977597, Int.ofNat 580660726794, Int.negSucc 2534765138293, Int.ofNat 3714084757533, Int.negSucc 3236909201567, Int.ofNat 1535556014294,
    Int.ofNat 161981329830, Int.negSucc 987779361320, Int.ofNat 952037171081, Int.negSucc 561046708893, Int.ofNat 228802353101, Int.negSucc 67089294419, Int.ofNat 15491853717, Int.negSucc 3484497013,
    Int.ofNat 586240817, Int.ofNat 189114312, Int.negSucc 163919188, Int.negSucc 21679407, Int.ofNat 77986911, Int.negSucc 14215456, Int.negSucc 34238595, Int.ofNat 14043513,
    Int.ofNat 16576275, Int.negSucc 15950060, Int.ofNat 225973, Int.ofNat 6291486, Int.negSucc 941938, Int.negSucc 3572590, Int.negSucc 15616, Int.ofNat 5512542,
    Int.negSucc 5239752, Int.ofNat 405550, Int.ofNat 2517147, Int.negSucc 1384148, Int.ofNat 38650, Int.negSucc 925457, Int.ofNat 1824265, Int.negSucc 743216,
    Int.negSucc 980127, Int.ofNat 1426157, Int.negSucc 682303, Int.negSucc 78285, Int.ofNat 308018, Int.negSucc 231511, Int.ofNat 137355, Int.negSucc 75032,
    Int.ofNat 10971, Int.ofNat 40867, Int.negSucc 52635, Int.ofNat 31503, Int.negSucc 5790, Int.negSucc 7112, Int.ofNat 7896, Int.negSucc 4195,
    Int.ofNat 1125, Int.ofNat 170, Int.negSucc 381, Int.ofNat 244, Int.negSucc 110, Int.ofNat 35, Int.negSucc 11, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
]
]

private def st_LHB_cc1_p7 : List (List Int) := [
  [
    Int.ofNat 601192799470, Int.negSucc 1262377309732, Int.ofNat 1311880286682, Int.negSucc 1086056444855, Int.ofNat 459105068223, Int.ofNat 382419704328, Int.negSucc 1047824590272, Int.ofNat 1247906184804,
    Int.negSucc 1005494223909, Int.ofNat 582123308401, Int.negSucc 234848281345, Int.ofNat 56643005007, Int.negSucc 2197013876, Int.negSucc 3486178678, Int.ofNat 1312239995, Int.negSucc 489439033,
    Int.ofNat 263235945, Int.negSucc 57195208, Int.negSucc 49348856, Int.ofNat 46507676, Int.negSucc 36022, Int.negSucc 21716693, Int.ofNat 2603627, Int.ofNat 15513062,
    Int.negSucc 9332526, Int.negSucc 3370309, Int.ofNat 6566103, Int.negSucc 2377919, Int.negSucc 333226, Int.negSucc 2061192, Int.ofNat 4765445, Int.negSucc 2989005,
    Int.negSucc 1371419, Int.ofNat 3452537, Int.negSucc 2116342, Int.ofNat 524469, Int.negSucc 693398, Int.ofNat 990554, Int.ofNat 109602, Int.negSucc 1442760,
    Int.ofNat 1455235, Int.negSucc 448635, Int.negSucc 361399, Int.ofNat 498660, Int.negSucc 299002, Int.ofNat 123011, Int.negSucc 29112, Int.negSucc 36021,
    Int.ofNat 74253, Int.negSucc 66911, Int.ofNat 29746, Int.ofNat 3163, Int.negSucc 15176, Int.ofNat 11849, Int.negSucc 4850, Int.ofNat 438,
    Int.ofNat 916, Int.negSucc 802, Int.ofNat 401, Int.negSucc 145, Int.ofNat 33, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 350335447516, Int.ofNat 712576585573, Int.negSucc 563670592979, Int.negSucc 7578932400, Int.ofNat 867657226269, Int.negSucc 1492127290535, Int.ofNat 1467413056838, Int.negSucc 883910525711,
    Int.ofNat 196966421116, Int.ofNat 212757676007, Int.negSucc 287143050447, Int.ofNat 189372682930, Int.negSucc 82272486414, Int.ofNat 25139766953, Int.negSucc 5968240919, Int.ofNat 1400049171,
    Int.negSucc 266403914, Int.negSucc 68708509, Int.ofNat 76130246, Int.negSucc 1811205, Int.negSucc 29259880, Int.ofNat 8376323, Int.ofNat 13712322, Int.negSucc 7709669,
    Int.negSucc 6948270, Int.ofNat 9525004, Int.negSucc 3561127, Int.negSucc 254201, Int.negSucc 976363, Int.ofNat 2547465, Int.negSucc 581098, Int.negSucc 2912568,
    Int.ofNat 3963424, Int.negSucc 2053875, Int.ofNat 60689, Int.ofNat 183571, Int.ofNat 15859, Int.ofNat 723527, Int.negSucc 1517187, Int.ofNat 1147007,
    Int.negSucc 45029, Int.negSucc 647544, Int.ofNat 606227, Int.negSucc 274191, Int.ofNat 42057, Int.ofNat 49341, Int.negSucc 84440, Int.ofNat 90211,
    Int.negSucc 60950, Int.ofNat 15382, Int.ofNat 15607, Int.negSucc 21365, Int.ofNat 12668, Int.negSucc 3272, Int.negSucc 1216, Int.ofNat 1814,
    Int.negSucc 1068, Int.ofNat 384, Int.negSucc 69, Int.negSucc 18, Int.ofNat 19, Int.negSucc 10, Int.ofNat 1, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 118923184989, Int.ofNat 244360005947, Int.negSucc 265898839672, Int.ofNat 290706204878, Int.negSucc 277587094023, Int.ofNat 189113276628, Int.negSucc 42580025592, Int.negSucc 92139123564,
    Int.ofNat 153168767774, Int.negSucc 136178110259, Int.ofNat 83211625591, Int.negSucc 36676607498, Int.ofNat 11828430772, Int.negSucc 2958743980, Int.ofNat 677216207, Int.negSucc 116022500,
    Int.negSucc 33160076, Int.ofNat 30329342, Int.ofNat 3442110, Int.negSucc 14937418, Int.ofNat 5485414, Int.ofNat 3433753, Int.negSucc 86242, Int.negSucc 6499330,
    Int.ofNat 6387455, Int.negSucc 2086457, Int.negSucc 633669, Int.ofNat 683471, Int.negSucc 496852, Int.ofNat 1754466, Int.negSucc 3190970, Int.ofNat 2909636,
    Int.negSucc 1068157, Int.negSucc 562583, Int.ofNat 944447, Int.negSucc 819289, Int.ofNat 1042953, Int.negSucc 1168382, Int.ofNat 562347, Int.ofNat 353570,
    Int.negSucc 776784, Int.ofNat 578553, Int.negSucc 193029, Int.negSucc 44631, Int.ofNat 116877, Int.negSucc 118724, Int.ofNat 93218, Int.negSucc 46932,
    Int.negSucc 964, Int.ofNat 26377, Int.negSucc 25392, Int.ofNat 12315, Int.negSucc 1412, Int.negSucc 2802, Int.ofNat 2620, Int.negSucc 1286,
    Int.ofNat 349, Int.ofNat 10, Int.negSucc 74, Int.ofNat 44, Int.negSucc 19, Int.ofNat 5, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 3975714249, Int.ofNat 9369507418, Int.negSucc 13848408904, Int.ofNat 22299258718, Int.negSucc 35244368053, Int.ofNat 49714468185, Int.negSucc 58621324511, Int.ofNat 55846923295,
    Int.negSucc 42178937501, Int.ofNat 24847061580, Int.negSucc 11208875912, Int.ofNat 3820191696, Int.negSucc 1010602933, Int.ofNat 231191794, Int.negSucc 38411802, Int.negSucc 8311927,
    Int.ofNat 5528142, Int.ofNat 5483504, Int.negSucc 8179624, Int.ofNat 4594022, Int.negSucc 1511745, Int.ofNat 2131151, Int.negSucc 3499519, Int.ofNat 2224284,
    Int.ofNat 433518, Int.negSucc 2036179, Int.ofNat 2290499, Int.negSucc 2192075, Int.ofNat 2337619, Int.negSucc 2230465, Int.ofNat 1268875, Int.ofNat 186757,
    Int.negSucc 1224581, Int.ofNat 1406737, Int.negSucc 1132203, Int.ofNat 892235, Int.negSucc 576351, Int.negSucc 30066, Int.ofNat 620026, Int.negSucc 753215,
    Int.ofNat 452066, Int.negSucc 77713, Int.negSucc 125657, Int.ofNat 164860, Int.negSucc 133621, Int.ofNat 82610, Int.negSucc 26751, Int.negSucc 17308,
    Int.ofNat 34318, Int.negSucc 26801, Int.ofNat 10722, Int.ofNat 635, Int.negSucc 4202, Int.ofNat 3248, Int.negSucc 1424, Int.ofNat 293,
    Int.ofNat 92, Int.negSucc 128, Int.ofNat 69, Int.negSucc 30, Int.ofNat 8, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 10804154291, Int.negSucc 21572486020, Int.ofNat 21417660663, Int.negSucc 20993246196, Int.ofNat 19987184970, Int.negSucc 17935639517, Int.ofNat 14551788779, Int.negSucc 10208763464,
    Int.ofNat 5939605242, Int.negSucc 2761372507, Int.ofNat 997609295, Int.negSucc 282019717, Int.ofNat 67749886, Int.negSucc 13821646, Int.ofNat 1484315, Int.negSucc 2182743,
    Int.ofNat 4553429, Int.negSucc 4363676, Int.ofNat 2558456, Int.negSucc 983890, Int.ofNat 357952, Int.ofNat 74316, Int.negSucc 1131527, Int.ofNat 2348663,
    Int.negSucc 2841545, Int.ofNat 2598936, Int.negSucc 2039764, Int.ofNat 1412966, Int.negSucc 662982, Int.negSucc 284365, Int.ofNat 1148920, Int.negSucc 1546334,
    Int.ofNat 1378899, Int.negSucc 901933, Int.ofNat 416740, Int.ofNat 24865, Int.negSucc 450480, Int.ofNat 700521, Int.negSucc 607226, Int.ofNat 271257,
    Int.ofNat 43985, Int.negSucc 187428, Int.ofNat 186653, Int.negSucc 127450, Int.ofNat 60524, Int.negSucc 3735, Int.negSucc 31346, Int.ofNat 38557,
    Int.negSucc 25524, Int.ofNat 8052, Int.ofNat 2708, Int.negSucc 5303, Int.ofNat 3642, Int.negSucc 1462, Int.ofNat 213, Int.ofNat 173,
    Int.negSucc 178, Int.ofNat 92, Int.negSucc 39, Int.ofNat 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 2779255896, Int.ofNat 5449689016, Int.negSucc 5123830626, Int.ofNat 4585575171, Int.negSucc 3851133336, Int.ofNat 2966595997, Int.negSucc 2031280213, Int.ofNat 1191387293,
    Int.negSucc 575999681, Int.ofNat 222486428, Int.negSucc 68774300, Int.ofNat 18750068, Int.negSucc 5391540, Int.ofNat 2063401, Int.negSucc 1596434, Int.ofNat 1431195,
    Int.negSucc 640716, Int.negSucc 449751, Int.ofNat 1336830, Int.negSucc 1892042, Int.ofNat 2219072, Int.negSucc 2492842, Int.ofNat 2562902, Int.negSucc 2223310,
    Int.ofNat 1536337, Int.negSucc 731626, Int.negSucc 38904, Int.ofNat 706745, Int.negSucc 1222392, Int.ofNat 1467804, Int.negSucc 1344828, Int.ofNat 912972,
    Int.negSucc 361973, Int.negSucc 117655, Int.ofNat 448753, Int.negSucc 625040, Int.ofNat 608963, Int.negSucc 389718, Int.ofNat 82621, Int.ofNat 144935,
    Int.negSucc 218806, Int.ofNat 180212, Int.negSucc 102931, Int.ofNat 31575, Int.ofNat 18145, Int.negSucc 41056, Int.ofNat 38738, Int.negSucc 21909,
    Int.ofNat 4684, Int.ofNat 4595, Int.negSucc 6017, Int.ofNat 3772, Int.negSucc 1389, Int.ofNat 111, Int.ofNat 248, Int.negSucc 219,
    Int.ofNat 113, Int.negSucc 46, Int.ofNat 11, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 428558911, Int.negSucc 830170751, Int.ofNat 752686058, Int.negSucc 633678653, Int.ofNat 488692736, Int.negSucc 337726230, Int.ofNat 203384375, Int.negSucc 102981486,
    Int.ofNat 42537774, Int.negSucc 13932646, Int.ofNat 3689929, Int.negSucc 415329, Int.negSucc 583269, Int.ofNat 1143527, Int.negSucc 1464556, Int.ofNat 1925541,
    Int.negSucc 2263375, Int.ofNat 2448994, Int.negSucc 2417573, Int.ofNat 2182114, Int.negSucc 1834373, Int.ofNat 1313604, Int.negSucc 689757, Int.negSucc 11460,
    Int.ofNat 625099, Int.negSucc 1079912, Int.ofNat 1329961, Int.negSucc 1348757, Int.ofNat 1149140, Int.negSucc 752850, Int.ofNat 266132, Int.ofNat 182803,
    Int.negSucc 488464, Int.ofNat 613055, Int.negSucc 574669, Int.ofNat 406410, Int.negSucc 159851, Int.negSucc 73583, Int.ofNat 205479, Int.negSucc 215337,
    Int.ofNat 149334, Int.negSucc 66623, Int.ofNat 1674, Int.ofNat 35266, Int.negSucc 45232, Int.ofNat 35153, Int.negSucc 16652, Int.ofNat 1107,
    Int.ofNat 6090, Int.negSucc 6298, Int.ofNat 3640, Int.negSucc 1218, Int.negSucc 3, Int.ofNat 311, Int.negSucc 250, Int.ofNat 126,
    Int.negSucc 51, Int.ofNat 13, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 47837631, Int.ofNat 91539870, Int.negSucc 80380439, Int.ofNat 63788506, Int.negSucc 45307224, Int.ofNat 27674528, Int.negSucc 14047914, Int.ofNat 5013734,
    Int.negSucc 563063, Int.negSucc 1445427, Int.ofNat 1961716, Int.negSucc 2299985, Int.ofNat 2254376, Int.negSucc 2305646, Int.ofNat 2139262, Int.negSucc 1981216,
    Int.ofNat 1658279, Int.negSucc 1248093, Int.ofNat 790936, Int.negSucc 252393, Int.negSucc 217558, Int.ofNat 705595, Int.negSucc 1038676, Int.ofNat 1263839,
    Int.negSucc 1285847, Int.ofNat 1148924, Int.negSucc 867536, Int.ofNat 489289, Int.negSucc 86588, Int.negSucc 272601, Int.ofNat 512643, Int.negSucc 600949,
    Int.ofNat 543439, Int.negSucc 382202, Int.ofNat 172277, Int.ofNat 30295, Int.negSucc 171434, Int.ofNat 218297, Int.negSucc 181083, Int.ofNat 102893,
    Int.negSucc 27097, Int.negSucc 23535, Int.ofNat 45241, Int.negSucc 43779, Int.ofNat 28690, Int.negSucc 10647, Int.negSucc 2171, Int.ofNat 7034,
    Int.negSucc 6152, Int.ofNat 3284, Int.negSucc 974, Int.negSucc 121, Int.ofNat 359, Int.negSucc 268, Int.ofNat 133, Int.negSucc 53,
    Int.ofNat 14, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
]
]

private def st_LHB_cc1_p8 : List (List Int) := [
  [
    Int.ofNat 3257069, Int.negSucc 6006991, Int.ofNat 4871711, Int.negSucc 3130553, Int.ofNat 1425335, Int.ofNat 124589, Int.negSucc 1098151, Int.ofNat 1655264,
    Int.negSucc 1781755, Int.ofNat 1744101, Int.negSucc 1579569, Int.ofNat 1359490, Int.negSucc 1100620, Int.ofNat 779787, Int.negSucc 458663, Int.ofNat 79487,
    Int.ofNat 259853, Int.negSucc 612254, Int.ofNat 875958, Int.negSucc 1091880, Int.ofNat 1183131, Int.negSucc 1181703, Int.ofNat 1047685, Int.negSucc 823836,
    Int.ofNat 517741, Int.negSucc 190209, Int.negSucc 126781, Int.ofNat 375728, Int.negSucc 529471, Int.ofNat 563860, Int.negSucc 489564, Int.ofNat 336224,
    Int.negSucc 149669, Int.negSucc 23973, Int.ofNat 148733, Int.negSucc 203954, Int.ofNat 189307, Int.negSucc 127262, Int.ofNat 52272, Int.ofNat 7483,
    Int.negSucc 40121, Int.ofNat 47416, Int.negSucc 37679, Int.ofNat 20644, Int.negSucc 4810, Int.negSucc 4742, Int.ofNat 7354, Int.negSucc 5632,
    Int.ofNat 2766, Int.negSucc 689, Int.negSucc 230, Int.ofNat 389, Int.negSucc 273, Int.ofNat 133, Int.negSucc 53, Int.ofNat 14,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.ofNat 121820, Int.negSucc 210582, Int.ofNat 344240, Int.negSucc 359461, Int.ofNat 494412, Int.negSucc 417950, Int.ofNat 454851, Int.negSucc 241218,
    Int.ofNat 197758, Int.ofNat 92370, Int.negSucc 168447, Int.ofNat 474850, Int.negSucc 561850, Int.ofNat 826399, Int.negSucc 898833, Int.ofNat 1057754,
    Int.negSucc 1076218, Int.ofNat 1078658, Int.negSucc 1003589, Int.ofNat 843677, Int.negSucc 664019, Int.ofNat 398025, Int.negSucc 157400, Int.negSucc 105714,
    Int.ofNat 308287, Int.negSucc 454609, Int.ofNat 521257, Int.negSucc 498469, Int.ofNat 408354, Int.negSucc 263825, Int.ofNat 104562, Int.ofNat 39903,
    Int.negSucc 142165, Int.ofNat 189215, Int.negSucc 181977, Int.ofNat 134150, Int.negSucc 68345, Int.ofNat 8040, Int.ofNat 31466, Int.negSucc 46680,
    Int.ofNat 42845, Int.negSucc 28667, Int.ofNat 12398, Int.ofNat 106, Int.negSucc 6360, Int.ofNat 7074, Int.negSucc 4833, Int.ofNat 2160,
    Int.negSucc 399, Int.negSucc 319, Int.ofNat 398, Int.negSucc 265, Int.ofNat 127, Int.negSucc 51, Int.ofNat 13, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 306870, Int.negSucc 743715, Int.ofNat 628758, Int.negSucc 776643, Int.ofNat 681337, Int.negSucc 849708, Int.ofNat 773358, Int.negSucc 947847,
    Int.ofNat 878144, Int.negSucc 1029710, Int.ofNat 952177, Int.negSucc 1047241, Int.ofNat 949103, Int.negSucc 956639, Int.ofNat 828625, Int.negSucc 733035,
    Int.ofNat 574919, Int.negSucc 391308, Int.ofNat 219347, Int.negSucc 307, Int.negSucc 149982, Int.ofNat 327457, Int.negSucc 409895, Int.ofNat 478849,
    Int.negSucc 461351, Int.ofNat 406255, Int.negSucc 300937, Int.ofNat 173174, Int.negSucc 43556, Int.negSucc 68344, Int.ofNat 144061, Int.negSucc 176776,
    Int.ofNat 167781, Int.negSucc 127604, Int.ofNat 71891, Int.negSucc 17383, Int.negSucc 22806, Int.ofNat 42786, Int.negSucc 44294, Int.ofNat 33775,
    Int.negSucc 18737, Int.ofNat 5145, Int.ofNat 3635, Int.negSucc 6980, Int.ofNat 6302, Int.negSucc 3876, Int.ofNat 1540, Int.negSucc 137,
    Int.negSucc 380, Int.ofNat 389, Int.negSucc 248, Int.ofNat 118, Int.negSucc 47, Int.ofNat 12, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 404351, Int.ofNat 878513, Int.negSucc 803797, Int.ofNat 860430, Int.negSucc 785943, Int.ofNat 818599, Int.negSucc 744961, Int.ofNat 741516,
    Int.negSucc 665078, Int.ofNat 615991, Int.negSucc 531250, Int.ofNat 434614, Int.negSucc 337853, Int.ofNat 203913, Int.negSucc 98217, Int.negSucc 48613,
    Int.ofNat 148860, Int.negSucc 273474, Int.ofNat 342991, Int.negSucc 410355, Int.ofNat 422477, Int.negSucc 413333, Int.ofNat 357595, Int.negSucc 281961,
    Int.ofNat 179404, Int.negSucc 77635, Int.negSucc 22827, Int.ofNat 98051, Int.negSucc 147938, Int.ofNat 162930, Int.negSucc 149014, Int.ofNat 112496,
    Int.negSucc 65168, Int.ofNat 18640, Int.ofNat 17515, Int.negSucc 38055, Int.ofNat 42802, Int.negSucc 35779, Int.ofNat 22889, Int.negSucc 9640,
    Int.negSucc 340, Int.ofNat 5632, Int.negSucc 6730, Int.ofNat 5214, Int.negSucc 2885, Int.ofNat 972, Int.ofNat 74, Int.negSucc 409,
    Int.ofNat 363, Int.negSucc 223, Int.ofNat 103, Int.negSucc 41, Int.ofNat 10, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 121516, Int.negSucc 215501, Int.ofNat 228154, Int.negSucc 180308, Int.ofNat 183325, Int.negSucc 111309, Int.ofNat 108656, Int.negSucc 12591,
    Int.ofNat 6725, Int.ofNat 106665, Int.negSucc 114150, Int.ofNat 229991, Int.negSucc 236902, Int.ofNat 333446, Int.negSucc 335179, Int.ofNat 389377,
    Int.negSucc 378173, Int.ofNat 375067, Int.negSucc 342459, Int.ofNat 284654, Int.negSucc 227994, Int.ofNat 138843, Int.negSucc 68772, Int.negSucc 15523,
    Int.ofNat 74656, Int.negSucc 122080, Int.ofNat 145180, Int.negSucc 144399, Int.ofNat 125655, Int.negSucc 91211, Int.ofNat 51595, Int.negSucc 13354,
    Int.negSucc 16505, Int.ofNat 34383, Int.negSucc 39783, Int.ofNat 35111, Int.negSucc 24564, Int.ofNat 12571, Int.negSucc 2548, Int.negSucc 3778,
    Int.ofNat 6250, Int.negSucc 5849, Int.ofNat 3993, Int.negSucc 1963, Int.ofNat 497, Int.ofNat 224, Int.negSucc 407, Int.ofNat 324,
    Int.negSucc 192, Int.ofNat 87, Int.negSucc 34, Int.ofNat 8, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 106162, Int.negSucc 276375, Int.ofNat 220404, Int.negSucc 290866, Int.ofNat 242951, Int.negSucc 315957, Int.ofNat 274769, Int.negSucc 343837,
    Int.ofNat 306974, Int.negSucc 363161, Int.ofNat 327377, Int.negSucc 360590, Int.ofNat 322327, Int.negSucc 324155, Int.ofNat 280667, Int.negSucc 248426,
    Int.ofNat 199535, Int.negSucc 139971, Int.ofNat 89853, Int.negSucc 19887, Int.negSucc 22489, Int.ofNat 80379, Int.negSucc 103878, Int.ofNat 131317,
    Int.negSucc 128750, Int.ofNat 121449, Int.negSucc 96167, Int.ofNat 66871, Int.negSucc 33791, Int.ofNat 4223, Int.ofNat 18615, Int.negSucc 32189,
    Int.ofNat 36317, Int.negSucc 32629, Int.ofNat 23991, Int.negSucc 13669, Int.ofNat 4413, Int.ofNat 2072, Int.negSucc 5325, Int.ofNat 5831,
    Int.negSucc 4631, Int.ofNat 2806, Int.negSucc 1185, Int.ofNat 139, Int.ofNat 311, Int.negSucc 381, Int.ofNat 279, Int.negSucc 160,
    Int.ofNat 71, Int.negSucc 28, Int.ofNat 6, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 126628, Int.ofNat 286870, Int.negSucc 252215, Int.ofNat 280499, Int.negSucc 247901, Int.ofNat 265956, Int.negSucc 236964, Int.ofNat 240230,
    Int.negSucc 214683, Int.ofNat 200289, Int.negSucc 176555, Int.ofNat 144863, Int.negSucc 120704, Int.ofNat 76450, Int.negSucc 50666, Int.ofNat 2812,
    Int.ofNat 22836, Int.negSucc 63179, Int.ofNat 83153, Int.negSucc 106446, Int.ofNat 113355, Int.negSucc 115511, Int.ofNat 105015, Int.negSucc 89381,
    Int.ofNat 65099, Int.negSucc 41295, Int.ofNat 14669, Int.ofNat 5518, Int.negSucc 22217, Int.ofNat 30544, Int.negSucc 32746, Int.ofNat 29027,
    Int.negSucc 21748, Int.ofNat 13077, Int.negSucc 5061, Int.negSucc 938, Int.ofNat 4362, Int.negSucc 5422, Int.ofNat 4794, Int.negSucc 3336,
    Int.ofNat 1778, Int.negSucc 587, Int.negSucc 96, Int.ofNat 342, Int.negSucc 337, Int.ofNat 229, Int.negSucc 128, Int.ofNat 55,
    Int.negSucc 22, Int.ofNat 4, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44516, Int.negSucc 79540, Int.ofNat 84686, Int.negSucc 68895, Int.ofNat 71586, Int.negSucc 48104, Int.ofNat 49764, Int.negSucc 18534,
    Int.ofNat 19902, Int.ofNat 17001, Int.negSucc 15826, Int.ofNat 53794, Int.negSucc 52975, Int.ofNat 85353, Int.negSucc 84652, Int.ofNat 104516,
    Int.negSucc 102639, Int.ofNat 105621, Int.negSucc 100285, Int.ofNat 87152, Int.negSucc 76471, Int.ofNat 53649, Int.negSucc 38385, Int.ofNat 15357,
    Int.negSucc 61, Int.negSucc 15158, Int.ofNat 24338, Int.negSucc 28708, Int.ofNat 28773, Int.negSucc 24632, Int.ofNat 18406, Int.negSucc 11221,
    Int.ofNat 4603, Int.ofNat 501, Int.negSucc 3642, Int.ofNat 4865, Int.negSucc 4624, Int.ofNat 3522, Int.negSucc 2166, Int.ofNat 976,
    Int.negSucc 176, Int.negSucc 228, Int.ofNat 331, Int.negSucc 281, Int.ofNat 180, Int.negSucc 99, Int.ofNat 42, Int.negSucc 17,
    Int.ofNat 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_cc1_p9 : List (List Int) := [
  [
    Int.ofNat 18747, Int.negSucc 62871, Int.ofNat 40374, Int.negSucc 67653, Int.ofNat 48533, Int.negSucc 76168, Int.ofNat 60526, Int.negSucc 86313,
    Int.ofNat 73843, Int.negSucc 95035, Int.ofNat 84989, Int.negSucc 98706, Int.ofNat 89937, Int.negSucc 93948, Int.ofNat 85159, Int.negSucc 78854,
    Int.ofNat 69117, Int.negSucc 54310, Int.ofNat 43704, Int.negSucc 24675, Int.ofNat 14651, Int.ofNat 2959, Int.negSucc 10002, Int.ofNat 21325,
    Int.negSucc 23371, Int.ofNat 26460, Int.negSucc 23425, Int.ofNat 20080, Int.negSucc 14253, Int.ofNat 8656, Int.negSucc 3366, Int.negSucc 665,
    Int.ofNat 3230, Int.negSucc 4336, Int.ofNat 4261, Int.negSucc 3441, Int.ofNat 2307, Int.negSucc 1232, Int.ofNat 411, Int.ofNat 71,
    Int.negSucc 278, Int.ofNat 293, Int.negSucc 225, Int.ofNat 137, Int.negSucc 73, Int.ofNat 29, Int.negSucc 12, Int.ofNat 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 31176, Int.ofNat 77706, Int.negSucc 62787, Int.ofNat 76853, Int.negSucc 63741, Int.ofNat 74645, Int.negSucc 64187, Int.ofNat 70217,
    Int.negSucc 62584, Int.ofNat 62611, Int.negSucc 57226, Int.ofNat 51178, Int.negSucc 46864, Int.ofNat 36033, Int.negSucc 31507, Int.ofNat 18426,
    Int.negSucc 13059, Int.ofNat 820, Int.ofNat 4701, Int.negSucc 13506, Int.ofNat 17316, Int.negSucc 21463, Int.ofNat 21722, Int.negSucc 21555,
    Int.ofNat 18070, Int.negSucc 15075, Int.ofNat 9804, Int.negSucc 5996, Int.ofNat 1638, Int.ofNat 1100, Int.negSucc 3091, Int.ofNat 3873,
    Int.negSucc 3820, Int.ofNat 3170, Int.negSucc 2252, Int.ofNat 1320, Int.negSucc 568, Int.ofNat 61, Int.ofNat 194, Int.negSucc 273,
    Int.ofNat 239, Int.negSucc 171, Int.ofNat 100, Int.negSucc 52, Int.ofNat 20, Int.negSucc 9, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17164, Int.negSucc 34196, Int.ofNat 33481, Int.negSucc 31678, Int.ofNat 30866, Int.negSucc 26704, Int.ofNat 26317, Int.negSucc 19482,
    Int.ofNat 19707, Int.negSucc 10508, Int.ofNat 11159, Int.negSucc 699, Int.ofNat 1306, Int.ofNat 8626, Int.negSucc 8535, Int.ofNat 15923,
    Int.negSucc 16451, Int.ofNat 19839, Int.negSucc 20453, Int.ofNat 19681, Int.negSucc 19424, Int.ofNat 15771, Int.negSucc 13993, Int.ofNat 9503,
    Int.negSucc 6589, Int.ofNat 2989, Int.negSucc 264, Int.negSucc 1685, Int.ofNat 3037, Int.negSucc 3442, Int.ofNat 3347, Int.negSucc 2791,
    Int.ofNat 2039, Int.negSucc 1273, Int.ofNat 618, Int.negSucc 154, Int.negSucc 121, Int.ofNat 229, Int.negSucc 236, Int.ofNat 184,
    Int.negSucc 124, Int.ofNat 69, Int.negSucc 36, Int.ofNat 13, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2805, Int.negSucc 2120, Int.negSucc 4690, Int.negSucc 3764, Int.negSucc 2022, Int.negSucc 6820, Int.ofNat 2108, Int.negSucc 10803,
    Int.ofNat 7173, Int.negSucc 14984, Int.ofNat 12373, Int.negSucc 18443, Int.ofNat 16683, Int.negSucc 20235, Int.ofNat 19040, Int.negSucc 19651,
    Int.ofNat 18658, Int.negSucc 16519, Int.ofNat 15420, Int.negSucc 11420, Int.ofNat 10113, Int.negSucc 5616, Int.ofNat 4295, Int.negSucc 641,
    Int.negSucc 307, Int.ofNat 2356, Int.negSucc 2640, Int.ofNat 3134, Int.negSucc 2786, Int.ofNat 2369, Int.negSucc 1734, Int.ofNat 1117,
    Int.negSucc 583, Int.ofNat 182, Int.ofNat 65, Int.negSucc 189, Int.ofNat 212, Int.negSucc 186, Int.ofNat 134, Int.negSucc 87,
    Int.ofNat 45, Int.negSucc 25, Int.ofNat 7, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3289, Int.ofNat 13528, Int.negSucc 7063, Int.ofNat 13953, Int.negSucc 8428, Int.ofNat 14641, Int.negSucc 10369, Int.ofNat 15297,
    Int.negSucc 12397, Int.ofNat 15537, Int.negSucc 13883, Int.ofNat 14971, Int.negSucc 14184, Int.ofNat 13321, Int.negSucc 12867, Int.ofNat 10541,
    Int.negSucc 9950, Int.ofNat 6902, Int.negSucc 6017, Int.ofNat 3020, Int.negSucc 2092, Int.negSucc 291, Int.ofNat 802, Int.negSucc 2294,
    Int.ofNat 2141, Int.negSucc 2730, Int.ofNat 2099, Int.negSucc 2006, Int.ofNat 1320, Int.negSucc 939, Int.ofNat 473, Int.negSucc 169,
    Int.negSucc 44, Int.ofNat 152, Int.negSucc 191, Int.ofNat 172, Int.negSucc 136, Int.ofNat 91, Int.negSucc 58, Int.ofNat 29,
    Int.negSucc 15, Int.ofNat 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3522, Int.negSucc 10086, Int.ofNat 7141, Int.negSucc 9876, Int.ofNat 7377, Int.negSucc 9414, Int.ofNat 7611, Int.negSucc 8631,
    Int.ofNat 7625, Int.negSucc 7472, Int.ofNat 7173, Int.negSucc 5937, Int.ofNat 6073, Int.negSucc 4115, Int.ofNat 4307, Int.negSucc 2182,
    Int.ofNat 2128, Int.negSucc 374, Int.ofNat 30, Int.ofNat 1046, Int.negSucc 1436, Int.ofNat 1864, Int.negSucc 1957, Int.ofNat 1976,
    Int.negSucc 1647, Int.ofNat 1487, Int.negSucc 953, Int.ofNat 742, Int.negSucc 320, Int.ofNat 138, Int.ofNat 47, Int.negSucc 132,
    Int.ofNat 163, Int.negSucc 157, Int.ofNat 126, Int.negSucc 94, Int.ofNat 59, Int.negSucc 37, Int.ofNat 17, Int.negSucc 10,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1988, Int.ofNat 3923, Int.negSucc 3881, Int.ofNat 3609, Int.negSucc 3598, Int.ofNat 2994, Int.negSucc 3105, Int.ofNat 2131,
    Int.negSucc 2396, Int.ofNat 1100, Int.negSucc 1485, Int.ofNat 31, Int.negSucc 435, Int.negSucc 919, Int.ofNat 619, Int.negSucc 1596,
    Int.ofNat 1483, Int.negSucc 1906, Int.ofNat 1954, Int.negSucc 1840, Int.ofNat 1920, Int.negSucc 1481, Int.ofNat 1451, Int.negSucc 969,
    Int.ofNat 795, Int.negSucc 458, Int.ofNat 241, Int.negSucc 76, Int.negSucc 61, Int.ofNat 112, Int.negSucc 146, Int.ofNat 135,
    Int.negSucc 118, Int.ofNat 85, Int.negSucc 63, Int.ofNat 36, Int.negSucc 23, Int.ofNat 9, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 744, Int.negSucc 221, Int.ofNat 1366, Int.negSucc 8, Int.ofNat 1002, Int.ofNat 384, Int.ofNat 437, Int.ofNat 897,
    Int.negSucc 256, Int.ofNat 1431, Int.negSucc 980, Int.ofNat 1881, Int.negSucc 1605, Int.ofNat 2137, Int.negSucc 2003, Int.ofNat 2124,
    Int.negSucc 2078, Int.ofNat 1835, Int.negSucc 1822, Int.ofNat 1339, Int.negSucc 1323, Int.ofNat 773, Int.negSucc 746, Int.ofNat 290,
    Int.negSucc 267, Int.negSucc 10, Int.ofNat 14, Int.negSucc 125, Int.ofNat 110, Int.negSucc 123, Int.ofNat 97, Int.negSucc 79,
    Int.ofNat 54, Int.negSucc 38, Int.ofNat 21, Int.negSucc 14, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_cc1_M : List (List Int) := st_LHB_cc1_p0 ++ st_LHB_cc1_p1 ++ st_LHB_cc1_p2 ++ st_LHB_cc1_p3 ++ st_LHB_cc1_p4 ++ st_LHB_cc1_p5 ++ st_LHB_cc1_p6 ++ st_LHB_cc1_p7 ++ st_LHB_cc1_p8 ++ st_LHB_cc1_p9
def st_LHB_cc1 : List (List Int) × Nat := (st_LHB_cc1_M, 1330760653992720613)
private theorem cert_LHB_cc1_join :
    bTube2DEq (bsSum4IntTube2D st_LHB_ccc4 st_LHB_ccc5 st_LHB_ccc6 st_LHB_ccc7) st_LHB_cc1 = true := by decide +kernel

theorem cert_LHB_cc1 :
    bTube2DEq (fStageC2Half false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_cc1 = true := by
  change bTube2DEq (bsSum4IntTube2D
    (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
    (fStageC2Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
    (fStageC2Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
    (fStageC2Chunk false 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)) st_LHB_cc1 = true
  with_reducible rw [eq_of_bTube2DEq cert_LHB_ccc4, eq_of_bTube2DEq cert_LHB_ccc5, eq_of_bTube2DEq cert_LHB_ccc6, eq_of_bTube2DEq cert_LHB_ccc7]
  exact cert_LHB_cc1_join

end TruthMines.UnconditionalPrimeGaps
